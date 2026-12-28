"""Stage 4: Pre-proof Semantic Faithfulness & Anti-Vacuity Gate.

Implements:
  - Guard-Aware Junk-Value Linter (Nat subtraction, division by zero, Real.sqrt/log, partial getters)
    operating on comment-stripped specs with hypothesis-only guard matching
  - Declaration-name & uniqueness check (`extract_declared_name(lean_spec) == node.lean_name`)
  - Linting of custom `def` bodies AND `sanity_checks` (rejecting `sorry`/cheats pre-proving)
  - autoImplicit hygiene check & vacuous `True` conclusion detection
  - Non-vacuity witness enforcement (binder hypotheses + `→`/`->` + PREREQUISITE nodes)
  - Dual-mode checkpoint: interactive author approval vs. autonomous logging into AUDIT_REPORT.md
"""

from __future__ import annotations

import re
from typing import Callable

from .catalog import detect_degenerate_example
from .config import PipelineConfig
from .lean_syntax import (
    count_top_level_declarations,
    extract_declared_name,
    is_valid_lean_ident,
    normalize_guillemets,
    skip_lean_literal_or_ident,
    split_declaration_head,
    strip_lean_comments,
)
from .models import AuditFinding, NodeKind, NodeStatus, PaperDAG, PaperNode, PipelineMode
from .verifier import audit_lean_source_text

_SPEC_FORBIDDEN_CMD_RE = re.compile(
    r"(?<!\.)\b(?:notation|notation3|prefix|infix|infixl|infixr|postfix|declare_syntax_cat|"
    r"namespace|with_weak_namespace|section|end|open|variable|universes?|import|export)\b"
)

_DECL_PREFIX_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+[^\W\d][\w'.]*(?:\.\{[^}]*\})?"
)


def _split_hypotheses_and_conclusion(stripped_head: str) -> tuple[str, str]:
    """Split a comment-stripped signature head into (hypotheses_region, final_conclusion)."""
    body_head = _DECL_PREFIX_RE.sub("", stripped_head, count=1)
    n = len(body_head)
    depth = 0
    top_colon = -1
    i = 0
    while i < n:
        skipped = skip_lean_literal_or_ident(body_head, i)
        if skipped is not None:
            i = skipped
            continue
        ch = body_head[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            nxt = body_head[i + 1] if i + 1 < n else ""
            prev = body_head[i - 1] if i > 0 else ""
            if nxt != "=" and prev != ":":
                top_colon = i
                break
        i += 1

    if top_colon == -1:
        return body_head, ""

    binders = body_head[:top_colon]
    ret_type = body_head[top_colon + 1 :].strip()

    depth = 0
    last_arrow = -1
    arrow_len = 0
    i = 0
    rn = len(ret_type)
    while i < rn:
        skipped = skip_lean_literal_or_ident(ret_type, i)
        if skipped is not None:
            i = skipped
            continue
        ch = ret_type[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "∃" or (
                ret_type[i : i + 6] == "Exists"
                and (i == 0 or not ret_type[i - 1].isalnum())
                and (i + 6 == rn or not ret_type[i + 6].isalnum())
            ):
                break
            if ch == "→":
                last_arrow = i
                arrow_len = 1
            elif ch == "-" and i + 1 < rn and ret_type[i + 1] == ">":
                last_arrow = i
                arrow_len = 2
        i += 1

    if last_arrow != -1:
        hyps = binders + "\n" + ret_type[:last_arrow]
        concl = ret_type[last_arrow + arrow_len :].strip()
    else:
        # Also include leading `∀ (...) ...,` binder hypotheses in `hyps`
        m_forall = re.match(r"^((?:(?:∀|\bforall\b)\s*[^,]+,\s*)+)(.*)$", ret_type, re.DOTALL)
        if m_forall:
            hyps = binders + "\n" + m_forall.group(1)
            concl = m_forall.group(2).strip()
        else:
            hyps = binders
            concl = ret_type
    return hyps, concl


def _has_unguarded_div(cleaned: str) -> bool:
    """Detect division `/` excluding `//`, `/:`, `\\/` (or), `/\\` (and), and nonzero literals `/ 2`."""
    for m in re.finditer(r"(?<![/:\\])/(?![/\\-])", cleaned):
        after = cleaned[m.end() :]
        if re.match(r"\s*[1-9]\d*(?:\.\d+)?\b", after):
            continue
        return True
    return False


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced_whole = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    balanced_whole = False
                    break
        if balanced_whole and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


_NAT_BINDER_RE = re.compile(
    r"(?:[\(\{]\s*([^)\}:]+?)\s*:\s*(?:Nat|ℕ)\s*[\)\}]|(?:∀|\bforall\b)\s+([^,:]+?)\s*:\s*(?:Nat|ℕ)\s*,)",
    re.DOTALL,
)
_NON_NAT_NUMERIC_BINDER_RE = re.compile(
    r"(?:[\(\{][^)\}]*:\s*(?:[^\)\}]*(?:→|->)\s*)?(?:Int|ℤ|Real|ℝ|Rat|ℚ|Float|Complex|ℂ)\b"
    r"|(?:∀|\bforall\b)[^,]*:\s*(?:[^,]*(?:→|->)\s*)?(?:Int|ℤ|Real|ℝ|Rat|ℚ|Float|Complex|ℂ)\b)",
    re.DOTALL,
)
_BINARY_MINUS_RE = re.compile(r"(?<![/-])-(?![>/-])")
# Exclude `->`, `=>`, and `|>` from matching `>` order/positivity guards!
_NONNEG_LIT = r"(?:0|[1-9]\d*)(?:\.\d+)?"
_POS_LIT = r"(?:[1-9]\d*(?:\.\d+)?|0\.\d*[1-9]\d*)"
# Reject preceding unary minus (including spaced `- 1`) and negation (`¬ (0 < x)` / `Not (0 < x)`)
_NO_NEG_PREFIX = r"(?<!-)(?<!-\s)(?<!¬\s)(?<!¬)(?<!¬\s\()(?<!¬\()"
_NAT_GUARD_RE = re.compile(r"(?:≤|<=|≥|>=|<|(?<![-=|])>|\bNat\.le\b)")
_DIV_GUARD_RE = re.compile(
    rf"(?:≠\s*0|!=\s*0|0\s*≠|0\s*!=|\bNeZero\b|\bPos\b"
    rf"|{_NO_NEG_PREFIX}(?<![\w'.-]){_NONNEG_LIT}\s*<"
    rf"|(?<![-=|])>\s*{_NONNEG_LIT}(?![\w'.])(?!\s*-)"
    rf"|{_NO_NEG_PREFIX}(?<![\w'.-]){_POS_LIT}\s*(?:≤|<=)"
    rf"|(?:≥|>=)\s*{_POS_LIT}(?![\w'.])(?!\s*-))"
)
_SQRT_GUARD_RE = re.compile(
    rf"(?:\bPos\b"
    rf"|{_NO_NEG_PREFIX}(?<![\w'.-]){_NONNEG_LIT}\s*(?:≤|<=|<)"
    rf"|(?:≥|>=|(?<![-=|])>)\s*{_NONNEG_LIT}(?![\w'.])(?!\s*-))"
)
_LOG_GUARD_RE = re.compile(
    rf"(?:\bPos\b"
    rf"|{_NO_NEG_PREFIX}(?<![\w'.-]){_NONNEG_LIT}\s*<"
    rf"|(?<![-=|])>\s*{_NONNEG_LIT}(?![\w'.])(?!\s*-)"
    rf"|{_NO_NEG_PREFIX}(?<![\w'.-]){_POS_LIT}\s*(?:≤|<=)"
    rf"|(?:≥|>=)\s*{_POS_LIT}(?![\w'.])(?!\s*-))"
)
_NAT_EXPR_HINT_RE = re.compile(r"(?:\.(?:length|card|size|count)\b|\bNat\.[A-Za-z_])")
_BANG_RE = re.compile(
    r"(?:\b(?:List\.head!|List\.get!|Option\.get!|Array\.get!|panic!)\b"
    r"|\.(?:head|get|getLast|tail)!"
    r"|\[[^\]]+\]!)"
)
_BANG_GUARD_RE = re.compile(r"(?:≠\s*\[\]|length\s*(?<![-=|])>|\bisSome\b|\bNeEmpty\b)")
_PROP_BINDER_RE = re.compile(
    r"\(\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*[^)]*(?:≤|<=|≥|>=|<|(?<![-=|])>|=|≠|!=|∧|∨|¬|∃|∀|∈|⊆|→|->)[^)]*\)"
)


def _extract_nat_binder_vars(cleaned: str) -> set[str]:
    names: set[str] = set()
    for m in _NAT_BINDER_RE.finditer(cleaned):
        raw_names = m.group(1) or m.group(2) or ""
        for tok in raw_names.split():
            tok = tok.strip("(){}[]")
            if tok and re.match(r"^[^\W\d][\w']*$", tok):
                names.add(tok)
    return names


def _is_binary_minus(cleaned: str, idx: int) -> bool:
    """Distinguish binary `a - b` from unary `-1` / `(-x)` / `= -x`."""
    j = idx - 1
    while j >= 0 and cleaned[j].isspace():
        j -= 1
    if j < 0:
        return False
    prev = cleaned[j]
    return prev.isalnum() or prev in {"_", "'", ")", "]", "}", "|"}


def _has_unguarded_nat_sub(inspect_target: str, hyps_region: str) -> bool:
    """Detect unguarded Nat subtraction while ignoring unary `-1` and Int-only `-` in mixed specs."""
    clean_hyps = _strip_negated_clauses(hyps_region)
    if re.search(r"\bNat\.sub\b", inspect_target):
        return not bool(_NAT_GUARD_RE.search(clean_hyps))

    nat_vars = _extract_nat_binder_vars(inspect_target)
    if not nat_vars and not _NAT_BINDER_RE.search(inspect_target):
        return False

    has_other_numeric = bool(_NON_NAT_NUMERIC_BINDER_RE.search(inspect_target))
    for m in _BINARY_MINUS_RE.finditer(inspect_target):
        if not _is_binary_minus(inspect_target, m.start()):
            continue
        before = inspect_target[: m.start()].rstrip()
        after = inspect_target[m.end() :].lstrip()
        lhs_m = re.search(r"([^\W\d][\w']*)$", before)
        rhs_m = re.match(r"^([^\W\d][\w']*)", after)
        rhs_lit_m = re.match(r"^(\d+)\b", after)
        lhs = lhs_m.group(1) if lhs_m else ""
        rhs = rhs_m.group(1) if rhs_m else ""

        # If `lhs` is an argument inside a function application (e.g. `psi y y - ...` where
        # `psi : Nat → Nat → Int`), do NOT treat the trailing index `y` as the expression's type.
        lhs_is_fn_arg = False
        if lhs and lhs_m is not None:
            pre_lhs = before[: lhs_m.start()].rstrip()
            if pre_lhs and (pre_lhs[-1].isalnum() or pre_lhs[-1] in {"_", "'", ")"}):
                prev_tok_m = re.search(r"([^\W\d][\w']*)$", pre_lhs)
                prev_tok = prev_tok_m.group(1) if prev_tok_m else ""
                if prev_tok not in {
                    "by",
                    "in",
                    "let",
                    "have",
                    "then",
                    "else",
                    "if",
                    "return",
                    "forall",
                    "fun",
                }:
                    lhs_is_fn_arg = True

        lhs_nat = lhs in nat_vars and not lhs_is_fn_arg
        rhs_nat = rhs in nat_vars

        if has_other_numeric:
            near_nat = (
                lhs_nat
                or rhs_nat
                or bool(_NAT_EXPR_HINT_RE.search(before[-24:]))
                or bool(_NAT_EXPR_HINT_RE.search(after[:24]))
            )
            if not near_nat:
                continue

        # Check meaningful order guard (rejecting negated guards and vacuous `0 ≤ a` / `b ≤ 10` bounds)
        if rhs_nat:
            rv = re.escape(rhs)
            if lhs_nat:
                # When both operands are Nat vars (`a - b`), reject constant upper bounds like `b ≤ 10`;
                # require `rhs` bounded above by a variable/expression (e.g. `b ≤ a`, `b < a`, `b ≤ c`)
                guarded = bool(
                    re.search(
                        rf"(?:\b{rv}\b\s*(?:≤|<=|<)\s*[^\W\d][\w']*|"
                        rf"[^\W\d][\w']*\s*(?:≥|>=|(?<![-=|])>)\s*\b{rv}\b|"
                        rf"\bNat\.le\s+{rv}\s+[^\W\d][\w']*)",
                        clean_hyps,
                    )
                )
            else:
                guarded = bool(
                    re.search(
                        rf"(?:\b{rv}\b\s*(?:≤|<=|<)\s*(?!0\b)[^\s,;)]+|"
                        rf"[^\s,(]+\s*(?:≥|>=|(?<![-=|])>)\s*\b{rv}\b|"
                        rf"\bNat\.le\s+{rv}\b)",
                        clean_hyps,
                    )
                )
            if not guarded:
                return True
        elif lhs_nat:
            lv = re.escape(lhs)
            if rhs_lit_m and int(rhs_lit_m.group(1)) == 0:
                continue
            # Require a genuine lower bound on `lhs` (e.g. `1 ≤ a`, `0 < a`, `k ≤ a`, `a ≥ 1`, `a > 0`)
            guarded = bool(
                re.search(
                    rf"(?:(?:{_POS_LIT}|[^\W\d][\w']*)\s*(?:≤|<=)\s*\b{lv}\b|"
                    rf"(?:{_NONNEG_LIT}|[^\W\d][\w']*)\s*<\s*\b{lv}\b|"
                    rf"\b{lv}\b\s*(?:≥|>=)\s*(?:{_POS_LIT}|[^\W\d][\w']*)(?!\s*-)|"
                    rf"\b{lv}\b\s*(?<![-=|])>\s*(?:{_NONNEG_LIT}|[^\W\d][\w']*)(?!\s*-)|"
                    rf"\bNat\.le\s+(?:{_POS_LIT}|[^\W\d][\w']*)\s+\b{lv}\b)",
                    clean_hyps,
                )
            )
            if not guarded:
                return True
        elif not _NAT_GUARD_RE.search(clean_hyps):
            return True
    return False


def _strip_negated_clauses(hyps_region: str) -> str:
    """Remove negated propositions (balanced nested `¬ (...)` / `Not (...)` AND unparenthesized
    `¬ 0 < x`, `¬ b ≤ a`, `¬ Nat.le b a`, `¬ NeZero x`, `¬ Pos x`) and normalize spaced negative literals."""
    # 1. Depth-tracking removal of arbitrarily-nested `¬ (...)` / `Not (...)`
    out: list[str] = []
    i = 0
    n = len(hyps_region)
    neg_re = re.compile(r"(?:¬|\bNot\b)\s*\(")
    while i < n:
        m = neg_re.search(hyps_region, i)
        if not m:
            out.append(hyps_region[i:])
            break
        out.append(hyps_region[i : m.start()])
        depth = 1
        j = m.end()
        while j < n and depth > 0:
            if hyps_region[j] == "(":
                depth += 1
            elif hyps_region[j] == ")":
                depth -= 1
            j += 1
        out.append(" ")
        i = j
    cleaned = "".join(out)
    # 2. Strip unparenthesized negated comparisons & predicates (`¬ 0 < x`, `¬ b ≤ a`, `¬ Nat.le b a`)
    atom = r"(?:\([^()]+\)|[^\s,;:()]+)"
    cleaned = re.sub(
        rf"(?:¬|\bNot\b)\s*{atom}(?:\s*(?:≤|<=|≥|>=|<|(?<![-=|])>|=|≠|!=|∈)\s*{atom})+",
        " ",
        cleaned,
    )
    cleaned = re.sub(
        rf"(?:¬|\bNot\b)\s*\b(?:Nat\.le|NeZero|Pos)\b(?:\s+{atom}){{1,2}}",
        " ",
        cleaned,
    )
    # 3. Normalize spaced negative literals (`- 1` -> `-1`)
    cleaned = re.sub(r"(?<![\w')\]}])-\s+(?=\d)", "-", cleaned)
    return cleaned


def _var_term_pat(var: str) -> str:
    """Match either bare `var` or type-ascribed `(var : T)`."""
    v = re.escape(var)
    return rf"(?:\b{v}\b|\(\s*\b{v}\b\s*:[^()]+\))"


def _var_has_pos_guard(var: str, hyps_region: str) -> bool:
    vt = _var_term_pat(var)
    hyps = _strip_negated_clauses(hyps_region)
    return bool(
        re.search(
            rf"(?:(?<![\w'.-]){_NONNEG_LIT}\s*<\s*{vt}"
            rf"|{vt}\s*(?<![-=|])>\s*{_NONNEG_LIT}(?![\w'.])(?!\s*-)"
            rf"|(?<![\w'.-]){_POS_LIT}\s*(?:≤|<=)\s*{vt}"
            rf"|{vt}\s*(?:≥|>=)\s*{_POS_LIT}(?![\w'.])(?!\s*-)"
            rf"|\bPos\s+{vt}"
            rf"|{vt}\s*∈\s*Set\.Ioi\s+{_NONNEG_LIT}(?![\w'.])"
            rf"|{vt}\s*∈\s*Set\.Ici\s+{_POS_LIT}(?![\w'.]))",
            hyps,
        )
    )


def _var_has_div_guard(var: str, hyps_region: str) -> bool:
    if _var_has_pos_guard(var, hyps_region):
        return True
    vt = _var_term_pat(var)
    hyps = _strip_negated_clauses(hyps_region)
    return bool(
        re.search(
            rf"(?:{vt}\s*(?:≠|!=)\s*0|0\s*(?:≠|!=)\s*{vt}|\bNeZero\s+{vt})",
            hyps,
        )
    )


def _var_has_nonneg_guard(var: str, hyps_region: str) -> bool:
    if _var_has_pos_guard(var, hyps_region):
        return True
    vt = _var_term_pat(var)
    hyps = _strip_negated_clauses(hyps_region)
    return bool(
        re.search(
            rf"(?:(?<![\w'.-]){_NONNEG_LIT}\s*(?:≤|<=|<)\s*{vt}"
            rf"|{vt}\s*(?:≥|>=|(?<![-=|])>)\s*{_NONNEG_LIT}(?![\w'.])(?!\s*-)"
            rf"|{vt}\s*∈\s*Set\.Ici\s+{_NONNEG_LIT}(?![\w'.]))",
            hyps,
        )
    )


_PURE_POS_CALL_RE = re.compile(
    r"^(?:Real\.exp|Nat\.factorial)\s+(?:[^\W\d][\w']*|\([^()]+\)|[0-9]+)$"
)


def _extract_simple_denom_or_arg(after: str) -> tuple[str, str]:
    """Classify the immediate operand after `/` or `Real.log`/`Real.sqrt`.

    Returns `("pos_lit", "")`, `("var", name)`, or `("complex", "")`.
    Handles parenthesized and type-ascribed operands like `(n : ℝ)`, `(2 : ℝ)`, and pure `Real.exp t`.
    Rejects compound expressions like `(Real.exp x - 1)` which can vanish!
    """
    s = after.lstrip()
    if re.match(rf"^{_POS_LIT}\b", s):
        return "pos_lit", ""
    if re.match(r"^(?:Real\.exp|Nat\.factorial)\s+(?:[^\W\d][\w']*|\([^()]+\)|[0-9]+)(?=\s*(?:$|[),;\]\}+*]|:=|≤|<=|≥|>=|=|≠|<|>|∧|∨|→|↔))", s):
        return "pos_lit", ""
    if s.startswith("("):
        # Extract balanced parenthesized group
        depth = 0
        end_idx = -1
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    end_idx = i
                    break
        if end_idx > 0:
            inner = s[1:end_idx].strip()
            # Peel type ascription `(expr : Type)` at depth 0
            idepth = 0
            for i, ch in enumerate(inner):
                if ch in "({[":
                    idepth += 1
                elif ch in ")}]":
                    idepth = max(0, idepth - 1)
                elif idepth == 0 and ch == ":":
                    inner = inner[:i].strip()
                    break
            if re.match(r"^-\s*\d+(?:\.\d+)?$", inner):
                return "neg_lit", ""
            if re.match(r"^0+(?:\.0+)?$", inner):
                return "zero_lit", ""
            if re.match(rf"^{_POS_LIT}$", inner):
                return "pos_lit", ""
            if _PURE_POS_CALL_RE.fullmatch(inner):
                return "pos_lit", ""
            if re.match(r"^[^\W\d][\w']*$", inner):
                return "var", inner
            return "complex", ""
    if re.match(r"^-\s*\d+(?:\.\d+)?(?![\w.])", s):
        return "neg_lit", ""
    if re.match(r"^0+(?:\.0+)?(?![\w.])", s):
        return "zero_lit", ""
    id_m = re.match(r"^([^\W\d][\w']*)\b(?!\s*[\.\(])", s)
    if id_m:
        return "var", id_m.group(1)
    return "complex", ""


def _has_unguarded_div_in_spec(inspect_target: str, hyps_region: str) -> bool:
    """Detect division `/` where the denominator lacks a non-zero/positivity hypothesis."""
    clean_hyps = _strip_negated_clauses(hyps_region)
    for m in re.finditer(r"(?<![/:\\])/(?![/\\-])", inspect_target):
        after = inspect_target[m.end() :]
        kind, name = _extract_simple_denom_or_arg(after)
        if kind == "zero_lit":
            return True
        if kind == "pos_lit":
            continue
        if kind == "var":
            if not _var_has_div_guard(name, clean_hyps):
                return True
        elif not _DIV_GUARD_RE.search(clean_hyps):
            return True
    return False


def _has_unguarded_real_fn(
    inspect_target: str, hyps_region: str, fn_name: str, strict_pos: bool
) -> bool:
    """Detect unguarded `Real.sqrt` / `Real.log` per argument variable when simple."""
    clean_hyps = _strip_negated_clauses(hyps_region)
    fallback_re = _LOG_GUARD_RE if strict_pos else _SQRT_GUARD_RE
    var_checker = _var_has_pos_guard if strict_pos else _var_has_nonneg_guard
    for m in re.finditer(rf"\b{re.escape(fn_name)}\b", inspect_target):
        after = inspect_target[m.end() :]
        kind, name = _extract_simple_denom_or_arg(after)
        if kind == "neg_lit":
            return True
        if kind == "zero_lit":
            if strict_pos:
                return True
            continue
        if kind == "pos_lit":
            continue
        if kind == "var":
            if not var_checker(name, clean_hyps):
                return True
        elif not fallback_re.search(clean_hyps):
            return True
    return False


_PROP_TYPE_HINT_RE = re.compile(
    r"(?:≤|<=|≥|>=|<|(?<![-=|])>|=|≠|!=|∧|∨|¬|∃|∀|∈|⊆|\bProp\b|\bNeZero\b|\bPos\b|\bPairwise\b)"
)
_KNOWN_VALUE_TYPE_RE = re.compile(
    r"(?:^|\b)(?:Nat|ℕ|Int|ℤ|Real|ℝ|Rat|ℚ|Float|Complex|ℂ|Bool|String|Char|Unit|"
    r"List|Array|Fin|Finset|Set|Option|Prod|Type|Sort)\b"
)


def _iter_top_level_binders(binders_str: str) -> list[tuple[str, str, int]]:
    """Scan balanced top-level `(...)` and `{...}` binder groups returning `(names, type, end_pos)`.

    Handles nested parenthesized types like `(x : Fin (n + 1))` and `(f : (Nat → Int) → Int)`.
    """
    results: list[tuple[str, str, int]] = []
    n = len(binders_str)
    i = 0
    while i < n:
        skipped = skip_lean_literal_or_ident(binders_str, i)
        if skipped is not None:
            i = skipped
            continue
        ch = binders_str[i]
        if ch in "({":
            close_ch = ")" if ch == "(" else "}"
            depth = 1
            j = i + 1
            colon_idx = -1
            while j < n and depth > 0:
                sk = skip_lean_literal_or_ident(binders_str, j)
                if sk is not None:
                    j = sk
                    continue
                cj = binders_str[j]
                if cj in "({[":
                    depth += 1
                elif cj in ")}]":
                    depth -= 1
                    if depth == 0:
                        break
                elif depth == 1 and cj == ":" and colon_idx == -1:
                    nxt = binders_str[j + 1] if j + 1 < n else ""
                    prev = binders_str[j - 1] if j > 0 else ""
                    if nxt != "=" and prev != ":":
                        colon_idx = j
                j += 1
            if depth == 0 and j < n and binders_str[j] == close_ch and colon_idx != -1:
                names_raw = binders_str[i + 1 : colon_idx].strip()
                ty_raw = binders_str[colon_idx + 1 : j].strip()
                results.append((names_raw, ty_raw, j + 1))
                i = j + 1
                continue
        i += 1
    return results


def _find_unused_value_binders(cleaned: str, head: str, is_definition: bool) -> list[str]:
    """Find explicit value binders `(x : T)` never referenced anywhere in the rest of the spec.

    Uses balanced binder parsing (safe for nested parens like `Fin (n + 1)`), skips `_`-prefixed
    variables, and only flags recognized value/data/type sorts (never custom `Prop` hypotheses).
    """
    body_head = _DECL_PREFIX_RE.sub("", head, count=1)
    # Locate the top-level `:` separating binders from the return type
    depth = 0
    top_colon = -1
    i = 0
    n = len(body_head)
    while i < n:
        skipped = skip_lean_literal_or_ident(body_head, i)
        if skipped is not None:
            i = skipped
            continue
        ch = body_head[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            nxt = body_head[i + 1] if i + 1 < n else ""
            prev = body_head[i - 1] if i > 0 else ""
            if nxt != "=" and prev != ":":
                top_colon = i
                break
        i += 1

    if top_colon == -1:
        return []

    binders_str = body_head[:top_colon]
    ret_type_str = body_head[top_colon + 1 :]
    if is_definition:
        # Include the definition body (after `:=`) in addition to the return type
        def_body = cleaned[len(head) :] if len(cleaned) >= len(head) else cleaned
        rest_after_binders = ret_type_str + "\n" + def_body
    else:
        rest_after_binders = ret_type_str

    unused: list[str] = []
    for names_raw, ty_raw, end_pos in _iter_top_level_binders(binders_str):
        if _PROP_TYPE_HINT_RE.search(ty_raw):
            continue
        if not _KNOWN_VALUE_TYPE_RE.search(ty_raw):
            continue
        search_scope = binders_str[end_pos:] + "\n" + rest_after_binders
        for tok in names_raw.split():
            tok = tok.strip("(){}[]")
            if not tok or tok.startswith("_") or not re.match(r"^[^\W\d][\w']*$", tok):
                continue
            if not re.search(rf"(?<![\w']){re.escape(tok)}(?![\w'])", search_scope):
                if tok not in unused:
                    unused.append(tok)
    return unused


def lint_node_spec(node: PaperNode, config: PipelineConfig) -> list[AuditFinding]:
    """Run static semantic faithfulness & definition-grounding checks on one node."""
    findings: list[AuditFinding] = []
    raw_spec = node.lean_spec.strip()
    if not raw_spec:
        findings.append(
            AuditFinding(
                severity="error",
                code="EMPTY_SPEC",
                node_id=node.id,
                message="Node has no formalized Lean 4 signature yet.",
                suggestion="Formalize the statement before running proofs.",
            )
        )
        return findings

    cleaned = normalize_guillemets(strip_lean_comments(raw_spec))
    head = normalize_guillemets(strip_lean_comments(split_declaration_head(raw_spec)))
    inspect_target = cleaned if node.kind == NodeKind.DEFINITION else head
    hyps_region, concl_region = _split_hypotheses_and_conclusion(head)
    sev = "error" if config.junk_value_strict else "warning"

    # 0. Verify single valid declaration matching node.lean_name
    decl_count = count_top_level_declarations(raw_spec)
    declared_name = extract_declared_name(raw_spec)
    if decl_count != 1 or not declared_name or not is_valid_lean_ident(declared_name):
        findings.append(
            AuditFinding(
                severity="error",
                code="INVALID_SPEC_DECLARATION",
                node_id=node.id,
                message=(
                    f"Spec must declare exactly 1 valid Lean identifier "
                    f"(found count={decl_count}, name={declared_name!r})."
                ),
                suggestion="Provide a single clean `def`/`theorem`/`lemma` declaration.",
            )
        )
    elif declared_name != node.lean_name:
        findings.append(
            AuditFinding(
                severity="error",
                code="DECL_NAME_MISMATCH",
                node_id=node.id,
                message=(
                    f"Spec declares `{declared_name}`, which does not match "
                    f"`node.lean_name` (`{node.lean_name}`)."
                ),
                suggestion="Sync `node.lean_name` with the declared Lean identifier.",
            )
        )

    # 0b. Reject Mathlib-only `lemma` keyword when `use_mathlib = False` (fails Core Lean 4 elaboration)
    if not config.use_mathlib and re.match(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*lemma\b",
        cleaned,
    ):
        findings.append(
            AuditFinding(
                severity="error",
                code="CORE_LEAN_LEMMA_KEYWORD",
                node_id=node.id,
                message="Declaration uses `lemma`, which is only available when `use_mathlib = true`.",
                suggestion="Use `theorem` instead of `lemma` for Core Lean 4 workspaces, or enable `use_mathlib = true`.",
            )
        )

    # 1. Reject autoImplicit re-enabling, notation/scope smuggling & run unified anti-cheat audit
    if _SPEC_FORBIDDEN_CMD_RE.search(normalize_guillemets(cleaned)):
        findings.append(
            AuditFinding(
                severity="error",
                code="FORBIDDEN_SPEC_CONSTRUCT",
                node_id=node.id,
                message="Individual node specification must not contain notation or scope-altering commands (`notation`/`infix`/`namespace`/`open`/`section`/`variable`/`import`).",
                suggestion="Provide a pure single Lean declaration without notation or scope commands.",
            )
        )
    if re.search(r"set_option\s+(?:relaxedA|a)utoImplicit\s+true", cleaned):
        findings.append(
            AuditFinding(
                severity="error",
                code="AUTO_IMPLICIT_ENABLED",
                node_id=node.id,
                message="Statement enables `autoImplicit`, allowing silent typo quantifiers.",
                suggestion="Remove `autoImplicit true` and bind all variables explicitly.",
            )
        )
    spec_exempt = {"FORBIDDEN_INSTANCE"} if node.kind == NodeKind.DEFINITION else {"FORBIDDEN_SORRY"}
    spec_violations = audit_lean_source_text(
        raw_spec, f"spec:{node.id}", exempt_codes=spec_exempt
    )
    # For theorems/lemmas, `sorry` is only permitted in the proof body—never inside the signature head
    if node.kind != NodeKind.DEFINITION:
        spec_violations.extend(
            audit_lean_source_text(split_declaration_head(raw_spec), f"spec-head:{node.id}")
        )
    if spec_violations:
        findings.append(
            AuditFinding(
                severity="error",
                code="FORBIDDEN_SPEC_CONSTRUCT",
                node_id=node.id,
                message="Specification contains forbidden meta-execution, unsafe, or axiom construct: "
                + "; ".join(spec_violations),
                suggestion="Remove metaprogramming/IO/unsafe/axiom/sorry constructs from the specification.",
            )
        )

    # 2. Guard-Aware Junk-Value Linter (checks guards strictly in HYPOTHESES, per-variable when simple)
    if _has_unguarded_nat_sub(inspect_target, hyps_region):
        findings.append(
            AuditFinding(
                severity=sev,
                code="JUNK_NAT_SUB",
                node_id=node.id,
                message="Potential unguarded natural-number subtraction (floors at 0 in Lean 4).",
                suggestion="Add an explicit order guard in hypotheses (e.g., `h : b ≤ a`) or work over `Int` (`ℤ`).",
            )
        )

    if _has_unguarded_div_in_spec(inspect_target, hyps_region):
        findings.append(
            AuditFinding(
                severity=sev,
                code="JUNK_DIV_ZERO",
                node_id=node.id,
                message="Potential unguarded division (`x / 0 = 0` in Lean 4 / Mathlib4).",
                suggestion="Add an explicit non-zero / positivity hypothesis (e.g., `h : d ≠ 0` or `0 < d`).",
            )
        )

    if _has_unguarded_real_fn(inspect_target, hyps_region, "Real.sqrt", strict_pos=False):
        findings.append(
            AuditFinding(
                severity=sev,
                code="JUNK_REAL_SQRT",
                node_id=node.id,
                message="Potential unguarded `Real.sqrt` (returns 0 on negative reals).",
                suggestion="Add a non-negativity hypothesis `h : 0 ≤ x`.",
            )
        )

    if _has_unguarded_real_fn(inspect_target, hyps_region, "Real.log", strict_pos=True):
        findings.append(
            AuditFinding(
                severity=sev,
                code="JUNK_REAL_LOG",
                node_id=node.id,
                message="Potential unguarded `Real.log` (returns 0 at 0 and `log |x|` on negatives).",
                suggestion="Add a strict positivity hypothesis `h : 0 < x`.",
            )
        )

    if _BANG_RE.search(inspect_target) and not _BANG_GUARD_RE.search(_strip_negated_clauses(hyps_region)):
        findings.append(
            AuditFinding(
                severity=sev,
                code="JUNK_PARTIAL_BANG",
                node_id=node.id,
                message="Partial `!` accessor returns arbitrary Inhabited default on empty/none values.",
                suggestion="Use total/proof-carrying API (`head`, `get`, `Fin` index) with explicit non-empty proof.",
            )
        )

    # 3. Audit sanity_checks with the unified verifier ruleset (no exemptions: 0 sorry/meta/unsafe,
    #    no scope/notation leaks, and strictly 1 top-level declaration per sanity check)
    for check in node.sanity_checks:
        check_violations = audit_lean_source_text(check, f"sanity:{node.id}")
        check_clean = normalize_guillemets(strip_lean_comments(check))
        if _SPEC_FORBIDDEN_CMD_RE.search(check_clean):
            check_violations.append(
                "Sanity check must not contain scope/notation commands (`namespace`/`open`/`notation`/`variable`/`import`)."
            )
        if count_top_level_declarations(check) != 1:
            check_violations.append(
                f"Sanity check must contain exactly 1 top-level Lean declaration (found {count_top_level_declarations(check)})."
            )
        if check_violations:
            findings.append(
                AuditFinding(
                    severity="error",
                    code="UNPROVED_SANITY_CHECK",
                    node_id=node.id,
                    message="Sanity check / non-vacuity witness failed audit: "
                    + "; ".join(check_violations),
                    suggestion="Provide a single, complete, sorry-free witness proof (e.g. `example : ... := by decide`).",
                )
            )

    # 4. Definition Grounding & Degenerate-Example check (Jordan & Anthropic Golden Library standard)
    if node.kind == NodeKind.DEFINITION and not node.sanity_checks:
        findings.append(
            AuditFinding(
                severity="warning",
                code="UNGROUNDED_DEFINITION",
                node_id=node.id,
                message="Custom definition lacks concrete sanity checks / characteristic lemmas.",
                suggestion="Add 1-2 `example ... := by decide/rfl` checks to catch definitional drift early.",
            )
        )
    elif node.sanity_checks:
        degen_reasons = [
            r for c in node.sanity_checks if (r := detect_degenerate_example(c)) is not None
        ]
        if len(degen_reasons) == len(node.sanity_checks):
            findings.append(
                AuditFinding(
                    severity="warning",
                    code="DEGENERATE_EXAMPLE",
                    node_id=node.id,
                    message=(
                        f"All {len(degen_reasons)} sanity check(s) appear degenerate "
                        f"({degen_reasons[0]}), which can mask vacuous or uninhabitable definitions."
                    ),
                    suggestion="Add at least one non-degenerate witness from the literature (avoiding bare `Unit`/`Empty`/`True`).",
                )
            )

    # 5. Non-vacuity check
    has_hypotheses = bool(
        _PROP_BINDER_RE.search(hyps_region)
        or "→" in hyps_region
        or "->" in hyps_region
    )
    if (
        config.require_non_vacuity_witnesses
        and node.kind
        in {
            NodeKind.PREREQUISITE,
            NodeKind.LEMMA,
            NodeKind.PROPOSITION,
            NodeKind.THEOREM,
            NodeKind.COROLLARY,
        }
        and has_hypotheses
        and not node.sanity_checks
    ):
        findings.append(
            AuditFinding(
                severity="warning",
                code="MISSING_NON_VACUITY_WITNESS",
                node_id=node.id,
                message="Guarded theorem/lemma has no companion non-vacuity inhabitant witness.",
                suggestion="Add `example : ∃ ..., <hypotheses> := by ...` to prove hypotheses are satisfiable.",
            )
        )

    # 6. Vacuous conclusion check (iteratively unwrap parens, `∀`/`forall`, and `→`/`->`)
    if node.kind != NodeKind.DEFINITION and concl_region:
        norm_concl = concl_region.strip()
        while True:
            prev = norm_concl
            norm_concl = _strip_outer_parens(norm_concl)
            norm_concl = re.sub(r"^(?:(?:∀|\bforall\b)[^,]+,\s*)+", "", norm_concl).strip()
            _, inner_concl = _split_hypotheses_and_conclusion(f"theorem _ : {norm_concl}")
            if inner_concl and inner_concl != norm_concl:
                norm_concl = inner_concl.strip()
            if norm_concl == prev:
                break
        if norm_concl == "True":
            findings.append(
                AuditFinding(
                    severity="error",
                    code="TRIVIAL_TRUE_CONCLUSION",
                    node_id=node.id,
                    message="Theorem conclusion is literally `True` (placeholder or vacuous translation).",
                    suggestion="Replace with the actual mathematical conclusion from the paper.",
                )
            )

    # 7. Unused value-binder lint (bloat prevention before Spec Freeze)
    unused_binders = _find_unused_value_binders(cleaned, head, is_definition=(node.kind == NodeKind.DEFINITION))
    if unused_binders:
        findings.append(
            AuditFinding(
                severity="warning",
                code="UNUSED_SPEC_BINDER",
                node_id=node.id,
                message=f"Declaration binds unused value parameter(s): {unused_binders}.",
                suggestion="Remove unused parameters (or prefix with `_`) to keep declarations concise.",
            )
        )

    return findings


def run_semantic_gate(
    dag: PaperDAG,
    config: PipelineConfig,
    approval_callback: Callable[[PaperDAG, list[AuditFinding]], bool] | None = None,
) -> tuple[bool, list[AuditFinding]]:
    """Run Stage 4 Semantic Faithfulness Gate in either interactive or autonomous mode."""
    all_findings: list[AuditFinding] = []
    non_assump_nodes = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].kind != NodeKind.ASSUMPTION
    ]
    if not non_assump_nodes:
        all_findings.append(
            AuditFinding(
                severity="error",
                code="EMPTY_DAG",
                node_id="<paper>",
                message="No definitions, lemmas, or theorems were extracted from the input paper.",
                suggestion="Check LaTeX theorem environment names (e.g. `theorem`, `lemma`, `definition`).",
            )
        )
        dag.audit_log.append("Semantic gate BLOCKED: empty DAG (0 formalizable nodes).")
        return False, all_findings

    seen_lean_names: dict[str, str] = {}
    seen_def_bodies: dict[str, str] = {}
    for node in non_assump_nodes:
        node_findings = lint_node_spec(node, config)
        eff_name = node.lean_name or (extract_declared_name(node.lean_spec) or "")
        if node.kind == NodeKind.DEFINITION:
            cleaned_def = strip_lean_comments(node.lean_spec)
            if ":=" in cleaned_def:
                rhs_norm = re.sub(r"\s+", " ", cleaned_def.split(":=", 1)[1]).strip()
                if len(rhs_norm) >= 8:
                    if rhs_norm in seen_def_bodies:
                        node_findings.append(
                            AuditFinding(
                                severity="warning",
                                code="DUPLICATE_DEFINITION",
                                node_id=node.id,
                                message=(
                                    f"Definition body duplicates `{seen_def_bodies[rhs_norm]}` "
                                    "(possible redundant helper definition)."
                                ),
                                suggestion="Reuse the existing definition or define a thin `abbrev` alias.",
                            )
                        )
                    else:
                        seen_def_bodies[rhs_norm] = node.id
        if eff_name:
            if eff_name in seen_lean_names:
                node_findings.append(
                    AuditFinding(
                        severity="error",
                        code="DUPLICATE_LEAN_NAME",
                        node_id=node.id,
                        message=(
                            f"Duplicate Lean declaration name `{eff_name}` "
                            f"(already used by `{seen_lean_names[eff_name]}`)."
                        ),
                        suggestion="Rename one of the conflicting Lean declarations.",
                    )
                )
            else:
                seen_lean_names[eff_name] = node.id

        all_findings.extend(node_findings)
        has_err = any(f.severity == "error" for f in node_findings)
        if has_err:
            node.status = NodeStatus.ESCALATED
            err_codes = ", ".join(f.code for f in node_findings if f.severity == "error")
            node.escalation_reason = f"Stage 4 semantic audit error(s): {err_codes}"
        else:
            node.status = NodeStatus.SPEC_AUDITED
            node.escalation_reason = ""

    errors = [f for f in all_findings if f.severity == "error"]
    warnings = [f for f in all_findings if f.severity == "warning"]

    if errors:
        dag.audit_log.append(
            f"Semantic gate BLOCKED with {len(errors)} error(s) and {len(warnings)} warning(s)."
        )
        return False, all_findings

    if config.mode == PipelineMode.INTERACTIVE:
        if approval_callback is not None:
            approved = approval_callback(dag, all_findings)
        else:
            print(f"\n[Interactive Spec Freeze] {len(warnings)} warning(s), 0 error(s).")
            for w in warnings:
                print(f"  - [{w.code}] {w.node_id}: {w.message}")
            try:
                ans = input("Approve and freeze Specs/ before proving? [y/N]: ").strip().lower()
                approved = ans in {"y", "yes"}
            except EOFError:
                approved = False
        if not approved:
            dag.audit_log.append("Interactive Spec Freeze rejected by author; paused for revision.")
            return False, all_findings
        dag.audit_log.append("Interactive Spec Freeze APPROVED by author.")
    else:
        dag.audit_log.append(
            f"Autonomous Spec Freeze PASSED (0 errors, {len(warnings)} warnings logged to AUDIT_REPORT.md)."
        )

    for node in non_assump_nodes:
        node.status = NodeStatus.SPEC_FROZEN
    return True, all_findings
