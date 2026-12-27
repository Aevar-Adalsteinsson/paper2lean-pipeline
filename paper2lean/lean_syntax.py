"""Shared Lean 4 lexical & syntax utilities (zero external dependencies).

Implements a full single-pass Lean 4 lexer supporting:
  - Nested `/- ... -/` block comments
  - `-- ...` line comments
  - Standard `"..."` string literals with `\\` / `\"` escapes (including multiline)
  - Raw string literals `r#*"..."#*` (no backslash escaping)
  - Interpolated strings (`s!"..."`, `s! /- -/ "..."`, `dbg_trace "..."`) with recursive `{...}`
  - Character literals `'a'`, `'"'`, `'\\'` (disambiguated from identifier primes `a!'`, `x'`)
  - Guillemet-escaped identifiers `«...»`
  - Balanced attribute block extraction (`@[...]`, `attribute [...]`)
  - Lexer-aware multi-import extraction (`import A import B`)
  - Universe-polymorphic declaration names (`theorem foo.{u} ...`)
"""

from __future__ import annotations

import re

LEAN_RESERVED_KEYWORDS: frozenset[str] = frozenset(
    {
        "axiom",
        "by",
        "class",
        "coinductive",
        "def",
        "deriving",
        "do",
        "else",
        "end",
        "example",
        "for",
        "fun",
        "have",
        "if",
        "import",
        "in",
        "inductive",
        "instance",
        "lemma",
        "let",
        "local",
        "macro",
        "match",
        "module",
        "mutual",
        "namespace",
        "noncomputable",
        "opaque",
        "open",
        "partial",
        "private",
        "protected",
        "public",
        "scoped",
        "section",
        "set_option",
        "show",
        "sorry",
        "structure",
        "syntax",
        "then",
        "theorem",
        "universe",
        "unsafe",
        "variable",
        "where",
        "with",
    }
)

_TOP_DECL_KEYWORDS: frozenset[str] = frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "coinductive",
        "class",
        "axiom",
        "opaque",
        "instance",
        "example",
    }
)

_INTERP_PREFIX_TOKENS: frozenset[str] = frozenset(
    {
        "s!",
        "f!",
        "m!",
        "println!",
        "dbg_trace",
        "throwError",
        "throwErrorAt",
        "throwNamedError",
        "throwNamedErrorAt",
        "logInfo",
        "logInfoAt",
        "logWarning",
        "logWarningAt",
        "logNamedWarning",
        "logNamedWarningAt",
        "logError",
        "logErrorAt",
        "logNamedError",
        "logNamedErrorAt",
        "reportIssue!",
        "reportDbgIssue!",
        "reportEMatchIssue!",
    }
)
_BRACKET_INTERP_SUFFIXES: frozenset[str] = frozenset({"trace", "trace_goal"})

_NOTATION_CMD_KEYWORDS: frozenset[str] = frozenset(
    {"notation", "notation3", "prefix", "infix", "infixl", "infixr", "postfix"}
)
_SAFE_SINGLE_ASCII_NOTATION_ATOMS: frozenset[str] = frozenset(
    {"+", "*", "<", ">", "~", "^", "&", "|", "%", "!", "?"}
)
_NOTATION_HARD_STOP_KEYWORDS: frozenset[str] = frozenset(
    {
        "theorem",
        "def",
        "structure",
        "inductive",
        "class",
        "axiom",
        "opaque",
        "instance",
        "example",
        "section",
        "end",
        "namespace",
        "import",
        "notation",
        "notation3",
        "prefix",
        "infix",
        "infixl",
        "infixr",
        "postfix",
    }
)

_OPEN_STOP_KEYWORDS: frozenset[str] = frozenset(
    {
        "in",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "coinductive",
        "class",
        "axiom",
        "opaque",
        "instance",
        "example",
        "section",
        "end",
        "namespace",
        "with_weak_namespace",
        "open",
        "variable",
        "universe",
        "universes",
        "set_option",
        "import",
        "attribute",
        "private",
        "protected",
        "noncomputable",
        "partial",
        "unsafe",
        "local",
        "mutual",
        "deriving",
        "by",
        "where",
        "fun",
        "let",
        "have",
        "match",
        "if",
        "do",
        "show",
        "macro",
        "syntax",
        "elab",
        "export",
        "notation",
        "notation3",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
    }
)

_IMPORT_MODIFIERS: frozenset[str] = frozenset({"all", "public", "private", "meta"})

_RAW_COMMENT_HAZARD_RE = re.compile(
    r"(?:debug\.[A-Za-z_]\w*|\btrace\.profiler\.output\b|@\[|\battribute\s*\[|#[A-Za-z_]\w*"
    r"|\brun_cmd\b|\brun_tac\b|\brun_elab\b|\brun_meta\b|\bby_elab\b|\bdbg_trace\b"
    r"|\bMacro\.trace\b|\btrace_goal\b|(?<!\.)\btrace\s*\["
    r"|\b(?:m!|f!|println!|reportIssue!|reportDbgIssue!|reportEMatchIssue!)"
    r"|\b(?:throwError|throwErrorAt|throwNamedError|throwNamedErrorAt|"
    r"logInfo|logInfoAt|logWarning|logWarningAt|logNamedWarning|logNamedWarningAt|"
    r"logError|logErrorAt|logNamedError|logNamedErrorAt)\b"
    r"|\binclude_str\b|\binclude_bin\b|\bnative_decide\b|\bsorryAx\b|\bofReduceBool\b|\bofReduceNat\b"
    r"|\btrustCompiler\b|\bimplemented_by\b|\baddAndCompile\b|\bbuiltin_init\b|\bunsafe\b|\bdeclare_syntax_cat\b"
    r"|\b(?:notation|notation3|prefix|infix|infixl|infixr|postfix|binder_predicate|declare_simp_like_tactic|"
    r"grind_propagator|builtin_grind_propagator|register_sym_simp|register_sym_dsimp|"
    r"set_library_suggestions)\b|\bregister_try\?_tactic\b"
    r"|\b(?:builtin_|cbv_|sym_)*(?:elab|elab_rules|command_elab|tactic_elab|term_elab|doElem_elab|"
    r"macro|macro_rules|syntax|initialize|simproc|dsimproc|sevalproc|simproc_decl|dsimproc_decl|"
    r"sym_discharger)\b"
    r"|\b(?:open|namespace|with_weak_namespace)\s+(?:[^\n]*\s+)?(?:_root_\.)?(?:IO|Process|FS|Lean|Lake)\b"
    r"|\bLean\.(?:Elab|Meta|MacroM?|PrettyPrinter|Core|Parser|Compiler|Environment)\b"
    r"|\bMVarId\.assign\b|\bEnvironment\.addDecl\b|\bIO\.(?:Process|FS)\b|\bLake\.proc\b"
    r"|\bProcess\.(?:spawn|output|run)\b"
    r"|\bFS\.(?:writeFile|readFile|removeFile|createDir|createDirAll|Handle)\b)"
)


_OFFICIAL_TOOLCHAIN_RE = re.compile(r"^(?:leanprover/lean4(?:-nightly)?:)?[A-Za-z0-9._-]+$")


def is_official_lean_toolchain(tc: str) -> bool:
    """Allow only official `leanprover/lean4` (or bare version/channel) toolchains, blocking third-party RCE repos."""
    s = (tc or "").strip()
    if not s or s.startswith("-") or ".." in s:
        return False
    return bool(_OFFICIAL_TOOLCHAIN_RE.fullmatch(s))


def is_valid_lean_ident(name: str) -> bool:
    """Validate a Lean 4 hierarchical identifier (ASCII or Lean-4.37 Unicode `isIdFirst`/`isIdRest`)."""
    if not name:
        return False
    parts = name.split(".")
    for part in parts:
        if not part or part in LEAN_RESERVED_KEYWORDS:
            return False
        if not _is_ident_start(part[0]):
            return False
        if not all(_is_ident_char(ch) for ch in part[1:]):
            return False
    return True


def _neutralize_comment_hazard(match: re.Match[str]) -> str:
    tok = match.group(0)
    if tok == "@[":
        return "at_bracket_"
    if tok.startswith("#"):
        return "hash_" + tok[1:]
    if tok.endswith("!"):
        return tok[:-1] + "_bang"
    if "[" in tok:
        return re.sub(r"\s*\[", "_", tok)
    if "?" in tok:
        return tok.replace("?", "_")
    if "." in tok:
        return tok.replace(".", "_")
    if " " in tok or "\t" in tok:
        return re.sub(r"\s+", "_", tok) + "_"
    return tok + "_"


def sanitize_lean_comment_text(text: str) -> str:
    """Make arbitrary text safe for a single-line `--` Lean comment and free of raw-audit hazards."""
    cleaned = text.replace("/-", " ").replace("-/", " ")
    cleaned = cleaned.replace("«", "").replace("»", "")
    cleaned = re.sub(r"[\r\n]+", " ", cleaned)
    # Iteratively neutralize any token that would trigger verifier's raw defense-in-depth regex
    for _ in range(4):
        next_cleaned = _RAW_COMMENT_HAZARD_RE.sub(_neutralize_comment_hazard, cleaned)
        if next_cleaned == cleaned:
            break
        cleaned = next_cleaned
    return cleaned.strip()


def normalize_guillemets(code: str) -> str:
    """Strip Lean 4 guillemet delimiters `«`/`»` for normalized anti-cheat matching."""
    return code.replace("«", "").replace("»", "")


def _is_letter_like(ch: str) -> bool:
    """Exact match for Lean 4 `Lean.isLetterLike` across all Unicode 0..0x10FFFF
    (verified against Lean 4.37.0-rc1: 0 mismatches)."""
    cp = ord(ch)
    return (
        (0x0041 <= cp <= 0x005A)
        or (0x0061 <= cp <= 0x007A)
        or (0x00C0 <= cp <= 0x00D6)
        or (0x00D8 <= cp <= 0x00F6)
        or (0x00F8 <= cp <= 0x017F)
        or (0x0391 <= cp <= 0x039F)  # Greek excluding Π (0x03A0)
        or (0x03A1 <= cp <= 0x03A2)  # Greek excluding Σ (0x03A3)
        or (0x03A4 <= cp <= 0x03A9)
        or (0x03B1 <= cp <= 0x03BA)  # Greek excluding λ (0x03BB)
        or (0x03BC <= cp <= 0x03FB)
        or (0x1F00 <= cp <= 0x1FFE)
        or (0x2100 <= cp <= 0x214F)
        or (0x1D49C <= cp <= 0x1D59F)
    )


def _is_subscript_alnum(ch: str) -> bool:
    """Exact match for Lean 4 `Lean.isSubScriptAlnum`."""
    cp = ord(ch)
    return (
        (0x1D62 <= cp <= 0x1D6A)
        or (0x2080 <= cp <= 0x2089)
        or (0x2090 <= cp <= 0x209C)
        or cp == 0x2C7C
    )


def _is_ident_start(ch: str) -> bool:
    """Exact match for Lean 4 `Lean.isIdFirst` (`isLetterLike` or `_`)."""
    return _is_letter_like(ch) or ch == "_"


def _is_ident_char(ch: str) -> bool:
    """Exact match for Lean 4 `Lean.isIdRest` (`isIdFirst`, ASCII digit, subscript alnum, `'`, `!`, `?`)."""
    cp = ord(ch)
    return (
        _is_ident_start(ch)
        or (0x0030 <= cp <= 0x0039)
        or _is_subscript_alnum(ch)
        or ch in {"'", "!", "?"}
    )


def _is_preceded_by_ident(code: str, start: int) -> bool:
    """Fallback heuristic: True iff `code[:start]` ends in a non-guillemet Lean identifier
    (not an escaped char literal like `'\\n'` or `'\\x22'`)."""
    if start <= 0:
        return False
    if not _is_ident_char(code[start - 1]):
        return False
    j = start - 1
    while j > 0 and _is_ident_char(code[j - 1]):
        j -= 1
    if j > 0 and code[j - 1] == "\\":
        return False
    return _is_ident_start(code[j])


def _skip_ws_and_comments(code: str, start: int) -> int:
    """Advance past whitespace, `-- ...` line comments, and nested `/- ... -/` (incl. `/--`, `/-!`)."""
    n = len(code)
    i = start
    while i < n:
        if code[i].isspace():
            i += 1
            continue
        nxt = code[i + 1] if i + 1 < n else ""
        if code[i] == "-" and nxt == "-":
            while i < n and code[i] != "\n":
                i += 1
            continue
        if code[i] == "/" and nxt == "-":
            depth = 1
            # Lean 4 consumes 3 chars for outer doc-comment openers `/--` and `/-!`
            i += 3 if code[i : i + 3] in {"/--", "/-!"} else 2
            while i < n and depth > 0:
                if code[i] == "/" and i + 1 < n and code[i + 1] == "-":
                    depth += 1
                    i += 2
                elif code[i] == "-" and i + 1 < n and code[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        break
    return i


def _match_raw_string_end(
    code: str, start: int, preceded_by_ident: bool | None = None
) -> int | None:
    """If `code[start:]` starts a Lean 4 raw string `r#*"..."#*`, return end index after `#*`."""
    n = len(code)
    if start >= n or code[start] != "r":
        return None
    is_ident_prev = (
        preceded_by_ident if preceded_by_ident is not None else _is_preceded_by_ident(code, start)
    )
    if start > 0 and (is_ident_prev or code[start - 1] in {".", "`"}):
        return None
    j = start + 1
    hashes = 0
    while j < n and code[j] == "#":
        hashes += 1
        j += 1
    if j >= n or code[j] != '"':
        return None
    j += 1
    closing = '"' + ("#" * hashes)
    end_idx = code.find(closing, j)
    if end_idx == -1:
        return n
    return end_idx + len(closing)


def _match_char_literal_end(
    code: str, start: int, preceded_by_ident: bool | None = None
) -> int | None:
    """If `code[start:]` starts a Lean 4 char literal `'...'` (not a prime `a!'`), return end index."""
    n = len(code)
    if start >= n or code[start] != "'":
        return None
    is_ident_prev = (
        preceded_by_ident if preceded_by_ident is not None else _is_preceded_by_ident(code, start)
    )
    if is_ident_prev:
        return None
    if start + 2 >= n:
        return None
    if code[start + 1] == "\\":
        j = start + 2
        if j < n and code[j] == "x" and j + 3 < n and code[j + 3] == "'":
            return j + 4
        if j < n and code[j] == "u" and j + 5 < n and code[j + 5] == "'":
            return j + 6
        if j + 1 < n and code[j + 1] == "'":
            return j + 2
        return None
    if code[start + 1] != "'" and code[start + 2] == "'":
        return start + 3
    return None


def _match_interp_string_prefix(
    code: str, start: int, preceded_by_ident: bool | None = None
) -> int | None:
    """If `code[start:]` starts a Lean 4 `Init` interpolated string (`s!"..."`, `s! /- -/ "..."`,
    `f!"..."`, `println!"..."`, `dbg_trace "..."`, `Macro.trace[id] "..."`, `trace[id] "..."`),
    return index immediately after the opening `"`."""
    n = len(code)
    if start >= n or not _is_ident_start(code[start]):
        return None
    is_ident_prev = (
        preceded_by_ident if preceded_by_ident is not None else _is_preceded_by_ident(code, start)
    )
    if start > 0 and (is_ident_prev or code[start - 1] in {".", "`"}):
        return None
    j = start
    while j < n and _is_ident_char(code[j]):
        j += 1
    token = code[start:j]
    if token in _INTERP_PREFIX_TOKENS:
        # Lean 4 skips whitespace AND comments between `s!`/`dbg_trace` and opening `"`
        j = _skip_ws_and_comments(code, j)
        if j < n and code[j] == '"':
            return j + 1
        return None

    # Handle dotted bracketed trace macros: `Macro.trace[id] "..."`, `trace[id] "..."`, `trace_goal[id] "..."`
    full_end = j
    while full_end < n and code[full_end] == ".":
        nxt = full_end + 1
        if nxt < n and _is_ident_start(code[nxt]):
            while nxt < n and _is_ident_char(code[nxt]):
                nxt += 1
            full_end = nxt
        else:
            break
    full_tok = code[start:full_end]
    last_seg = full_tok.rsplit(".", 1)[-1]
    if last_seg in _BRACKET_INTERP_SUFFIXES:
        k = _skip_ws_and_comments(code, full_end)
        if k < n and code[k] == "[":
            bdepth = 1
            k += 1
            while k < n and bdepth > 0:
                k2 = _skip_ws_and_comments(code, k)
                if k2 != k:
                    k = k2
                    continue
                if code[k] == "«":
                    eg = code.find("»", k + 1)
                    k = (eg + 1) if eg != -1 else n
                    continue
                if code[k] == '"':
                    k += 1
                    while k < n:
                        if code[k] == "\\" and k + 1 < n:
                            k += 2
                            continue
                        if code[k] == '"':
                            k += 1
                            break
                        k += 1
                    continue
                ch_end = _match_char_literal_end(code, k)
                if ch_end is not None:
                    k = ch_end
                    continue
                if code[k] == "[":
                    bdepth += 1
                elif code[k] == "]":
                    bdepth -= 1
                k += 1
            if bdepth == 0:
                k = _skip_ws_and_comments(code, k)
                if k < n and code[k] == '"':
                    return k + 1
    return None


def _scan_interp_string(
    code: str,
    start: int,
    strip_comments: bool,
    string_spans: list[str] | None = None,
    preceded_by_ident: bool | None = None,
) -> tuple[str, int]:
    """Scan a Lean 4 interpolated string `<prefix> "..."` recursively.

    Lean 4 escapes literal `{` via `\\{` (NOT `{{`; `{{` opens an interpolation starting with `{`).
    """
    n = len(code)
    after_quote = _match_interp_string_prefix(code, start, preceded_by_ident=preceded_by_ident)
    assert after_quote is not None
    # Preserve comments between prefix and `"` as spaces when stripping
    prefix_raw = code[start:after_quote]
    if strip_comments and ("--" in prefix_raw or "/-" in prefix_raw):
        prefix_clean, _ = _lex_segment(
            prefix_raw[:-1], 0, stop_at_rbrace=False, strip_comments=True
        )
        out: list[str] = [prefix_clean + '"']
    else:
        out = [prefix_raw]
    lit_buf: list[str] = []
    i = after_quote

    while i < n:
        ch = code[i]
        if ch == "\\" and i + 1 < n:
            pair = code[i : i + 2]
            out.append(pair)
            lit_buf.append(pair)
            i += 2
            continue
        if ch == '"':
            out.append('"')
            if string_spans is not None:
                # Record the entire interpolated string span (including `{ ... }`) so any `/-` or `-/`
                # inside interpolated expressions is also caught by `has_comment_delimiter_in_string`.
                string_spans.append(code[after_quote:i])
            return "".join(out), i + 1
        if ch == "{":
            if string_spans is not None and lit_buf:
                string_spans.append("".join(lit_buf))
                lit_buf = []
            out.append("{")
            inner, i = _lex_segment(
                code,
                i + 1,
                stop_at_rbrace=True,
                strip_comments=strip_comments,
                string_spans=string_spans,
            )
            out.append(inner)
            if i < n and code[i] == "}":
                out.append("}")
                i += 1
            continue
        out.append(ch)
        lit_buf.append(ch)
        i += 1
    if string_spans is not None:
        string_spans.append(code[after_quote:n])
    return "".join(out), n


def _lex_segment(
    code: str,
    start: int,
    stop_at_rbrace: bool,
    strip_comments: bool,
    string_spans: list[str] | None = None,
) -> tuple[str, int]:
    """Single-pass Lean 4 lexer over `code[start:]`, optionally stopping at unmatched `}`."""
    out: list[str] = []
    i = start
    n = len(code)
    block_depth = 0
    brace_depth = 0
    prev_was_ident = False

    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            prev_was_ident = False
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  " if strip_comments else "/-")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  " if strip_comments else "-/")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" " if strip_comments else ch)
                i += 1
            continue

        if stop_at_rbrace:
            if ch == "{":
                brace_depth += 1
                prev_was_ident = False
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                if brace_depth == 0:
                    return "".join(out), i
                brace_depth -= 1
                prev_was_ident = False
                out.append(ch)
                i += 1
                continue

        # 1. Guillemet-escaped identifier `«...»`
        if ch == "«":
            end_g = code.find("»", i + 1)
            end_pos = (end_g + 1) if end_g != -1 else n
            out.append(code[i:end_pos])
            prev_was_ident = False
            i = end_pos
            continue

        # 2. Interpolated string (`s!"..."`, `s! /- -/ "..."`, `dbg_trace "..."`)
        if _match_interp_string_prefix(code, i, preceded_by_ident=prev_was_ident) is not None:
            seg, end_pos = _scan_interp_string(
                code,
                i,
                strip_comments=strip_comments,
                string_spans=string_spans,
                preceded_by_ident=prev_was_ident,
            )
            out.append(seg)
            prev_was_ident = False
            i = end_pos
            continue

        # 3. Raw string literal `r#*"..."#*`
        raw_end = _match_raw_string_end(code, i, preceded_by_ident=prev_was_ident)
        if raw_end is not None:
            seg = code[i:raw_end]
            out.append(seg)
            if string_spans is not None:
                string_spans.append(seg)
            prev_was_ident = False
            i = raw_end
            continue

        # 4. Standard string literal `"..."` (may span multiple lines in Lean 4)
        if ch == '"':
            j = i + 1
            while j < n:
                if code[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if code[j] == '"':
                    j += 1
                    break
                j += 1
            seg = code[i:j]
            out.append(seg)
            if string_spans is not None:
                string_spans.append(seg)
            prev_was_ident = False
            i = j
            continue

        # 5. Character literal `'c'` / `'\"'` / `'\n'`
        char_end = _match_char_literal_end(code, i, preceded_by_ident=prev_was_ident)
        if char_end is not None:
            out.append(code[i:char_end])
            prev_was_ident = False
            i = char_end
            continue

        # 6. Line comment `-- ...`
        if ch == "-" and nxt == "-":
            prev_was_ident = False
            while i < n and code[i] != "\n":
                out.append(" " if strip_comments else code[i])
                i += 1
            continue

        # 7. Nested block comment `/- ... -/` (Lean 4 consumes 3 chars for outer `/--` and `/-!`)
        if ch == "/" and nxt == "-":
            block_depth = 1
            prev_was_ident = False
            if code[i : i + 3] in {"/--", "/-!"}:
                out.append("   " if strip_comments else code[i : i + 3])
                i += 3
            else:
                out.append("  " if strip_comments else "/-")
                i += 2
            continue

        # 8. Consume ordinary `isIdFirst` identifiers atomically (e.g. `a!'`, `℘'`, `a!r`)
        if _is_ident_start(ch):
            j = i + 1
            while j < n and _is_ident_char(code[j]):
                j += 1
            out.append(code[i:j])
            prev_was_ident = True
            i = j
            continue

        prev_was_ident = False
        out.append(ch)
        i += 1

    return "".join(out), i


def skip_lean_literal_or_ident(
    code: str, start: int, preceded_by_ident: bool | None = None
) -> int | None:
    """If `code[start:]` begins a guillemet, interpolated string, raw string, string, or char,
    return the end index after it."""
    n = len(code)
    if start >= n:
        return None
    ch = code[start]
    if ch == "«":
        end_g = code.find("»", start + 1)
        return (end_g + 1) if end_g != -1 else n
    if _match_interp_string_prefix(code, start, preceded_by_ident=preceded_by_ident) is not None:
        _, end_pos = _scan_interp_string(
            code, start, strip_comments=False, preceded_by_ident=preceded_by_ident
        )
        return end_pos
    raw_end = _match_raw_string_end(code, start, preceded_by_ident=preceded_by_ident)
    if raw_end is not None:
        return raw_end
    if ch == '"':
        j = start + 1
        while j < n:
            if code[j] == "\\" and j + 1 < n:
                j += 2
                continue
            if code[j] == '"':
                return j + 1
            j += 1
        return n
    return _match_char_literal_end(code, start, preceded_by_ident=preceded_by_ident)


def strip_lean_comments(code: str) -> str:
    """Single-pass Lean 4 comment stripper preserving line breaks & character offsets."""
    cleaned, _ = _lex_segment(code, 0, stop_at_rbrace=False, strip_comments=True)
    return cleaned


def has_comment_delimiter_in_string(code: str) -> bool:
    """True if any standard, raw, or interpolated string literal (including multiline) contains
    `/-` or `-/`, neutralizing string-to-comment lexer desync attacks."""
    spans: list[str] = []
    _lex_segment(code, 0, stop_at_rbrace=False, strip_comments=True, string_spans=spans)
    return any("/-" in s or "-/" in s for s in spans)


def _is_allowed_spec_notation_atom(inner: str) -> bool:
    """Strict positive allowlist for quoted notation atoms in `Specs/` files.

    Permits ONLY:
      1. Pure non-ASCII Unicode math symbols (excluding guillemets `«`/`»`), OR
      2. A single safe ASCII operator from `_SAFE_SINGLE_ASCII_NOTATION_ATOMS`.

    Rejects all backslashes/escapes, quotes, comment delimiters (`/` or `-`), braces, `@`, `#`,
    guillemets, and ASCII words/multi-char sequences — eliminating Lean-vs-Python lexer desync
    via custom notation by construction.
    """
    if "\\" in inner:
        return False
    atom = inner.strip()
    if not atom:
        return False
    if len(atom) == 1 and atom in _SAFE_SINGLE_ASCII_NOTATION_ATOMS:
        return True
    return all(ch.isspace() or (ord(ch) >= 0x80 and ch not in {"«", "»"}) for ch in atom)


def _is_hazardous_notation_inner(inner: str) -> bool:
    return not _is_allowed_spec_notation_atom(inner)


def has_hazardous_notation_atom(code: str, strip_comments: bool = True) -> bool:
    """True if any `notation`/`prefix`/`infix*`/`postfix` command (including multiline ones) defines
    a quoted token atom containing backslash/hex/unicode escapes, quotes, comment delimiters,
    guillemets, braces, `@`, or parser/interpolation macro overrides (e.g. `"s!"`, `"r"`)."""
    src = strip_lean_comments(code) if strip_comments else code
    n = len(src)
    i = 0

    while i < n:
        if not strip_comments:
            i2 = _skip_ws_and_comments(src, i)
            if i2 != i:
                i = i2
                continue
        skipped = skip_lean_literal_or_ident(src, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue
        if _is_ident_start(src[i]):
            j = i + 1
            while j < n and _is_ident_char(src[j]):
                j += 1
            word = src[i:j]
            if word in _NOTATION_CMD_KEYWORDS and (i == 0 or src[i - 1] not in {".", "`"}):
                # Scan notation command across newlines up to top-level `=>` or column-0 reserved cmd
                k = j
                pdepth = 0
                at_line_start = False
                while k < n:
                    if not strip_comments:
                        k2 = _skip_ws_and_comments(src, k)
                        if k2 != k:
                            if "\n" in src[k:k2]:
                                at_line_start = True
                            k = k2
                            continue
                    if src[k] == "\n":
                        at_line_start = True
                        k += 1
                        continue
                    if src[k].isspace():
                        k += 1
                        continue
                    if src[k] == '"':
                        at_line_start = False
                        s_end = k + 1
                        while s_end < n:
                            if src[s_end] == "\\" and s_end + 1 < n:
                                s_end += 2
                                continue
                            if src[s_end] == '"':
                                break
                            s_end += 1
                        inner = src[k + 1 : s_end]
                        if _is_hazardous_notation_inner(inner):
                            return True
                        k = min(n, s_end + 1)
                        continue
                    raw_end = _match_raw_string_end(src, k, preceded_by_ident=False)
                    if raw_end is not None:
                        at_line_start = False
                        inner_raw = src[k:raw_end]
                        if _is_hazardous_notation_inner(inner_raw):
                            return True
                        k = raw_end
                        continue
                    sk = skip_lean_literal_or_ident(src, k, preceded_by_ident=False)
                    if sk is not None:
                        at_line_start = False
                        k = sk
                        continue
                    ch_k = src[k]
                    if ch_k in "({[":
                        at_line_start = False
                        pdepth += 1
                        k += 1
                        continue
                    if ch_k in ")}]":
                        at_line_start = False
                        pdepth = max(0, pdepth - 1)
                        k += 1
                        continue
                    if pdepth == 0 and ch_k == "=" and k + 1 < n and src[k + 1] == ">":
                        k += 2
                        break
                    if pdepth == 0 and _is_ident_start(ch_k):
                        w_end = k + 1
                        while w_end < n and _is_ident_char(src[w_end]):
                            w_end += 1
                        w = src[k:w_end]
                        if at_line_start and w in _NOTATION_HARD_STOP_KEYWORDS:
                            break
                        at_line_start = False
                        k = w_end
                        continue
                    at_line_start = False
                    k += 1
                i = max(j, k)
                continue
            i = j
            continue
        i += 1
    return False


def extract_attribute_blocks(code: str, strip_comments: bool = True) -> list[str]:
    """Extract the full contents of every `@[...]` and `attribute [...]` block using a balanced
    bracket scanner (immune to `]` embedded inside strings such as `@[deprecated \"]\", extern]`)."""
    stripped = strip_lean_comments(code) if strip_comments else code
    n = len(stripped)
    i = 0
    blocks: list[str] = []

    while i < n:
        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue

        bracket_start = -1
        if stripped[i] == "@" and i + 1 < n and stripped[i + 1] == "[":
            bracket_start = i + 1
        elif _is_ident_start(stripped[i]):
            w_end = i + 1
            while w_end < n and _is_ident_char(stripped[w_end]):
                w_end += 1
            if stripped[i:w_end] == "attribute" and (i == 0 or stripped[i - 1] != "."):
                k = _skip_ws_and_comments(stripped, w_end)
                if k < n and stripped[k] == "[":
                    bracket_start = k
            if bracket_start == -1:
                i = w_end
                continue

        if bracket_start != -1:
            j = bracket_start + 1
            depth = 1
            while j < n and depth > 0:
                sk = skip_lean_literal_or_ident(stripped, j, preceded_by_ident=False)
                if sk is not None:
                    j = sk
                    continue
                if _is_ident_start(stripped[j]):
                    j += 1
                    while j < n and _is_ident_char(stripped[j]):
                        j += 1
                    continue
                if stripped[j] == "[":
                    depth += 1
                elif stripped[j] == "]":
                    depth -= 1
                    if depth == 0:
                        blocks.append(stripped[bracket_start + 1 : j])
                        j += 1
                        break
                j += 1
            i = j
            continue

        i += 1
    return blocks


def extract_imports(code: str) -> list[str]:
    """Lexer-aware extractor for every `import` statement (including same-line multi-imports,
    optional `all`/`public`/`private`/`meta` modifiers, and guillemet module names)."""
    stripped = strip_lean_comments(code)
    n = len(stripped)
    i = 0
    depth = 0
    imports: list[str] = []

    while i < n:
        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue
        ch = stripped[i]
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue

        if _is_ident_start(ch):
            w_end = i + 1
            while w_end < n and _is_ident_char(stripped[w_end]):
                w_end += 1
            if depth == 0 and stripped[i:w_end] == "import" and (i == 0 or stripped[i - 1] != "."):
                k = w_end
                while True:
                    while k < n and stripped[k].isspace():
                        k += 1
                    parts: list[str] = []
                    while k < n:
                        if stripped[k] == "«":
                            eg = stripped.find("»", k + 1)
                            if eg == -1:
                                parts.append(stripped[k:n])
                                k = n
                                break
                            # Preserve guillemets so escaped path segments (`«..»`, `«.lake»`) cannot
                            # masquerade as plain module identifiers in import allowlist checks.
                            parts.append(stripped[k : eg + 1])
                            k = eg + 1
                        elif _is_ident_char(stripped[k]) or stripped[k] == ".":
                            parts.append(stripped[k])
                            k += 1
                        else:
                            break
                    token = "".join(parts)
                    if not token:
                        break
                    if token in _IMPORT_MODIFIERS:
                        continue
                    imports.append(token)
                    break
                i = max(w_end, k)
                continue
            i = w_end
            continue
        i += 1
    return imports


def extract_set_options(code: str) -> list[tuple[str, str]]:
    """Lexer-aware extractor for every `set_option <name> <val>` at ANY delimiter depth
    (including inside `(set_option ... in ...)` and interpolated string `{ ... }` expressions).

    Returns `(normalized_option_name, first_value_token)` with guillemets stripped from option name.
    """
    stripped = strip_lean_comments(code)
    n = len(stripped)
    i = 0
    options: list[tuple[str, str]] = []

    def _read_dotted_ident(pos: int) -> tuple[str, int]:
        parts: list[str] = []
        k = pos
        while k < n:
            if stripped[k] == "«":
                eg = stripped.find("»", k + 1)
                if eg == -1:
                    parts.append(stripped[k + 1 : n])
                    k = n
                    break
                parts.append(stripped[k + 1 : eg])
                k = eg + 1
            elif _is_ident_char(stripped[k]) or stripped[k] == ".":
                parts.append(stripped[k])
                k += 1
            else:
                break
        return "".join(parts), k

    while i < n:
        after_interp_q = _match_interp_string_prefix(stripped, i, preceded_by_ident=False)
        if after_interp_q is not None:
            k = after_interp_q
            while k < n:
                ch_s = stripped[k]
                if ch_s == "\\" and k + 1 < n:
                    k += 2
                    continue
                if ch_s == '"':
                    k += 1
                    break
                if ch_s == "{":
                    inner, k = _lex_segment(
                        stripped, k + 1, stop_at_rbrace=True, strip_comments=False
                    )
                    options.extend(extract_set_options(inner))
                    if k < n and stripped[k] == "}":
                        k += 1
                    continue
                k += 1
            i = k
            continue

        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue

        if _is_ident_start(stripped[i]):
            j = i + 1
            while j < n and _is_ident_char(stripped[j]):
                j += 1
            word = stripped[i:j]
            if word == "set_option" and (i == 0 or stripped[i - 1] not in {".", "`"}):
                k = j
                while k < n and stripped[k].isspace():
                    k += 1
                opt_name, k = _read_dotted_ident(k)
                while k < n and stripped[k].isspace():
                    k += 1
                val_start = k
                if k < n and stripped[k] == '"':
                    sk_v = skip_lean_literal_or_ident(stripped, k, preceded_by_ident=False)
                    k = sk_v if sk_v is not None else k + 1
                else:
                    while k < n and not stripped[k].isspace() and stripped[k] not in {")", "]", "}", ";"}:
                        k += 1
                opt_val = stripped[val_start:k]
                if opt_name:
                    options.append((opt_name, opt_val))
                i = max(j, k)
                continue
            i = j
            continue
        i += 1
    return options


def extract_open_and_namespace_targets(code: str) -> list[str]:
    """Lexer-aware extractor for every target identifier in `open ...` (at ANY delimiter depth,
    including `(open Nat\\n  Int\\n  IO\\nin 0)`, guillemet-escaped namespaces like `open «in»\\n IO`,
    and nested inside interpolated string `{ ... }` expressions) and `namespace ...` commands."""
    stripped = strip_lean_comments(code)
    n = len(stripped)
    i = 0
    targets: list[str] = []

    def _read_dotted_ident(pos: int) -> tuple[str, int, bool]:
        parts: list[str] = []
        k = pos
        has_guillemet = False
        while k < n:
            if stripped[k] == "«":
                has_guillemet = True
                eg = stripped.find("»", k + 1)
                if eg == -1:
                    parts.append(stripped[k + 1 : n])
                    k = n
                    break
                parts.append(stripped[k + 1 : eg])
                k = eg + 1
            elif _is_ident_char(stripped[k]) or stripped[k] == ".":
                parts.append(stripped[k])
                k += 1
            else:
                break
        return "".join(parts), k, has_guillemet

    while i < n:
        # Recursively inspect executable Lean expressions inside interpolated strings (`s!"{ ... }"`)
        after_interp_q = _match_interp_string_prefix(stripped, i, preceded_by_ident=False)
        if after_interp_q is not None:
            k = after_interp_q
            while k < n:
                ch_s = stripped[k]
                if ch_s == "\\" and k + 1 < n:
                    k += 2
                    continue
                if ch_s == '"':
                    k += 1
                    break
                if ch_s == "{":
                    inner, k = _lex_segment(
                        stripped, k + 1, stop_at_rbrace=True, strip_comments=False
                    )
                    targets.extend(extract_open_and_namespace_targets(inner))
                    if k < n and stripped[k] == "}":
                        k += 1
                    continue
                k += 1
            i = k
            continue

        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue
        ch = stripped[i]

        if _is_ident_start(ch):
            j = i
            while j < n and _is_ident_char(stripped[j]):
                j += 1
            word = stripped[i:j]
            if i > 0 and stripped[i - 1] == ".":
                i = j
                continue
            if word in {"namespace", "with_weak_namespace"}:
                k = j
                while k < n and stripped[k].isspace():
                    k += 1
                tok, k, _ = _read_dotted_ident(k)
                if tok:
                    targets.append(tok)
                i = max(j, k)
                continue
            if word == "open":
                k = j
                while k < n:
                    while k < n and stripped[k].isspace():
                        k += 1
                    if k >= n:
                        break
                    if stripped[k] == "(":
                        # Skip `(x y)` explicit member list
                        pdepth = 1
                        k += 1
                        while k < n and pdepth > 0:
                            sk = skip_lean_literal_or_ident(stripped, k, preceded_by_ident=False)
                            if sk is not None:
                                k = sk
                                continue
                            if _is_ident_start(stripped[k]):
                                k += 1
                                while k < n and _is_ident_char(stripped[k]):
                                    k += 1
                                continue
                            if stripped[k] == "(":
                                pdepth += 1
                            elif stripped[k] == ")":
                                pdepth -= 1
                            k += 1
                        continue
                    if stripped[k] in {"#", "@", ";", ":", "=", ")", "]", "}"}:
                        break
                    tok, next_k, is_guil = _read_dotted_ident(k)
                    if not tok:
                        break
                    if not is_guil and tok in _OPEN_STOP_KEYWORDS:
                        break
                    k = next_k
                    if not is_guil and tok in {"scoped", "hiding", "renaming"}:
                        continue
                    targets.append(tok)
                i = max(j, k)
                continue
            i = j
            continue
        i += 1
    return targets


def _looks_like_equation_arm(stripped: str, bar_idx: int) -> bool:
    """True iff top-level `|` at `bar_idx` starts an equation-compiler arm `| pat => ...`."""
    n = len(stripped)
    i = bar_idx + 1
    depth = 0
    while i < n:
        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue
        ch = stripped[i]
        if _is_ident_start(ch):
            i += 1
            while i < n and _is_ident_char(stripped[i]):
                i += 1
            continue
        nxt = stripped[i + 1] if i + 1 < n else ""
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == "=" and nxt == ">":
                return True
            if ch == "|" or (ch == ":" and nxt == "=") or ch == ";":
                return False
        i += 1
    return False


def split_declaration_head(spec_code: str) -> str:
    """Return the signature portion of a Lean 4 declaration before its top-level `:=` or pattern arm."""
    stripped = strip_lean_comments(spec_code)
    n = len(stripped)
    i = 0
    depth = 0
    seen_top_colon = False
    local_let_pending = 0
    in_match = False
    is_def_like = bool(
        re.match(
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*(?:def|abbrev)\b",
            stripped,
        )
    )

    while i < n:
        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue

        ch = stripped[i]
        nxt = stripped[i + 1] if i + 1 < n else ""

        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue

        if _is_ident_start(ch):
            w_end = i + 1
            while w_end < n and _is_ident_char(stripped[w_end]):
                w_end += 1
            if depth == 0 and seen_top_colon and (i == 0 or stripped[i - 1] != "."):
                word = stripped[i:w_end]
                if word in {"let", "have"}:
                    local_let_pending += 1
                elif local_let_pending > 0 and word == "from":
                    local_let_pending -= 1
                elif word == "match":
                    in_match = True
            i = w_end
            continue

        if depth == 0:
            if (
                ch == "|"
                and nxt not in {"|", ">"}
                and (i == 0 or stripped[i - 1] != "|")
                and seen_top_colon
                and local_let_pending == 0
                and not in_match
                and _looks_like_equation_arm(stripped, i)
            ):
                return spec_code[:i].rstrip()

            if ch == ":" and nxt == "=":
                if local_let_pending > 0:
                    local_let_pending -= 1
                    i += 2
                    continue
                if seen_top_colon or is_def_like:
                    return spec_code[:i].rstrip()
                i += 2
                continue

            if ch == ":" and nxt != "=":
                prev = stripped[i - 1] if i > 0 else ""
                if prev != ":":
                    seen_top_colon = True

        i += 1

    return spec_code.strip()


def _scan_top_level_declarations(code: str) -> list[tuple[str, str | None, int, int]]:
    """Scan depth-0 top-level declarations returning `(keyword, declared_name, kw_start, kw_end)`.

    Handles same-line declarations, Unicode names, guillemet names, universe-polymorphic
    `foo.{u}`, and `example`.
    """
    stripped = strip_lean_comments(code)
    n = len(stripped)
    i = 0
    depth = 0
    results: list[tuple[str, str | None, int, int]] = []

    while i < n:
        skipped = skip_lean_literal_or_ident(stripped, i, preceded_by_ident=False)
        if skipped is not None:
            i = skipped
            continue
        ch = stripped[i]
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue

        if _is_ident_start(ch):
            j = i
            while j < n and _is_ident_char(stripped[j]):
                j += 1
            word = stripped[i:j]
            if (
                depth == 0
                and word in _TOP_DECL_KEYWORDS
                and (i == 0 or (not _is_ident_char(stripped[i - 1]) and stripped[i - 1] != "."))
            ):
                if word == "example":
                    results.append(("example", None, i, j))
                    i = j
                    continue
                k = j
                while k < n and stripped[k].isspace():
                    k += 1
                decl_name: str | None = None
                if k < n and stripped[k] == "«":
                    end_g = stripped.find("»", k + 1)
                    if end_g != -1:
                        decl_name = stripped[k + 1 : end_g]
                        k = end_g + 1
                elif k < n and _is_ident_start(stripped[k]):
                    m_end = k
                    while m_end < n:
                        c = stripped[m_end]
                        if c == "." and m_end + 1 < n and stripped[m_end + 1] == "{":
                            break
                        if _is_ident_char(c) or c == ".":
                            m_end += 1
                        else:
                            break
                    cand = stripped[k:m_end]
                    if cand and not cand.startswith(".") and not cand.endswith("."):
                        decl_name = cand
                        k = m_end
                results.append((word, decl_name, i, j))
                i = k
                continue
            i = j
            continue

        i += 1
    return results


def extract_declared_name(code: str) -> str | None:
    """Return the first top-level declared Lean identifier in `code`, ignoring comments."""
    for _kw, name, _s, _e in _scan_top_level_declarations(code):
        if name is not None:
            return name
    return None


def count_top_level_declarations(code: str) -> int:
    """Count top-level Lean declarations (including same-line, guillemet, Unicode, and `example`)."""
    return len(_scan_top_level_declarations(code))


def find_top_level_example_spans(code: str) -> list[tuple[int, int]]:
    """Return exact `(start, end)` offsets of every top-level `example` keyword in `code`."""
    return [(s, e) for kw, _name, s, e in _scan_top_level_declarations(code) if kw == "example"]


def is_definitional_decl(code: str) -> bool:
    """True if `code` declares a non-partial `def` or `abbrev` (eligible for `simp only [...]`)."""
    cleaned = strip_lean_comments(code)
    return bool(
        re.search(
            r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
            r"(?:def|abbrev)\s+[^\W\d]",
            cleaned,
        )
    )
