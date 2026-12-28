# syntax=docker/dockerfile:1
FROM debian:bookworm-slim

ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.37.0-rc1

RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        bubblewrap \
        ca-certificates \
        curl \
        git \
        python3 \
        python3-pip \
        python3-venv \
    && rm -rf /var/lib/apt/lists/*

# Run as a non-root user (required by `lake comparator` / `lake check` bubblewrap sandboxing)
RUN useradd -m -s /bin/bash p2l
USER p2l
WORKDIR /home/p2l

ENV PATH="/home/p2l/.elan/bin:/home/p2l/.local/bin:${PATH}"

RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "${LEAN_TOOLCHAIN}" \
    && lean --version \
    && lake --version

COPY --chown=p2l:p2l pyproject.toml README.md LICENSE STANDARD.md config.example.toml /home/p2l/app/
COPY --chown=p2l:p2l paper2lean /home/p2l/app/paper2lean
COPY --chown=p2l:p2l toolkit /home/p2l/app/toolkit
COPY --chown=p2l:p2l examples /home/p2l/app/examples
COPY --chown=p2l:p2l tests /home/p2l/app/tests

WORKDIR /home/p2l/app
RUN python3 -m pip install --user --break-system-packages --no-deps -e .

ENTRYPOINT ["paper2lean"]
CMD ["--help"]
