#!/usr/bin/env bash
set -euo pipefail

export PATH="${HOME}/.cargo/bin:${HOME}/.elan/bin:${PATH}"
CRATE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$CRATE_DIR/../.." && pwd)"
MANIFEST="$REPO_ROOT/rust/Cargo.toml"
cd "$REPO_ROOT"

cargo fmt --manifest-path "$MANIFEST" -p honour-swarm -- --check
cargo clippy --offline --manifest-path "$MANIFEST" -p honour-swarm --all-targets -- -D warnings

TMP_GOLDEN="$(mktemp -t honour_swarm_lean_golden.XXXXXX)"
trap 'rm -f "$TMP_GOLDEN"' EXIT
if ! (cd lean && lake env lean "$CRATE_DIR/scripts/export_lean_goldens.lean") > "$TMP_GOLDEN"; then
    cat "$TMP_GOLDEN" >&2
    exit 1
fi
cmp "$TMP_GOLDEN" "$CRATE_DIR/tests/golden/honour_swarm_ref.json"

cargo test --offline --manifest-path "$MANIFEST" -p honour-swarm
