#!/usr/bin/env bash
# Replay the forward statement with all arithmetic defined in TrustedMoves.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${TMPDIR:-/tmp}/relaxed-direct.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build RelaxedCollatz.Direct >"$out/build.log" 2>&1 || {
  tail -n 80 "$out/build.log" >&2
  exit 1
}
lake env leanexport RelaxedCollatz.Direct -- Independent.checked >"$out/direct.export"
lake env leanchecker --from-export "$out/direct.export"
checker="$(lean --print-prefix)/bin/nanoda_bin"
if [[ ! -x "$checker" ]]; then
  checker=$(command -v nanoda_bin)
fi
cp scripts/direct.json "$out/"
(cd "$out" && "$checker" direct.json)
