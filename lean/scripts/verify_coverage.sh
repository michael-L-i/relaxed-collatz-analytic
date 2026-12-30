#!/usr/bin/env bash
# Verify the public statement, then replay the theorem and its dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${TMPDIR:-/tmp}/relaxed-check.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build Attempts.Target >"$out/build.log" 2>&1 || {
  tail -n 80 "$out/build.log" >&2
  exit 1
}
cat >"$out/Statement.lean" <<'LEAN'
import Attempts.Target
#print RelaxedCollatz.Reach
#print RelaxedCollatz.RelaxedCoverage
#print RelaxedCollatz.relaxedCoverage
#print axioms RelaxedCollatz.relaxedCoverage
#print axioms RelaxedCollatz.pathFromOne
example : ∀ n : ℕ, 0 < n → RelaxedCollatz.Reach n := RelaxedCollatz.relaxedCoverage
LEAN
lake env lean "$out/Statement.lean"
lake env leanexport RelaxedCollatz.Coverage -- RelaxedCollatz.relaxedCoverage >"$out/coverage.export"
lake env leanchecker --from-export "$out/coverage.export"
checker="$(lean --print-prefix)/bin/nanoda_bin"
if [[ ! -x "$checker" ]]; then
  checker=$(command -v nanoda_bin || true)
fi
if [[ -z "$checker" ]]; then
  echo 'Nanoda is unavailable. Only the Lean kernel replay ran.' >&2
  exit 1
fi
cp scripts/coverage-nanoda.json "$out/"
(cd "$out" && "$checker" coverage-nanoda.json)
