#!/usr/bin/env bash
# Check the general target theorem and both unconditioned predecessor estimates.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "${TMPDIR:-/tmp}/relaxed-general.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build RelaxedCollatz.Coverage >"$out/build.log" 2>&1 || {
  tail -n 80 "$out/build.log" >&2
  exit 1
}
cat >"$out/General.lean" <<'LEAN'
import RelaxedCollatz.Coverage
open RelaxedCollatz RelaxedCollatz.Hole35Light
#print Fwd
#print relaxedPath
#print Sparse.OrdinaryLower
#print ReverseWord.WordBound
#print AbundantAncestors
#print axioms relaxedPath
example (x m : ℕ) (_ : 0 < x) (_ : 0 < m) (hm : m % 3 ≠ 0) : Fwd x m :=
  relaxedPath x m hm
example (x : ℕ) : AbundantAncestors x :=
  ReverseWord.abundant_of_words ReverseWord.Selected.Retain.word_bound x
LEAN
lake env lean "$out/General.lean"
lake env leanexport RelaxedCollatz.Coverage -- RelaxedCollatz.relaxedPath >"$out/general.export"
lake env leanchecker --from-export "$out/general.export"
checker="$(lean --print-prefix)/bin/nanoda_bin"
if [[ ! -x "$checker" ]]; then
  checker=$(command -v nanoda_bin)
fi
cp scripts/general.json "$out/"
(cd "$out" && "$checker" general.json)
