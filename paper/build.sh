#!/usr/bin/env bash
# Build the paper with the LaTeX pinned in flake.nix. Auxiliary files
# and every cache stay in tools/ inside the repository.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tools="$root/tools"
nix build "$root#tex" --out-link "$tools/tex"
mkdir -p "$tools/paper" "$tools/tex-home"
# The printed statements and the tables of measurements are generated
# from the theories and the raw results at every build.
python3 "$root/paper/proof_statements.py" > "$tools/paper/proof-statements.tex"
# The map from every numbered result to its Isabelle facts. It fails if a
# result has no entry or names a fact that no theory declares.
python3 "$root/paper/statement_map.py" > "$tools/paper/statement-map.tex"
python3 "$root/paper/measurements.py" > "$tools/paper/measurements.tex"
python3 "$root/paper/byhand.py" > /dev/null
export TEXINPUTS="$tools/paper:"
export HOME="$tools/tex-home" TEXMFVAR="$tools/tex-home/texmf-var" \
  TEXMFCONFIG="$tools/tex-home/texmf-config" TMPDIR="$tools/tex-home"
cd "$root/paper"
# Every Isabelle name printed with \isa{} must still occur in the proofs
# (or, for a program name, in the C++ sources).
stale=""
for name in $(grep -o '\\isa{[^}]*}' paper.tex | sed 's/^\\isa{//; s/}$//; s/\\_/_/g' | sort -u); do
  case "$name" in *[!A-Za-z0-9_\']*) continue ;; esac
  grep -rqw --include='*.thy' --exclude-dir=third_party -e "$name" "$root/proof" && continue
  grep -qw -e "Mikan_$name" "$root/proof/ROOT" && continue
  grep -rqw -e "$name" "$root/src" "$root/include" "$root/tests" && continue
  stale="$stale $name"
done
if [ -n "$stale" ]; then
  echo "The paper names facts that the proofs no longer contain:$stale" >&2
  exit 1
fi
"$tools/tex/bin/latexmk" -pdf -interaction=nonstopmode -halt-on-error \
  -outdir="$tools/paper" paper.tex
cp "$tools/paper/paper.pdf" "$root/paper/paper.pdf"
echo "$root/paper/paper.pdf"
