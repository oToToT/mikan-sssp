#!/usr/bin/env bash
# Build the paper with the LaTeX pinned in flake.nix. Auxiliary files
# and every cache stay in tools/ inside the repository.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tools="$root/tools"
python3 "$root/paper/proof_statements.py" --check
python3 "$root/paper/measurements.py" --check
python3 "$root/paper/byhand.py" > /dev/null
nix build "$root#tex" --out-link "$tools/tex"
mkdir -p "$tools/paper" "$tools/tex-home"
export HOME="$tools/tex-home" TEXMFVAR="$tools/tex-home/texmf-var" \
  TEXMFCONFIG="$tools/tex-home/texmf-config" TMPDIR="$tools/tex-home"
cd "$root/paper"
# Every Isabelle name printed with \isa{} must still occur in the proofs
# (or, for a program name, in the C++ sources).
stale=""
for name in $(grep -oh '\\isa{[^}]*}' paper.tex supplement.tex | sed 's/^\\isa{//; s/}$//; s/\\_/_/g' | sort -u); do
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
# The paper and its supplement refer to each other through xr-hyper, so
# each is built twice; latexmk reruns only when the other's labels changed.
for doc in paper supplement paper supplement; do
  "$tools/tex/bin/latexmk" -pdf -interaction=nonstopmode -halt-on-error \
    -outdir="$tools/paper" "$doc.tex"
done
for doc in paper supplement; do
  cp "$tools/paper/$doc.pdf" "$root/paper/$doc.pdf"
  echo "$root/paper/$doc.pdf"
done
