#!/usr/bin/env bash
# Fetch the pinned proof toolchain. Needs Nix; safe to rerun.
#
#   - Isabelle2026, AFP, the Isabelle Graph Library and LLVM, from flake.nix, linked into tools/nix
#   - Isabelle-LLVM with Time, a git submodule pinned in this repository
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
nix=(nix --extra-experimental-features "nix-command flakes")

echo "==> Isabelle-LLVM with Time submodule"
git -C "$root" submodule update --init proof/third_party/isabelle_llvm_time

echo "==> Isabelle2026, AFP, the Isabelle Graph Library and LLVM (for native/export.sh)"
mkdir -p "$root/tools/nix"
for package in isabelle afp graph-library llvm; do
  "${nix[@]}" build "$root#$package" --out-link "$root/tools/nix/$package"
done

"$root/proof/isabelle.sh" version
echo "Done. Next: proof/build.sh"
