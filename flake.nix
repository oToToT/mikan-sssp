{
  description = "Mikan: pinned toolchains for the proofs and the paper";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    # The Archive of Formal Proofs for Isabelle2026.
    afp = {
      url = "github:isabelle-prover/mirror-afp-2026/02bdc37b13f895ff8343ec4ba42ed603a9555dc1";
      flake = false;
    };
    # The Isabelle Graph Library and the AFP for Isabelle2025-2, the release it
    # needs, for proof/graph_library.
    afp-2025-2 = {
      url = "github:isabelle-prover/mirror-afp-2025-2/fa30b560ab754bfbb7a721ee45a921d4b3c04358";
      flake = false;
    };
    graph-library = {
      url = "github:mabdula/Isabelle-Graph-Library/a757f36c1ab6ffd7636893d127b114bd6a2d6d2d";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, afp, afp-2025-2, graph-library }:
    let
      # The platforms with an Isabelle2026 release that nixpkgs supports.
      systems = [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      packages = forAllSystems (pkgs: {
        # LaTeX for the paper (paper/build.sh): Libertine fonts, biblatex with biber.
        tex = pkgs.texliveSmall.withPackages (ps: with ps; [
          latexmk biblatex biber csquotes cleveref booktabs microtype xcolor mathtools
          libertine newtx inconsolata fontaxes mweights kastrup parskip xurl
          algorithm2e ifoddpage relsize pgf
        ]);
        # The proof toolchain (proof/setup.sh).
        isabelle = pkgs.callPackage ./proof/isabelle.nix { };
        afp = pkgs.runCommand "afp-2026" { } "ln -s ${afp} $out";
        # The Graph Library comparison (proof/graph_library/build.sh). The
        # library's sessions build PDF documents, which needs LaTeX, and a
        # session's own options win over `isabelle build -o`; switch them off.
        isabelle-2025-2 = pkgs.callPackage ./proof/isabelle.nix { version = "2025-2"; };
        afp-2025-2 = pkgs.runCommand "afp-2025-2" { } "ln -s ${afp-2025-2} $out";
        graph-library = pkgs.runCommand "isabelle-graph-library" { } ''
          cp -r ${graph-library} $out
          chmod -R u+w $out
          find $out -name ROOT -exec sed -i 's/document = pdf/document = false/' {} +
        '';
      });
    };
}
