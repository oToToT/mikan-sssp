{
  description = "Mikan: pinned toolchains for the proofs, the paper and the video";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    # The Archive of Formal Proofs for Isabelle2026.
    afp = {
      url = "github:isabelle-prover/mirror-afp-2026/02bdc37b13f895ff8343ec4ba42ed603a9555dc1";
      flake = false;
    };
    graph-library = {
      url = "github:mabdula/Isabelle-Graph-Library/a757f36c1ab6ffd7636893d127b114bd6a2d6d2d";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, afp, graph-library }:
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
        # The explainer video (video/): Manim, ffmpeg, mkvtoolnix.
        video = pkgs.callPackage ./video/video.nix { };
        # opt checks and rewrites the exported LLVM text (native/export.sh).
        llvm = pkgs.llvm;
        # GoogleTest sources for the C++ tests (CMakeLists.txt), which build them
        # with the project's compiler.
        googletest = pkgs.gtest.src;
        afp = pkgs.runCommand "afp-2026" { } "ln -s ${afp} $out";
        graph-library = pkgs.runCommand "isabelle-graph-library" { } ''
          cp -r ${graph-library} $out
          chmod -R u+w $out
          # Isabelle2026 added set difference with the library's vertex-removal
          # symbol. Hide the new notation where the library defines its own.
          substituteInPlace "$out/Set_Graphs/Undirected_Graphs/Undirected_Set_Graphs.thy" \
            --replace-fail 'definition remove_vertices_graph' \
            'no_notation set_difference (infixl "\<setminus>" 65)

          definition remove_vertices_graph'
        '';
      });
    };
}
