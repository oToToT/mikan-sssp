# An Isabelle release, as distributed, with its bundled Java, Poly/ML and
# provers. On Linux the bundled programs are patched to load their libraries
# from the Nix store, so they also run on NixOS.
{
  lib,
  stdenv,
  fetchurl,
  autoPatchelfHook,
  alsa-lib,
  fontconfig,
  freetype,
  gmp,
  libx11,
  libxext,
  libxi,
  libxrender,
  libxtst,
  zlib,
  # The proofs use Isabelle2026; the Graph Library comparison needs 2025-2.
  version ? "2026",
}:

let
  # SHA256 sums as published on each release's download page.
  releases = {
    "2026" = {
      aarch64-darwin = {
        file = "Isabelle2026_macos_arm.tar.gz";
        sha256 = "7244e596d44ee9fbb8b988ef2990474b3385fa4a7ec1343867b224a13b6ddc28";
        root = "Isabelle2026.app/Contents/Resources";
      };
      x86_64-linux = {
        file = "Isabelle2026_linux.tar.gz";
        sha256 = "858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d";
        root = "Isabelle2026";
      };
      aarch64-linux = {
        file = "Isabelle2026_linux_arm.tar.gz";
        sha256 = "edfb1670d8bdfa42488829ca0379c219b874a1e7548340c9951ffd2250da5a7f";
        root = "Isabelle2026";
      };
    };
    "2025-2" = {
      aarch64-darwin = {
        file = "Isabelle2025-2_macos.tar.gz";
        sha256 = "8f187496e295f169952e944745af9e4ae00c9c1cd2ed4cadbcf7d898e444913e";
        root = "Isabelle2025-2.app";
      };
      x86_64-linux = {
        file = "Isabelle2025-2_linux.tar.gz";
        sha256 = "a20a507bc7c1270d8be96a9f3fbec06345387789d2dc2c4d3df6260d47bfb33c";
        root = "Isabelle2025-2";
      };
      aarch64-linux = {
        file = "Isabelle2025-2_linux_arm.tar.gz";
        sha256 = "650a9669b4a087675afb34294d82ded2f0704d47d580dd9ed45cddc9f1764bdd";
        root = "Isabelle2025-2";
      };
    };
  };
  release = releases.${version}.${stdenv.hostPlatform.system};
  isLinux = stdenv.hostPlatform.isLinux;
in
stdenv.mkDerivation (
  {
    pname = "isabelle";
    inherit version;

    src = fetchurl {
      url = "https://isabelle.in.tum.de/website-Isabelle${version}/dist/${release.file}";
      inherit (release) sha256;
    };
    sourceRoot = release.root;

    # Install the release as it is: no build, and none of the generic fixups,
    # which would move doc/ and rewrite files of the bundled sources.
    dontConfigure = true;
    dontBuild = true;
    dontUpdateAutotoolsGnuConfigScripts = true;
    dontFixup = true;

    postPatch = ''
      # The VSCodium IDE bundles its own Electron; drop it.
      rm -r contrib/vscodium-*
      sed -i '/^contrib\/vscodium-/d' etc/components

      # Keep Isabelle's user files (settings, heaps) in visible folders under
      # USER_HOME, such as $USER_HOME/isabelle/Isabelle${version}.
      sed -i 's#\$USER_HOME/\.#$USER_HOME/#' etc/settings

      # One Java call runs while Isabelle reads its settings and ignores every
      # options variable; keep it from writing to the system temp directory.
      substituteInPlace lib/scripts/getsettings \
        --replace-fail 'isabelle_jdk java -classpath' 'isabelle_jdk java -XX:-UsePerfData -classpath'

      # Temporary files under $TMPDIR, also Java's, and no JVM registration
      # elsewhere. Isabelle keeps its user files under ISABELLE_HOME_USER; Java
      # would only cache fonts under its user.home, in a hidden folder, so it
      # gets an unwritable one.
      cat >> etc/settings <<'EOF'

      ISABELLE_TMP_PREFIX="''${TMPDIR:-/tmp}/isabelle"
      isabelle_nix_java_options="-Duser.home=/nonexistent -Djava.io.tmpdir=''${TMPDIR:-/tmp} -XX:-UsePerfData"
      ISABELLE_JAVA_SYSTEM_OPTIONS="$ISABELLE_JAVA_SYSTEM_OPTIONS $isabelle_nix_java_options"
      ISABELLE_TOOL_JAVA_OPTIONS="$ISABELLE_TOOL_JAVA_OPTIONS $isabelle_nix_java_options"
      EOF
    ''
    + lib.optionalString isLinux ''
      # The bundled heaps were saved by the unpatched Poly/ML; Isabelle builds
      # its own on first use.
      rm -r heaps

      # Java needs at least one font, also in batch mode. Point fontconfig at
      # Isabelle's own fonts, so that no system font configuration is needed,
      # and keep its cache with Isabelle's user files.
      fonts=$(basename contrib/isabelle_fonts-*)
      cat > etc/fonts.conf <<EOF
      <?xml version="1.0"?>
      <!DOCTYPE fontconfig SYSTEM "urn:fontconfig:fonts.dtd">
      <fontconfig>
        <dir prefix="relative">../contrib/$fonts</dir>
        <cachedir prefix="xdg">fontconfig</cachedir>
      </fontconfig>
      EOF
      cat >> etc/settings <<'EOF'
      FONTCONFIG_FILE="$ISABELLE_HOME/etc/fonts.conf"
      XDG_CACHE_HOME="$ISABELLE_HOME_USER/cache"
      EOF
    '';

    installPhase = ''
      runHook preInstall
      cd "$NIX_BUILD_TOP"
      mv "$sourceRoot" "$out"
      runHook postInstall
    '';

    meta = {
      description = "Isabelle${version} proof assistant, as released";
      homepage = "https://isabelle.in.tum.de/";
      license = lib.licenses.bsd3;
      platforms = [
        "aarch64-darwin"
        "x86_64-linux"
        "aarch64-linux"
      ];
      sourceProvenance = [ lib.sourceTypes.binaryNativeCode ];
    };
  }
  // lib.optionalAttrs isLinux {
    nativeBuildInputs = [ autoPatchelfHook ];
    buildInputs = [
      (lib.getLib stdenv.cc.cc)
      alsa-lib
      fontconfig
      freetype
      gmp
      libx11
      libxext
      libxi
      libxrender
      libxtst
      zlib
    ];
    # Optional GUI and prover libraries; a batch build does not load them.
    autoPatchelfIgnoreMissingDeps = [ "*" ];
    # Java loads fontconfig with dlopen, even in batch mode.
    appendRunpaths = [ "${lib.getLib fontconfig}/lib" ];

    # patchelf cannot rewrite every bundled binary (zipperposition on arm64);
    # patch each component on its own, so that one optional prover that stays
    # unpatched leaves the others usable.
    postInstall = ''
      for dir in "$out"/contrib/* "$out"/lib; do
        autoPatchelf -- "$dir" || echo "warning: not patched: $dir"
      done
    '';
  }
)
