# The tools for the explainer video in video/: Manim with the TeX and ffmpeg
# that nixpkgs bundles with it, soundfile for laying out the narration, and
# ffmpeg and mkvtoolnix to join the chapters into one file. The speech itself
# comes from a text-to-speech engine of your choice (video/engines/).
{
  buildEnv,
  python3,
  ffmpeg,
  mkvtoolnix-cli,
}:

buildEnv {
  name = "mikan-video";
  paths = [
    (python3.withPackages (ps: [
      ps.manim
      ps.soundfile
    ]))
    ffmpeg
    mkvtoolnix-cli
  ];
}
