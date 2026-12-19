"""Fish S2 Pro (MLX, Apple Silicon) through a voice_tts checkout: run narrate.py
on that checkout's Python, which brings mlx-speech and the model. Its memory
footprint peaks near 12 GB, so on a 16 GB Mac run nothing else heavy beside it.

Options:
  ref       a reference id of the checkout (default: its own voice)
  ref_wav   or any clip, with ref_text, its exact transcript: a voice of your own
  bits      8 (default: the weights as shipped), 6 or 4 (requantized while loading; faster speech)
  batch     lines decoded together (default 4)
"""

from pathlib import Path


class Engine:
    def __init__(self, opts: dict):
        from voice_tts import tts

        self.tts = tts
        self.batch = int(opts.get("batch", 4))
        if "ref_wav" in opts:
            ref = {"wav": str(Path(opts["ref_wav"]).resolve()), "ref_text": opts["ref_text"]}
        else:
            ref = tts.reference(opts.get("ref"))
        self.model = tts.load_model(int(opts.get("bits", 8)))
        self.voice = tts.prepare(self.model, ref)
        tts.drop_encoder(self.model)  # only needed to encode the reference

    def speak(self, texts: list[str], wavs: list[Path]) -> None:
        for wav, x in zip(wavs, self.tts.synth(self.model, self.voice, texts, self.batch)):
            self.tts.write(wav, x)
