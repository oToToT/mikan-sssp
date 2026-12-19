"""The shared look and the narration timing of the chapter scenes video/chNN.py.

Each chapter is a NarratedScene. It reads the timing of its lines from the
voice in $MIKAN_VOICE (narration.py), and `self.at(cue)` waits until that line
starts to be spoken, so the pictures follow the narration whatever voice speaks it.

Colors carry meaning, as in the paper: cores gray, skins pale, peels orange,
compact leaves green, negative weights and wrong-way steps red, prices and
distances blue, the thing being looked at yellow.
"""

import sys

from manim import *  # noqa: F403

from narration import ROOT, TOOLS, chapter_name, estimate, lead_of, timing, voice_name

# ---- palette ---------------------------------------------------------------
BG = "#0e0f12"
INK = "#ece6da"  # text and plain strokes
DIM = "#80868f"  # secondary text, inactive things
FAINT = "#3a3f47"  # grid lines, ghosts
CORE = "#8a8f96"  # cores (paper: black!30)
CORE_FILL = "#4a4e55"
SKIN = "#d9d3c4"  # skins (paper: black!12), thin and pale
PEEL = "#f58c14"  # peels and the mikan (paper: Mikan)
PEEL_SOFT = "#a8662a"
LEAF = "#6dbb5a"  # compact leaves, settled / correct (paper: Leaf)
NEG = "#ff6161"  # negative weights, wrong-way steps, errors
PRICE = "#58c4dd"  # prices, potentials, distances
HI = "#ffd166"  # the current focus
MASS = "#c39bff"  # mass, credit, money
COST = "#f0a6ca"  # costs of operations, the bill

config.background_color = BG
# Cached animations advance the scene clock by their exact run time but the video
# by whole frames, so a partly cached render drifts from its narration.
config.disable_caching = True

TEX = TexTemplate()
TEX.add_to_preamble(r"\usepackage{amsmath,amssymb}")


def tex(s: str, size: float = 36, color=INK, **kw) -> Tex:
    """Text in the paper's typeface (Computer Modern), through LaTeX."""
    return Tex(s, font_size=size, color=color, tex_template=TEX, **kw)


def math(s: str, size: float = 40, color=INK, **kw) -> MathTex:
    return MathTex(s, font_size=size, color=color, tex_template=TEX, **kw)


def title_card(number: int, name: str) -> VGroup:
    n = tex(f"Chapter {number}", 30, DIM)
    t = tex(name, 60)
    return VGroup(n, t).arrange(DOWN, buff=0.3)


def caption(s: str, size: float = 30, color=DIM) -> Tex:
    """A small label at the bottom edge, for a figure's name or a source."""
    return tex(s, size, color).to_edge(DOWN, buff=0.35)


# ---- the mascot ------------------------------------------------------------
def mikan(radius: float = 0.5, face: bool = True) -> VGroup:
    """A small mandarin orange: a slightly flattened orange disk, a stalk and a leaf."""
    body = Ellipse(width=2.1 * radius, height=1.85 * radius, fill_color=PEEL, fill_opacity=1, stroke_width=0)
    shine = Ellipse(width=0.45 * radius, height=0.28 * radius, fill_color=WHITE, fill_opacity=0.25, stroke_width=0)
    shine.rotate(0.5).move_to(body.get_center() + radius * np.array([-0.55, 0.45, 0]))
    top = body.get_top() + 0.04 * radius * DOWN
    stalk = Line(top, top + 0.22 * radius * UP, color="#5b3a1a", stroke_width=4 * radius / 0.5)
    leaf = Ellipse(width=0.8 * radius, height=0.32 * radius, fill_color=LEAF, fill_opacity=1, stroke_width=0)
    leaf.rotate(0.45).move_to(stalk.get_end() + radius * np.array([0.36, 0.1, 0]))
    g = VGroup(body, shine, stalk, leaf)
    if face:
        eyes = VGroup(*[Dot(radius=0.07 * radius, color="#2b1a0a").move_to(body.get_center() + radius * np.array([x, 0.12, 0])) for x in (-0.28, 0.28)])
        smile = Arc(radius=0.22 * radius, start_angle=PI + 0.5, angle=PI - 1.0, color="#2b1a0a", stroke_width=2.5 * radius / 0.5)
        smile.move_to(body.get_center() + radius * np.array([0, -0.15, 0]))
        g.add(eyes, smile)
    return g


# ---- weighted digraphs -----------------------------------------------------
class WGraph(VGroup):
    """A directed graph with integer weights on its edges.

    WGraph({"s": [-4, 0], "v1": [0, 1]}, [("s", "v1", 2)]) draws dots with names
    and arrows with weights; negative weights are red. g.v["s"], g.e["s", "v1"]
    and g.w["s", "v1"] are the dot, the arrow and the weight label.
    """

    def __init__(self, pos: dict, edges: list, labels: bool = True, radius: float = 0.12, size: float = 30, bend: dict | None = None, label_dir: dict | None = None):
        super().__init__()
        self.v, self.e, self.w, self.name = {}, {}, {}, {}
        bend = bend or {}
        label_dir = label_dir or {}
        for k, p in pos.items():
            d = Dot(np.array([*p, 0]) if len(p) == 2 else np.array(p), radius=radius, color=INK)
            self.v[k] = d
            if labels:
                t = math(self._tex(k), size, INK)
                t.next_to(d, label_dir.get(k, UP), buff=0.12)
                self.name[k] = t
        for u, v, wt in edges:
            a, b = self.v[u].get_center(), self.v[v].get_center()
            ang = bend.get((u, v), 0)
            arrow = CurvedArrow(a, b, angle=ang, color=self.color_of(wt), stroke_width=3, tip_length=0.18) if ang else Arrow(a, b, buff=radius + 0.04, color=self.color_of(wt), stroke_width=3, max_tip_length_to_length_ratio=0.12, tip_length=0.18)
            if ang:
                arrow.scale(1 - 2 * (radius + 0.05) / max(np.linalg.norm(b - a), 1e-6), about_point=(a + b) / 2)
            self.e[u, v] = arrow
            if wt is not None:
                lab = math(str(wt), size * 0.9, self.color_of(wt))
                mid = arrow.point_from_proportion(0.5)
                normal = rotate_vector(normalize(b - a), PI / 2)
                lab.move_to(mid + 0.28 * normal)
                self.w[u, v] = lab
        self.add(*self.e.values(), *self.w.values(), *self.v.values(), *self.name.values())

    @staticmethod
    def color_of(wt) -> str:
        return NEG if isinstance(wt, (int, float)) and wt < 0 else INK

    @staticmethod
    def _tex(k: str) -> str:
        if len(k) > 1 and k[0].isalpha() and k[1:].isdigit():
            return f"{k[0]}_{{{k[1:]}}}"
        return k

    def relabel(self, u, v, wt, color=None) -> Animation:
        old = self.w[u, v]
        new = math(str(wt), old.font_size, color or self.color_of(wt)).move_to(old)
        self.w[u, v] = new
        self.remove(old)
        self.add(new)
        return ReplacementTransform(old, new)


def tag(text: str, at: Mobject, direction=DOWN, color=PRICE, size: float = 30, buff: float = 0.15) -> MathTex:
    """A small value next to a vertex, such as a distance or a price."""
    return math(text, size, color).next_to(at, direction, buff=buff)



# ---- narration timing ------------------------------------------------------
class NarratedScene(Scene):
    """A chapter whose animations wait for its narration.

    self.at("c01.roads")        wait until that line starts
    self.at("c01.roads", 1.5)   ... and 1.5 s into it
    self.left("c01.roads")      seconds from now until that line ends
    self.until("c01.toy")       seconds from now until that line starts
    self.hold("c01.roads")      wait until that line ends (then clear, in the pause)
    self.finish()               hold the last frame until the narration ends

    Chapters after the first open with a silent title card (lead_of); the first
    at() plays it, and every cue time already includes that lead-in.

    The cue times come from narrate.py join. Without them (no voice yet) they are
    estimated from the words, so a chapter can be drafted before it is spoken.
    """

    chapter = "00"

    def setup(self):
        # LaTeX files per chapter: renders running side by side clobber a shared folder.
        config.tex_dir = str(TOOLS / "tex" / f"ch{self.chapter}")
        cues = timing(self.chapter, voice_name())
        if cues is None:
            print(f"note: voice {voice_name()} has not spoken chapter {self.chapter}: timing estimated from the script", file=sys.stderr)
            cues = estimate(self.chapter)
        self.lead = lead_of(self.chapter)
        for c in cues:
            c["start"] += self.lead
        self.cues = {c["cue"]: c for c in cues}
        self.end = cues[-1]["start"] + cues[-1]["secs"]
        self.drift = []
        self.carded = self.lead == 0

    def card(self) -> None:
        """The chapter's title card, during the silent lead-in. The first at() plays it."""
        self.carded = True
        c = title_card(int(self.chapter), chapter_name(self.chapter))
        self.play(FadeIn(c, shift=0.2 * UP), run_time=0.7)
        self.wait(self.lead - 1.3)
        self.play(FadeOut(c), run_time=0.6)

    def at(self, cue: str, offset: float = 0.0) -> None:
        if not self.carded:
            self.card()
        t = self.cues[cue]["start"] + offset
        dt = t - self.time
        if dt > 1e-3:
            self.wait(dt)
        elif dt < -0.1:
            self.drift.append((cue, round(-dt, 2)))
            print(f"drift: {cue} starts {-dt:.2f}s before the animation reaches it", file=sys.stderr)

    def left(self, cue: str) -> float:
        c = self.cues[cue]
        return max(c["start"] + c["secs"] - self.time, 0.3)

    def hold(self, cue: str) -> None:
        """Wait until that line has been spoken to the end."""
        c = self.cues[cue]
        dt = c["start"] + c["secs"] - self.time
        if dt > 1e-3:
            self.wait(dt)

    def until(self, cue: str) -> float:
        return max(self.cues[cue]["start"] - self.time, 0.3)

    def finish(self, tail: float = 1.5) -> None:
        dt = self.end + tail - self.time
        if dt > 0:
            self.wait(dt)
        if self.drift:
            print(f"drift total: {len(self.drift)} cues late, worst {max(d for _, d in self.drift):.2f}s", file=sys.stderr)

    def clear(self, run_time: float = 0.4) -> None:
        """Fade out everything on screen."""
        shown = [m for m in self.mobjects if not isinstance(m, ValueTracker)]
        if shown:
            self.play(FadeOut(Group(*shown)), run_time=run_time)
        self.remove(*self.mobjects)
