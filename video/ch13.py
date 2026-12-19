"""Chapter 13: a batch of wide cuts, the peel inside the peel, the ruler, the path (Figs. 15, 21, 35)."""

from common import *  # noqa: F403

OUTER = interpolate_color(ManimColor(PEEL), ManimColor(INK), 0.45)  # the wide outer peel, light orange
INNER = interpolate_color(ManimColor(PEEL), ManimColor(BLACK), 0.12)  # the narrow inner peel, dark orange

# The set A in the order of the division: (start, end, kind, number of the fat leaf); mass 100.
ROW = [(0, 5, "s", 0), (5, 19, "F", 1), (19, 35, "F", 2), (35, 40, "s", 0), (40, 54, "F", 3), (54, 60, "s", 0), (60, 66, "s", 0),
       (66, 78, "F", 4), (78, 84, "s", 0), (84, 90, "s", 0), (90, 95, "s", 0), (95, 100, "s", 0)]
CORES = {1: (2, 25), 2: (25, 48), 4: (63, 81)}  # cores of the wide cuts, as stretches of the row
X0, UX, YROW = -6.0, 0.12, 2.15


def rx(t: float) -> float:
    return X0 + UX * t


def span(a: float, b: float, h: float = 0.6, y: float = YROW, **kw) -> Rectangle:
    r = Rectangle(width=UX * (b - a), height=h, **kw)
    return r.move_to([rx((a + b) / 2), y, 0])


class Ch13(NarratedScene):
    chapter = "13"

    def construct(self):
        self.batch()
        self.wide_merge()
        self.two_peels()
        self.ruler()
        self.path()
        self.finish()

    # -- a batch of wide cuts ----------------------------------------------------------------
    def batch(self):
        self.at("c13.batch")
        T = self.left("c13.batch")
        head = tex(r"a batch of wide cuts (\textbf{Carve})", 36).move_to([0, 3.3, 0])
        segs = VGroup()
        for a, b, k, _ in ROW:
            if k == "s":
                segs.add(span(a, b, stroke_color=CORE, stroke_width=1.5, fill_color=CORE_FILL, fill_opacity=1))
            else:
                segs.add(span(a, b, stroke_color=LEAF, stroke_width=2.5, fill_color=LEAF, fill_opacity=0.55))
        al = math("A", 36).next_to(segs, LEFT, buff=0.2)
        self.play(FadeIn(head), run_time=0.3 * T)
        self.play(LaggedStart(*[FadeIn(s_, shift=0.1 * DOWN) for s_ in segs], lag_ratio=0.05), FadeIn(al), run_time=0.5 * T)

        fat = {n: segs[i] for i, (_, _, k, n) in enumerate(ROW) if k == "F"}
        nums = VGroup(*[math(str(n), 30, INK).move_to(fat[n]) for n in (1, 2, 3, 4)])
        ptr = Triangle(color=HI, fill_color=HI, fill_opacity=1).scale(0.13).rotate(PI).next_to(fat[1], UP, buff=0.12)

        self.at("c13.loop")
        T = self.left("c13.loop")
        self.play(LaggedStart(*[FadeIn(n, scale=0.6) for n in nums], lag_ratio=0.25), *[Indicate(fat[n], color=LEAF, scale_factor=1.05) for n in fat], run_time=0.4 * T)
        self.play(FadeIn(ptr), run_time=0.1 * T)
        for n in (2, 3, 4):
            self.play(ptr.animate.next_to(fat[n], UP, buff=0.12), run_time=0.13 * T)

        # what earlier cuts have left; skip if at most half survives
        self.at("c13.survivor")
        T = self.left("c13.survivor")
        cores = {}

        def core(n):
            a, b = CORES[n]
            r = span(a, b, 0.78, stroke_color=INK, stroke_width=2, fill_color=BG, fill_opacity=0.82)
            lab = tex(f"core {n}", 26, CORE).next_to(r, DOWN, buff=0.12)
            cores[n] = VGroup(r, lab)
            return cores[n]

        def survivor(n, a, b):
            return span(a, b, 0.72, stroke_color=HI, stroke_width=4, fill_opacity=0)

        self.play(ptr.animate.next_to(fat[1], UP, buff=0.12), run_time=0.06 * T)
        s1 = survivor(1, 5, 19)
        self.play(Create(s1), run_time=0.07 * T)
        self.play(FadeIn(core(1)), FadeOut(s1), run_time=0.1 * T)
        self.play(ptr.animate.next_to(fat[2], UP, buff=0.12), run_time=0.06 * T)
        s2 = survivor(2, 25, 35)
        half2 = Line([rx(27), YROW - 0.42, 0], [rx(27), YROW + 0.42, 0], color=NEG, stroke_width=4)
        v2 = tex(r"leaf 2: more than half survives, so search", 30, LEAF).move_to([0, 0.75, 0])
        self.play(Create(s2), Create(half2), FadeIn(v2), run_time=0.14 * T)
        self.play(FadeIn(core(2)), FadeOut(s2), FadeOut(half2), run_time=0.1 * T)
        self.play(ptr.animate.next_to(fat[3], UP, buff=0.12), run_time=0.06 * T)
        s3 = survivor(3, 48, 54)
        half3 = Line([rx(47), YROW - 0.42, 0], [rx(47), YROW + 0.42, 0], color=NEG, stroke_width=4)
        v3 = tex(r"leaf 3: at most half survives, so skip it", 30, NEG).move_to([0, 0.75, 0])
        x3 = Cross(s3, stroke_color=NEG, stroke_width=4, scale_factor=0.8)
        self.play(Create(s3), Create(half3), ReplacementTransform(v2, v3), run_time=0.14 * T)
        self.play(Create(x3), run_time=0.08 * T)

        # search out of it and into it, from all its vertices
        self.at("c13.seeds")
        T = self.left("c13.seeds")
        self.play(FadeOut(VGroup(s3, half3, x3, v3)), ptr.animate.next_to(fat[4], UP, buff=0.12), run_time=0.07 * T)
        s4 = survivor(4, 66, 78)
        self.play(Create(s4), run_time=0.06 * T)
        c = np.array([-3.3, -1.45, 0])
        blob = Ellipse(width=2.4, height=1.1, stroke_color=LEAF, stroke_width=3, fill_color=LEAF, fill_opacity=0.4).move_to(c)
        tl = math("T", 34, INK).move_to(c + np.array([-0.8, 0, 0]))
        self.play(TransformFromCopy(fat[4], blob), FadeIn(tl), run_time=0.12 * T)
        seeds = VGroup(*[Dot(c + np.array([x, y, 0]), radius=0.07, color=HI) for x, y in [(-0.4, 0.22), (-0.3, -0.25), (-0.05, 0.05), (0.25, -0.2), (0.55, 0.2), (0.8, -0.1), (0.2, 0.3), (0.5, -0.3)]])
        l1 = tex(r"seeds: all of $T$", 30, HI).move_to([3.1, 0.0, 0])
        self.play(LaggedStart(*[FadeIn(d, scale=0.5) for d in seeds], lag_ratio=0.1), FadeIn(l1), run_time=0.13 * T)
        dirs = [np.array([np.cos(a), 0.62 * np.sin(a), 0]) for a in np.linspace(0, TAU, 8, endpoint=False)]
        outs = VGroup(*[Arrow(c + 1.35 * d, c + 2.05 * d, buff=0, color=PRICE, stroke_width=3, max_tip_length_to_length_ratio=0.35) for d in dirs[::2]])
        ins = VGroup(*[Arrow(c + 2.05 * d, c + 1.35 * d, buff=0, color=PEEL, stroke_width=3, max_tip_length_to_length_ratio=0.35) for d in dirs[1::2]])
        ring = Ellipse(width=2.4 + 1.5, height=1.1 + 1.0, color=CORE, stroke_width=2).move_to(c)
        lo = tex("out of $T$", 28, PRICE).move_to(c + np.array([2.75, 0.95, 0]))
        li = tex("into $T$", 28, PEEL).move_to(c + np.array([2.6, -1.0, 0]))
        self.play(Create(ring), LaggedStart(*[GrowArrow(a) for a in outs], lag_ratio=0.15), FadeIn(lo), run_time=0.15 * T)
        self.play(LaggedStart(*[GrowArrow(a) for a in ins], lag_ratio=0.15), FadeIn(li), run_time=0.15 * T)
        l2 = tex("on the wide grid", 30, OUTER).move_to([3.1, -0.8, 0])
        l3 = tex(r"deficits measured against $M$,\\ the mass of the whole call", 28, DIM).move_to([3.1, -1.85, 0])
        self.play(FadeIn(l2), run_time=0.08 * T)
        self.play(FadeIn(l3), run_time=0.1 * T)

        # the growth cap
        self.at("c13.cap")
        T = self.left("c13.cap")
        self.play(FadeOut(VGroup(blob, tl, seeds, l1, outs, ins, ring, lo, li, l2, l3)), FadeIn(core(4)), FadeOut(s4), run_time=0.1 * T)
        ox, oy = -6.3, -3.4
        axes = VGroup(Arrow([ox, oy, 0], [ox + 7.4, oy, 0], buff=0, color=INK, stroke_width=2, max_tip_length_to_length_ratio=0.03),
                      Arrow([ox, oy, 0], [ox, oy + 4.0, 0], buff=0, color=INK, stroke_width=2, max_tip_length_to_length_ratio=0.05))
        axl = VGroup(tex("radius", 26, DIM).next_to(axes[0].get_end(), DOWN, buff=0.12).shift(0.3 * LEFT), tex("mass of the ball", 26, DIM).next_to(axes[1].get_end(), RIGHT, buff=0.12))
        bx = [ox + 0.4, ox + 3.0, ox + 5.6]
        blocks = VGroup(*[DashedLine([x, oy, 0], [x, oy + 3.0, 0], color=FAINT, stroke_width=2) for x in bx])

        def ball(t):  # mass of the ball; across block one it more than doubles, across block two it does not
            if t <= 0.5:
                return 0.35 + 1.35 * (2 * t) ** 1.6
            return 1.7 + 0.6 * (1 - (2 - 2 * t) ** 2)

        curve = VMobject(color=MASS, stroke_width=5).set_points_smoothly([[bx[0] + 5.2 * t, oy + ball(t), 0] for t in np.linspace(0, 1, 23)])
        m0 = Dot([bx[0], oy + ball(0), 0], radius=0.06, color=MASS)
        self.play(Create(axes), FadeIn(axl), Create(blocks), run_time=0.15 * T)
        self.play(Create(curve), FadeIn(m0), run_time=0.2 * T)
        rej = tex(r"more than doubles:\\ rejected", 26, NEG).move_to([(bx[0] + bx[1]) / 2, oy + 2.75, 0])
        acc = tex(r"at most doubles:\\ accepted", 26, LEAF).move_to([(bx[1] + bx[2]) / 2, oy + 3.1, 0])
        self.play(FadeIn(rej), run_time=0.12 * T)
        self.play(FadeIn(acc), run_time=0.12 * T)
        cx = (bx[1] + bx[2]) / 2
        cutl = Line([cx, oy, 0], [cx, oy + 2.55, 0], color=INK, stroke_width=5)
        cap = tex(r"growth cap", 34, HI).move_to([4.4, -0.6, 0])
        pay = tex(r"a search costs about\\ the mass it cuts off", 30, COST).move_to([4.4, -1.9, 0])
        self.play(Create(cutl), FadeIn(cap), run_time=0.12 * T)
        self.play(FadeIn(pay), run_time=0.12 * T)

        # few blocks, because the ball starts large
        self.at("c13.few")
        T = self.left("c13.few")
        self.play(FadeOut(VGroup(axes, axl, blocks, curve, m0, rej, acc, cutl, cap, pay)), run_time=0.1 * T)
        bxx, y0, y1, ys = -5.3, -3.3, 0.5, -1.1
        bar = Line([bxx, y0, 0], [bxx, y1, 0], color=DIM, stroke_width=6)
        climb = Line([bxx, ys, 0], [bxx, y1, 0], color=LEAF, stroke_width=12)
        ticks = VGroup(*[Line([bxx - 0.12, y, 0], [bxx + 0.12, y, 0], color=INK, stroke_width=3) for y in (y0, ys, y1)])
        tM = math("M", 30).next_to(ticks[2], RIGHT, buff=0.15)
        tS = tex(r"the seeds $T$: more than $M/2^{2\tau}$", 28, LEAF).next_to(ticks[1], RIGHT, buff=0.15)
        t1 = tex(r"one vertex", 28, DIM).next_to(ticks[0], RIGHT, buff=0.15)
        bl = tex(r"$\log_2$ of the mass", 26, DIM).next_to(bar, UP, buff=0.4)
        self.play(Create(bar), Create(ticks), FadeIn(tM), FadeIn(t1), FadeIn(bl), run_time=0.15 * T)
        self.play(Create(climb), FadeIn(tS), run_time=0.15 * T)
        br = Brace(climb, LEFT, buff=0.12, color=LEAF)
        bt = math(r"2\tau", 30, LEAF).next_to(br, LEFT, buff=0.08)
        self.play(GrowFromCenter(br), FadeIn(bt), run_time=0.12 * T)
        nwide = math(r"N_{\text{wide}} \;=\; \underbrace{2\tau}_{\text{starts large}} \;+\; \underbrace{O(\tau)}_{\text{same order}} \;\le\; 97\sqrt{L}", 36).move_to([2.9, -2.0, 0])
        self.play(Write(nwide), run_time=0.4 * T)
        self.hold("c13.few")
        self.clear()

    # -- the merge of the wide cuts, and why the peels must be wide -----------------------------
    def wide_merge(self):
        self.at("c13.merge-need")
        T = self.left("c13.merge-need")
        region = RoundedRectangle(width=10.5, height=3.6, corner_radius=0.5, stroke_color=DIM, stroke_width=2).move_to([0, 0.95, 0])
        sl = math("S", 36).next_to(region, LEFT, buff=0.15).align_to(region, UP)
        cuts = VGroup()
        for p, sc in [((-3.4, 1.55), 0.8), ((0.4, 0.15), 0.7), ((3.5, 1.45), 0.75)]:
            o = np.array([*p, 0])
            pe = Ellipse(width=2 * 1.9 * sc, height=2 * 1.15 * sc, stroke_width=0, fill_color=OUTER, fill_opacity=0.85).move_to(o)
            co = Ellipse(width=2 * 1.15 * sc, height=2 * 0.62 * sc, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1).move_to(o)
            lf = Ellipse(width=2 * 0.85 * sc, height=2 * 0.38 * sc, stroke_color=LEAF, stroke_width=2, fill_color=LEAF, fill_opacity=0.5).move_to(o)
            ct = Ellipse(width=2 * 1.5 * sc, height=2 * 0.9 * sc, stroke_color=INK, stroke_width=3).move_to(o)
            cuts.add(VGroup(pe, co, lf, ct))
        head = tex(r"the wide cuts need their own merge, on all of $S$", 34).move_to([0, 3.3, 0])
        self.play(Create(region), FadeIn(sl), FadeIn(head), LaggedStart(*[FadeIn(c_) for c_ in cuts], lag_ratio=0.2), run_time=0.4 * T)
        sweep = Rectangle(width=10.5, height=3.6, stroke_width=0, fill_color=PRICE, fill_opacity=0.25).move_to(region)
        for _ in range(2):
            self.play(GrowFromEdge(sweep, LEFT), run_time=0.2 * T, rate_func=linear)
            self.remove(sweep)
            sweep = sweep.copy()

        self.at("c13.credit")
        T = self.left("c13.credit")
        y1, y2 = -1.75, -2.6
        b1 = Rectangle(width=4.0, height=0.42, stroke_width=0, fill_color=MASS, fill_opacity=0.9).move_to([-2.5 + 2.0, y1, 0])
        b2 = Rectangle(width=0.5, height=0.42, stroke_width=0, fill_color=MASS, fill_opacity=0.9).move_to([-2.5 + 0.25, y2, 0])
        b1.align_to([-2.5, 0, 0], LEFT)
        b2.align_to([-2.5, 0, 0], LEFT)
        t1 = tex(r"leaves of a division: $\tau$ per unit", 28, DIM).next_to(b1, LEFT, buff=0.25)
        t2 = tex(r"wide pads: about 1 per unit", 28, MASS).next_to(b2, LEFT, buff=0.25)
        t1.align_to(t2, RIGHT)
        cr = tex("credit", 28, MASS).next_to(b1, RIGHT, buff=0.25)
        self.play(GrowFromEdge(b1, LEFT), FadeIn(t1), FadeIn(cr), run_time=0.35 * T)
        self.play(GrowFromEdge(b2, LEFT), FadeIn(t2), run_time=0.35 * T)

        self.at("c13.rounds")
        T = self.left("c13.rounds")
        rounds = VGroup(*[Square(0.36, stroke_color=PRICE, stroke_width=2, fill_color=PRICE, fill_opacity=0.35) for _ in range(4)]).arrange(RIGHT, buff=0.12).move_to([4.5, y2, 0])
        rt = tex(r"about $\tau$ rounds, one per block", 28, PRICE).next_to(rounds, DOWN, buff=0.2)
        self.play(LaggedStart(*[FadeIn(r, scale=0.5) for r in rounds], lag_ratio=0.25), FadeIn(rt), run_time=0.6 * T)
        self.hold("c13.rounds")
        self.clear()

        # few blocks, so wide blocks, so wide peels
        self.at("c13.wide")
        T = self.left("c13.wide")
        yr = 1.7
        line = Line([-6, yr, 0], [6, yr, 0], color=INK, stroke_width=3)
        e0 = math("0", 30).next_to(line.get_start(), DOWN, buff=0.4)
        eD = math("D", 30).next_to(line.get_end(), DOWN, buff=0.4)
        rl = tex("radius", 28, DIM).next_to(line, UP, buff=0.5)
        narrow = VGroup(*[Line([x, yr - 0.15, 0], [x, yr + 0.15, 0], color=INK, stroke_width=2) for x in np.linspace(-6, 6, 25)])
        wide = VGroup(*[Line([x, yr - 0.25, 0], [x, yr + 0.25, 0], color=INK, stroke_width=3) for x in np.linspace(-6, 6, 5)])
        self.play(Create(line), FadeIn(e0), FadeIn(eD), FadeIn(rl), FadeIn(narrow), run_time=0.2 * T)
        self.play(ReplacementTransform(narrow, wide), run_time=0.25 * T)
        bl = tex("few blocks, so each block is wide", 30).move_to([0, 0.7, 0])
        self.play(FadeIn(bl), run_time=0.15 * T)
        cx = -1.5
        peel = Rectangle(width=1.6, height=0.4, stroke_color=PEEL, stroke_width=2, fill_color=OUTER, fill_opacity=0.85).move_to([cx, yr, 0])
        cutm = Line([cx, yr - 0.35, 0], [cx, yr + 0.35, 0], color=INK, stroke_width=5)
        self.play(GrowFromCenter(peel), Create(cutm), run_time=0.15 * T)
        pl = tex("and so is its peel", 30, OUTER).next_to(bl, DOWN, buff=0.2)
        self.play(FadeIn(pl), run_time=0.12 * T)

        self.at("c13.expensive")
        T = self.left("c13.expensive")
        big = Rectangle(width=8.0, height=1.2, stroke_color=PEEL, stroke_width=2, fill_color=OUTER, fill_opacity=0.85).move_to([0, -1.5, 0])
        guide = VGroup(DashedLine(peel.get_corner(DL), big.get_corner(UL), color=FAINT), DashedLine(peel.get_corner(DR), big.get_corner(UR), color=FAINT))
        self.play(FadeOut(VGroup(bl, pl)), TransformFromCopy(peel, big), Create(guide), run_time=0.2 * T)
        shells = VGroup(*[Line([x, -2.1, 0], [x, -0.9, 0], color=BG, stroke_width=1.5) for x in np.linspace(-4, 4, 33)[1:-1]])
        self.play(Create(shells), run_time=0.15 * T)
        rnd = tex("the merge: one round per shell", 30, PRICE).move_to([0, -2.75, 0])
        scan = Line([-4, -2.2, 0], [-4, -0.8, 0], color=PRICE, stroke_width=6)
        self.play(FadeIn(rnd), FadeIn(scan), run_time=0.1 * T)
        self.play(scan.animate.move_to([4, -1.5, 0]), run_time=0.25 * T, rate_func=linear)
        lot = tex("and each round scans a lot of mass", 30, COST).next_to(rnd, DOWN, buff=0.15)
        self.play(FadeOut(scan), big.animate.set_fill(COST, 0.6), FadeIn(lot), run_time=0.15 * T)
        self.hold("c13.expensive")
        self.clear()

    # -- Fig. 15 and Fig. 21: a narrow peel inside the wide one, three merges --------------------
    def two_peels(self):
        s = 1.2
        o = np.array([-3.5, 0.35, 0])
        E = lambda a, b: Ellipse(width=2 * a * s, height=2 * b * s).move_to(o)
        region = RoundedRectangle(width=5.2 * s, height=3.0 * s, corner_radius=0.35, stroke_color=DIM, stroke_width=2).move_to(o)
        outer = E(2.0, 1.32).set_stroke(width=0).set_fill(OUTER, 0.9)
        inner = Difference(E(1.76, 1.12), E(1.36, 0.82), stroke_width=0, fill_color=INNER, fill_opacity=1)
        core = E(1.14, 0.62).set_stroke(width=0).set_fill(CORE_FILL, 1)
        leaf = E(0.9, 0.4).set_stroke(LEAF, 3).set_fill(LEAF, 0.5)
        cut = E(1.55, 0.97).set_stroke(INK, 5).set_fill(opacity=0).set_z_index(3)
        head = tex("the peel idea, applied to itself", 36).move_to([0, 3.3, 0])

        self.at("c13.remedy")
        T = self.left("c13.remedy")
        self.play(FadeIn(head), Create(region), run_time=0.3 * T)
        self.play(FadeIn(outer), FadeIn(core), FadeIn(leaf), Create(cut), run_time=0.4 * T)
        lo = tex("wide outer peel", 28, OUTER).move_to([-5.0, -2.05, 0])
        ao = Arrow(lo.get_top(), o + np.array([-1.56, -1.05, 0]), buff=0.06, color=OUTER, stroke_width=3, max_tip_length_to_length_ratio=0.25)
        self.play(FadeIn(lo), GrowArrow(ao), run_time=0.2 * T)

        self.at("c13.inner")
        T = self.left("c13.inner")
        self.play(FadeIn(inner), run_time=0.45 * T)
        li = tex("narrow inner peel", 28, INNER).move_to([-2.0, -2.05, 0])
        ai = Arrow(li.get_top(), o + s * np.array([0.35, -0.98, 0]), buff=0.06, color=INNER, stroke_width=3, max_tip_length_to_length_ratio=0.25)
        self.play(FadeIn(li), GrowArrow(ai), run_time=0.35 * T)

        # three merges, rounds against mass
        ox, oy = 0.7, -2.95
        ax = VGroup(Arrow([ox, oy, 0], [ox, oy + 5.4, 0], buff=0, color=INK, stroke_width=2, max_tip_length_to_length_ratio=0.03),
                    Arrow([ox, oy, 0], [ox + 6.0, oy, 0], buff=0, color=INK, stroke_width=2, max_tip_length_to_length_ratio=0.03))
        axl = VGroup(tex("rounds", 26, DIM).next_to(ax[0].get_end(), RIGHT, buff=0.12), tex("mass scanned", 26, DIM).next_to(ax[1].get_end(), DOWN, buff=0.12).shift(0.6 * LEFT))
        r1 = Rectangle(width=0.55, height=4.6, stroke_color=INK, stroke_width=1.5, fill_color=INNER, fill_opacity=1).move_to([ox, oy, 0], aligned_edge=DL)
        r2 = Rectangle(width=1.6, height=1.2, stroke_color=INK, stroke_width=1.5, fill_color=OUTER, fill_opacity=1).move_to([ox, oy, 0], aligned_edge=DL)
        r3 = Rectangle(width=5.6, height=0.45, stroke_color=INK, stroke_width=1.5, fill_color=CORE_FILL, fill_opacity=1).move_to([ox, oy, 0], aligned_edge=DL)

        self.at("c13.three")
        T = self.left("c13.three")
        h2 = tex("three merges: fewer rounds, more mass", 36).move_to(head)
        self.play(Transform(head, h2), Create(ax), FadeIn(axl), run_time=0.45 * T)

        self.at("c13.m1")
        T = self.left("c13.m1")
        t1 = tex(r"inner peels:\\ a round per shell", 26, INNER).next_to(r1, RIGHT, buff=0.15).align_to(r1, UP)
        self.add(r1)
        self.remove(r1)
        self.play(GrowFromEdge(r1, DOWN), FadeIn(t1), Indicate(inner, color=HI, scale_factor=1.0), run_time=0.6 * T)

        self.at("c13.m2")
        T = self.left("c13.m2")
        t2 = tex(r"outer peels:\\ a round per inner peel", 26, OUTER).next_to(r2, RIGHT, buff=0.15).align_to(r2, UP)
        self.play(GrowFromEdge(r2, DOWN), FadeIn(t2), Indicate(outer, color=HI, scale_factor=1.0), run_time=0.6 * T)
        self.bring_to_front(r1)

        self.at("c13.m3")
        T = self.left("c13.m3")
        t3 = tex(r"everything: a round per block", 26, INK).move_to(r3).shift(0.75 * RIGHT)
        self.play(GrowFromEdge(r3, LEFT), Indicate(region, color=HI, scale_factor=1.0), run_time=0.45 * T)
        self.bring_to_front(r2, r1, t2, t1)
        self.play(FadeIn(t3), run_time=0.2 * T)

        # the costs per credit, and when none exceeds the number of blocks
        self.at("c13.balance")
        T = self.left("c13.balance")
        g, gi, N = r"\gamma_{\text{out}}", r"\gamma_{\text{in}}", r"N"
        c1 = math(rf"N \cdot \frac{{{g}\,{gi}}}{{L}}", 36, INNER).next_to(r1, RIGHT, buff=0.2).align_to(r1, UP)
        c2 = math(rf"N \cdot \frac{{{g}^2}}{{{gi}\, L}}", 36, OUTER).next_to(r2, RIGHT, buff=0.2).set_y(-1.85)
        c3 = math(N, 32, INK).move_to(t3)
        pc = tex(r"per credit, with $N$ blocks", 26, DIM).next_to(c1, DOWN, buff=0.2).align_to(c1, LEFT)
        self.play(ReplacementTransform(t1, c1), ReplacementTransform(t2, c2), ReplacementTransform(t3, c3), FadeIn(pc), run_time=0.3 * T)
        cond = math(rf"{g}\,{gi} \le L \qquad\text{{and}}\qquad {g}^2 \le {gi}\, L", 40, HI).move_to(head)
        self.play(ReplacementTransform(head, cond), run_time=0.35 * T)

        self.at("c13.choice")
        T = self.left("c13.choice")
        lo2 = math(r"\gamma_{\text{out}} = L^{5/8}", 32, OUTER).move_to(lo)
        li2 = math(r"\gamma_{\text{in}} = L^{3/8}", 32, INNER).move_to(li)
        self.play(ReplacementTransform(lo, lo2), run_time=0.35 * T)
        self.play(ReplacementTransform(li, li2), run_time=0.35 * T)

        # one search, light at three widths
        self.at("c13.test")
        T = self.left("c13.test")
        self.play(FadeOut(VGroup(ax, axl, r1, r2, r3, c1, c2, c3, pc)), run_time=0.1 * T)
        bt = tex(r"the block test: halve the allowance", 32).move_to([3.4, 1.6, 0])
        self.play(FadeIn(bt), run_time=0.15 * T)
        skin = Difference(E(1.62, 1.03), E(1.55, 0.97), stroke_width=0, fill_color=SKIN, fill_opacity=1).set_z_index(2)
        rows = VGroup()
        for name, col in [("the skin", SKIN), ("the inner peel", INNER), ("the outer peel", OUTER)]:
            ck = VMobject(color=LEAF, stroke_width=6).set_points_as_corners([LEFT * 0.18, DOWN * 0.16 + LEFT * 0.03, RIGHT * 0.25 + UP * 0.22])
            rows.add(VGroup(ck, tex(f"{name}: light", 30, col)).arrange(RIGHT, buff=0.25))
        rows.arrange(DOWN, buff=0.35, aligned_edge=LEFT).move_to([3.4, -0.4, 0])
        self.play(FadeIn(skin), Create(rows[0][0]), FadeIn(rows[0][1]), run_time=0.18 * T)
        self.play(Indicate(inner, color=HI, scale_factor=1.0), Create(rows[1][0]), FadeIn(rows[1][1]), run_time=0.18 * T)
        self.play(Indicate(outer, color=HI, scale_factor=1.0), Create(rows[2][0]), FadeIn(rows[2][1]), run_time=0.18 * T)
        one = tex("all three, by one search", 30, HI).next_to(rows, DOWN, buff=0.4)
        self.play(FadeIn(one), run_time=0.12 * T)

        self.at("c13.n")
        T = self.left("c13.n")
        self.play(FadeOut(VGroup(bt, rows, one)), run_time=0.15 * T)
        nw = math(r"N_{\text{wide}} = \Theta(\tau)", 46, HI).move_to([3.4, 0.6, 0])
        same = tex(r"the same order as the $2\tau$ blocks\\ that a search from a large set needs anyway", 28).next_to(nw, DOWN, buff=0.45)
        self.play(Write(nw), run_time=0.3 * T)
        self.play(FadeIn(same), run_time=0.25 * T)
        self.hold("c13.n")
        self.clear()

    # -- Fig. 35: the ruler of exponents ------------------------------------------------------
    def ruler(self):
        self.at("c13.ruler")
        T = self.left("c13.ruler")
        X = lambda e: -5.5 + 11 * e
        y = 1.0
        head = tex(r"the widths of a call, as exponents of $L$", 34).move_to([0, 3.3, 0])
        axis = Arrow([X(0) - 0.2, y, 0], [X(1) + 0.6, y, 0], buff=0, color=INK, stroke_width=3, max_tip_length_to_length_ratio=0.02)
        es = [(0, "0"), (1 / 8, r"\frac18"), (1 / 4, r"\frac14"), (3 / 8, r"\frac38"), (1 / 2, r"\frac12"), (5 / 8, r"\frac58"), (3 / 4, r"\frac34"), (1, "1")]
        ticks = VGroup(*[Line([X(e), y - 0.1, 0], [X(e), y + 0.1, 0], color=INK, stroke_width=3) for e, _ in es])
        tl = VGroup(*[math(t, 32, DIM).next_to([X(e), y - 0.12, 0], DOWN, buff=0.12) for e, t in es])
        params = {
            1 / 8: [r"2^b"], 1 / 4: [r"\gamma_{\text{div}}"], 3 / 8: [r"\gamma_{\text{in}}", r"H_{\text{end}}"], 1 / 2: [r"\tau", r"N_{\text{wide}}"],
            5 / 8: [r"\gamma_{\text{out}}", r"\gamma_{\text{end}}"], 3 / 4: [r"H_{\text{div}}"], 1: [r"L", r"N_{\text{div}}"],
        }
        pl = {}
        for e, names in params.items():
            g = VGroup(*[math(n, 30) for n in names]).arrange(UP, buff=0.12).next_to([X(e), y + 0.12, 0], UP, buff=0.15)
            pl[e] = g
        self.play(FadeIn(head), GrowArrow(axis), Create(ticks), FadeIn(tl), run_time=0.4 * T)
        self.play(LaggedStart(*[FadeIn(pl[e], shift=0.1 * DOWN) for e in sorted(pl)], lag_ratio=0.15), run_time=0.45 * T)

        self.at("c13.ruler2")
        T = self.left("c13.ruler2")
        self.play(pl[1 / 4].animate.set_color(PRICE), Indicate(pl[1 / 4], color=PRICE), run_time=0.1 * T)
        self.play(pl[3 / 4].animate.set_color(PRICE), Indicate(pl[3 / 4], color=PRICE), run_time=0.1 * T)
        self.play(pl[3 / 8][0].animate.set_color(PEEL), pl[5 / 8][0].animate.set_color(PEEL), run_time=0.12 * T)
        bars = [
            (3 / 8, 5 / 8, PEEL, r"$\gamma_{\text{in}}\gamma_{\text{out}} = L$: inner-peel merge"),
            (3 / 8, 5 / 8, PEEL, r"$\gamma_{\text{out}}^2 \le \gamma_{\text{in}} L$: outer-peel merge"),
            (1 / 4, 3 / 4, PRICE, r"$\gamma_{\text{div}} H_{\text{div}} = 384L$: thin cuts in a division"),
            (1 / 4, 1 / 2, PRICE, r"$\tau\gamma_{\text{div}}^2 \le L/4$: first merge of a division"),
            (1 / 2, 1, DIM, r"$b\tau^2 = \Theta(L)$: the searches against the merge on $A$"),
        ]
        each = 0.6 / len(bars)
        for k, (a, b, col, t) in enumerate(bars):
            yy = -0.75 - 0.7 * k
            ln = Line([X(a), yy, 0], [X(b), yy, 0], color=col, stroke_width=5)
            ends = VGroup(Dot([X(a), yy, 0], radius=0.07, color=col), Dot([X(b), yy, 0], radius=0.07, color=col))
            lab = tex(t, 28, col).next_to(ln, UP, buff=0.14)
            if lab.get_left()[0] < -6.7:
                lab.shift((-6.7 - lab.get_left()[0]) * RIGHT)
            self.play(Create(ln), FadeIn(ends), FadeIn(lab), run_time=each * T)
        self.hold("c13.ruler2")
        self.clear()

    # -- the wide cuts form a path ----------------------------------------------------------------
    def path(self):
        def node(label, w, fill, op, stroke=DIM):
            r = RoundedRectangle(width=w, height=0.5, corner_radius=0.08, stroke_color=stroke, stroke_width=2, fill_color=fill, fill_opacity=op)
            return VGroup(r, math(label, 28).move_to(r))

        S = node("S", 3.0, BG, 0).move_to([0, 2.85, 0])
        R1 = node("R_1", 2.5, BG, 0).move_to([0, 2.0, 0])
        R2 = node("R_2", 2.1, BG, 0).move_to([0, 1.15, 0])
        R3 = node("R_3", 1.7, BG, 0).move_to([0, 0.3, 0])
        A = node(r"\text{final remainder}", 2.8, FAINT, 1, INK).move_to([0, -0.55, 0])
        K = {1: node(r"K_1^\circ", 1.1, CORE_FILL, 1, CORE).move_to([-2.9, 2.0, 0]),
             2: node(r"K_2^\circ", 1.1, CORE_FILL, 1, CORE).move_to([2.9, 1.15, 0]),
             3: node(r"K_3^\circ", 1.1, CORE_FILL, 1, CORE).move_to([-2.9, 0.3, 0]),
             4: node(r"K_4^\circ", 1.1, CORE_FILL, 1, CORE).move_to([2.9, -0.55, 0])}
        spine = [S, R1, R2, R3, A]
        edges = VGroup()
        tags = VGroup()
        for i, (par, leaf, d) in enumerate([(S, K[1], "out"), (R1, K[2], "in"), (R2, K[3], "out"), (R3, K[4], "in")]):
            nxt = spine[i + 1]
            edges.add(Line(par.get_bottom(), nxt.get_top(), color=DIM, stroke_width=2))
            side = par.get_left() if d == "out" else par.get_right()
            e = Line(side, leaf.get_top() + 0.02 * UP, color=DIM, stroke_width=2)
            edges.add(e)
            tags.add(tex(f"{d}-cut", 26, PRICE if d == "out" else PEEL).next_to(leaf, LEFT if d == "out" else RIGHT, buff=0.2))

        self.at("c13.order")
        T = self.left("c13.order")
        self.play(FadeIn(S), run_time=0.12 * T)
        steps = [(R1, K[1]), (R2, K[2]), (R3, K[3]), (A, K[4])]
        for i, (nx, lf) in enumerate(steps):
            self.play(Create(edges[2 * i]), Create(edges[2 * i + 1]), FadeIn(nx), FadeIn(lf), FadeIn(tags[i]), run_time=0.16 * T)
        lab = tex("a cut tree in the shape of a path", 30, HI).move_to([0, -1.4, 0])
        self.play(FadeIn(lab), run_time=0.12 * T)

        self.at("c13.order2")
        T = self.left("c13.order2")
        y = -2.35
        ws = [1.1, 0.22, 1.1, 0.22, 2.8, 0.22, 1.1, 0.22, 1.1]
        xs = []
        x = -sum(ws) / 2 - 0.06 * (len(ws) - 1) / 2
        for w in ws:
            xs.append(x + w / 2)
            x += w + 0.06
        slot = {1: 0, 3: 2, "A": 4, 4: 6, 2: 8}
        peels = VGroup(*[Rectangle(width=0.22, height=0.5, stroke_color=PEEL, stroke_width=1.5, fill_color=OUTER, fill_opacity=0.9).move_to([xs[i], y, 0]) for i in (1, 3, 5, 7)])
        self.play(FadeOut(lab), run_time=0.06 * T)
        for k in (1, 2, 3, 4):
            self.play(TransformFromCopy(K[k], K[k].copy().move_to([xs[slot[k]], y, 0])), run_time=0.12 * T)
        self.play(TransformFromCopy(A, A.copy().move_to([xs[4], y, 0])), FadeIn(peels), run_time=0.12 * T)
        l1 = tex(r"out-cores, in order", 26, PRICE).move_to([(xs[0] + xs[2]) / 2, y - 0.62, 0])
        l2 = tex(r"in-cores, in reverse", 26, PEEL).move_to([(xs[6] + xs[8]) / 2, y - 0.62, 0])
        self.play(FadeIn(l1), FadeIn(l2), run_time=0.15 * T)
        self.hold("c13.order2")
        self.clear(0.6)
