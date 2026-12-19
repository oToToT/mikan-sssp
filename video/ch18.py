"""Chapter 18: coda. The idea in one picture (Figs. 1, 2, 13), the Isabelle proof (Sec. 1.2, 9), open problems (Sec. 12), credits."""

from common import *  # noqa: F403


def check_mark(size: float = 0.5, color=LEAF, width: float = 8) -> VMobject:
    m = VMobject(color=color, stroke_width=width).set_points_as_corners([LEFT * 0.7, LEFT * 0.15 + DOWN * 0.6, RIGHT * 0.9 + UP * 0.8])
    return m.scale(size / 1.6)


def cross_mark(size: float = 0.4, color=NEG, width: float = 8) -> VGroup:
    return VGroup(Line(UL, DR), Line(UR, DL)).set_stroke(color, width).scale(size / 2)


def box(lines: list, w: float, h: float, color=INK, size: float = 28, fill=None) -> VGroup:
    r = RoundedRectangle(width=w, height=h, corner_radius=0.14, color=color, stroke_width=3)
    if fill:
        r.set_fill(fill, opacity=0.15)
    t = VGroup(*[tex(s, size, c) for s, c in lines]).arrange(DOWN, buff=0.12).move_to(r)
    return VGroup(r, t)


BOUND = r"O\!\left(n + \frac{m\,\log^{3/2} n\,\log(nW)}{\sqrt{\log\log n}}\right)"


class Ch18(NarratedScene):
    chapter = "18"

    def construct(self):
        self.recap()
        self.scales()
        self.proof()
        self.open_problems()
        self.credits()
        self.finish(3.0)

    # -- Fig. 1 again, and the idea of Fig. 2 -------------------------------------------
    def race(self) -> tuple:
        sx = lambda e: -3.6 + 2.4 * (e - 1) if e <= 3 else 5.4  # log^8 sits after a break
        axis = VGroup(Line([-4.4, -2.0, 0], [2.2, -2.0, 0], color=INK), Line([2.8, -2.0, 0], [6.4, -2.0, 0], color=INK))
        brk = VGroup(*[Line([x - 0.08, -2.15, 0], [x + 0.08, -1.85, 0], color=INK) for x in (2.2, 2.8)])
        ticks = VGroup()
        for e, s in [(1, r"\log n"), (1.5, r"\log^{3/2} n"), (2, r"\log^2 n"), (3, r"\log^3 n"), (8, r"\log^8 n")]:
            x = sx(e)
            ticks.add(VGroup(Line([x, -1.92, 0], [x, -2.08, 0], color=INK), math(s, 30).move_to([x, -2.45, 0])))
        yr, yd = 1.6, -0.3
        r_lab = tex("randomized", 30, DIM).move_to([-6.7, yr, 0], aligned_edge=LEFT)
        d_lab = tex("deterministic", 30, DIM).move_to([-6.7, yd, 0], aligned_edge=LEFT)
        lanes = VGroup(DashedLine([-4.4, yr, 0], [6.4, yr, 0], color=FAINT), DashedLine([-4.4, yd, 0], [6.4, yd, 0], color=FAINT))

        def bound(e, y, who, color=CORE, r=0.13, nudge=0.0):
            d = Dot([sx(e), y, 0], radius=r, color=color)
            t = tex(who, 22, DIM).next_to(d, UP, buff=0.12).shift(nudge * RIGHT)
            return VGroup(d, t)

        rand = [bound(8, yr, r"Bernstein, Nanongkai,\\Wulff-Nilsen 2022"), bound(2, yr, r"Bringmann, Cassis,\\Fischer 2023"), bound(1, yr, r"Li, Mowry, Rao 2026")]
        lmr = math(r"\times \log\log n", 24, DIM).next_to(rand[2][0], DOWN + RIGHT, buff=0.08)
        det = [bound(8, yd, r"Haeupler, Jiang,\\Saranurak 2026", PRICE), bound(3, yd, "Li 2026", PRICE), bound(2, yd, "Duong 2026", PRICE, nudge=0.3)]
        m = Dot([sx(1.5), yd, 0], radius=0.17, color=PEEL)
        ml = tex(r"\textbf{Mikan}", 26, PEEL).next_to(m, UP, buff=0.12).shift(0.25 * LEFT)
        md = math(r"\div \sqrt{\log\log n}", 24, PEEL).next_to(m, DOWN, buff=0.12)
        rest = VGroup(axis, brk, ticks, r_lab, d_lab, lanes, *rand, lmr, *det, ml, md)
        return rest, m

    def recap(self):
        self.at("c18.recap")
        T = self.left("c18.recap")
        rest, dot = self.race()
        self.play(FadeIn(rest), FadeIn(dot, scale=0.5), run_time=min(0.8, 0.8 * T))

        self.at("c18.idea")
        T = self.left("c18.idea")
        self.play(Indicate(dot, color=HI, scale_factor=1.6), run_time=min(0.9, 0.12 * T))
        c = np.array([-3.6, -0.3, 0])
        k = 1.1
        core = Circle(radius=1.7 * k, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1).move_to(c)
        peel = Annulus(inner_radius=1.1 * k, outer_radius=2.3 * k, stroke_width=0, fill_color=PEEL, fill_opacity=0.55).move_to(c)
        cut = Circle(radius=1.7 * k, color=INK, stroke_width=5).move_to(c)
        skin = DashedVMobject(Circle(radius=1.84 * k, color=SKIN, stroke_width=3).move_to(c), num_dashes=60)
        ctr = Dot(c, radius=0.06, color=INK)
        fruit = VGroup(core, peel, cut, skin, ctr)
        self.play(FadeOut(rest), ReplacementTransform(dot, VGroup(core, peel)), run_time=min(1.2, 0.15 * T))
        self.play(Create(cut), Create(skin), FadeIn(ctr), run_time=min(0.8, 0.1 * T))
        head = tex("the recursion and the merge want different things from a cut", 32).to_edge(UP, buff=0.4)
        self.play(FadeIn(head), run_time=min(0.7, 0.1 * T))
        rec = tex("the recursion", 32).move_to([2.6, 1.4, 0])
        mer = tex("the merge", 32).move_to([2.6, -0.9, 0])
        self.wait(0.1 * T)
        self.play(FadeIn(rec, shift=0.1 * LEFT), FadeIn(mer, shift=0.1 * LEFT), run_time=min(0.8, 0.1 * T))
        sk_l = tex("a thin skin", 34, SKIN).move_to(rec)
        pl_l = tex("a thick peel", 34, PEEL).move_to(mer)
        self.play(ReplacementTransform(rec, sk_l), ReplacementTransform(mer, pl_l), run_time=min(0.9, 0.12 * T))

        self.at("c18.skin")
        T = self.left("c18.skin")
        tip = c + 1.84 * k * np.array([np.cos(0.5), np.sin(0.5), 0])
        a1 = Arrow(sk_l.get_left() + 0.1 * LEFT, tip, buff=0.08, color=SKIN, stroke_width=3)
        twice = tex("solved twice by the recursion", 28, DIM).next_to(sk_l, DOWN, buff=0.2)
        self.play(GrowArrow(a1), skin.animate.set_stroke(width=6), run_time=min(0.7, 0.2 * T))
        self.play(FadeIn(twice), Indicate(skin, color=WHITE, scale_factor=1.03), run_time=min(1.2, 0.35 * T))

        self.at("c18.peel")
        T = self.left("c18.peel")
        tip2 = c + 2.05 * k * np.array([np.cos(-0.35), np.sin(-0.35), 0])
        a2 = Arrow(pl_l.get_left() + 0.1 * LEFT, tip2, buff=0.08, color=PEEL, stroke_width=3)
        scan = tex("only scanned by the merge", 28, DIM).next_to(pl_l, DOWN, buff=0.2)
        self.play(GrowArrow(a2), skin.animate.set_stroke(width=3), run_time=min(0.6, 0.2 * T))
        self.play(FadeIn(scan), Indicate(peel, color=HI, scale_factor=1.03), run_time=min(1.2, 0.4 * T))
        self.hold("c18.peel")
        self.clear()

    # -- the same idea at three scales, and the coarse clock ----------------------------------
    def scales(self):
        self.at("c18.scales")
        T = self.left("c18.scales")
        head = tex("the same idea at three scales", 36).to_edge(UP, buff=0.4)
        self.play(FadeIn(head), run_time=min(0.6, 0.04 * T))
        xs = [-4.45, 0.0, 4.45]
        frames = VGroup(*[RoundedRectangle(width=4.2, height=5.0, corner_radius=0.18, color=DIM, stroke_width=2).move_to([x, -0.45, 0]) for x in xs])
        titles = VGroup(*[tex(s, 34).move_to([x, 1.65, 0]) for s, x in zip(["One cut", "One division", "One call"], xs)])
        # one cut: light at every width -- a ball with peels of two widths
        c1 = np.array([xs[0], -0.25, 0])
        cut_icon = VGroup(
            Annulus(inner_radius=0.5, outer_radius=1.3, stroke_width=0, fill_color=PEEL, fill_opacity=0.35).move_to(c1),
            Annulus(inner_radius=0.72, outer_radius=1.08, stroke_width=0, fill_color=PEEL, fill_opacity=0.6).move_to(c1),
            Circle(radius=0.9, stroke_width=0, fill_color=CORE_FILL, fill_opacity=0.7).move_to(c1),
            Circle(radius=0.9, color=INK, stroke_width=4).move_to(c1),
        )
        cap1 = VGroup(tex("light at", 26, DIM), tex("every width", 26, DIM)).arrange(DOWN, buff=0.1).move_to([xs[0], -2.2, 0])
        # one division: a tree of cuts, one chain of merges
        c2 = np.array([xs[1], 0.1, 0])
        pts = [c2 + np.array([0, 0.75, 0])] + [c2 + np.array([dx, 0.0, 0]) for dx in (-0.9, 0.9)] + [c2 + np.array([dx, -0.75, 0]) for dx in (-1.35, -0.45, 0.45, 1.35)]
        tree = VGroup(*[Line(pts[p], pts[q], color=FAINT, stroke_width=2) for p, q in ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6))], *[Dot(p, radius=0.09, color=CORE) for p in pts])
        chain = VGroup(*[RoundedRectangle(width=0.7, height=0.36, corner_radius=0.06, color=PEEL, stroke_width=2, fill_color=PEEL, fill_opacity=0.3) for _ in range(3)]).arrange(RIGHT, buff=0.3).move_to(c2 + np.array([0, -1.45, 0]))
        links = VGroup(*[Arrow(chain[i].get_right(), chain[i + 1].get_left(), buff=0.03, color=PEEL, stroke_width=2, max_tip_length_to_length_ratio=0.4) for i in range(2)])
        div_icon = VGroup(tree, chain, links)
        cap2 = VGroup(tex("one chain of merges", 26, DIM), tex("for all its levels", 26, DIM)).arrange(DOWN, buff=0.1).move_to([xs[1], -2.2, 0])
        # one call: a compact leaf, a wide cut, a peel inside a peel
        c3 = np.array([xs[2], -0.25, 0])
        call_icon = VGroup(
            Ellipse(width=3.2, height=2.3, stroke_width=0, fill_color=PEEL, fill_opacity=0.35).move_to(c3),
            Ellipse(width=2.4, height=1.7, stroke_width=0, fill_color=PEEL_SOFT, fill_opacity=0.9).move_to(c3),
            Ellipse(width=1.3, height=0.75, stroke_width=2, color=LEAF, fill_color=LEAF, fill_opacity=0.35).move_to(c3),
            Ellipse(width=1.95, height=1.3, color=INK, stroke_width=4).move_to(c3),
        )
        cap3 = VGroup(tex("wide cuts carve out", 26, DIM), tex("compact leaves;", 26, LEAF), tex("a peel inside a peel", 26, DIM)).arrange(DOWN, buff=0.08).move_to([xs[2], -2.3, 0])
        cols = [(frames[0], titles[0], cut_icon, cap1), (frames[1], titles[1], div_icon, cap2), (frames[2], titles[2], call_icon, cap3)]
        share = [0.27, 0.27, 0.32]
        for (fr, ti, ic, ca), w in zip(cols, share):
            t0 = w * T
            self.play(Create(fr), FadeIn(ti), FadeIn(ic, scale=0.9), run_time=min(1.2, 0.45 * t0))
            self.play(FadeIn(ca, shift=0.1 * UP), run_time=min(0.7, 0.25 * t0))
            self.wait(max(t0 - min(1.2, 0.45 * t0) - min(0.7, 0.25 * t0), 0.05))
        self.hold("c18.scales")
        self.clear()

        # Fig. 13: a coarse clock
        self.at("c18.clock")
        T = self.left("c18.clock")
        u = 0.46
        x0 = -5.5
        X = lambda t: np.array([x0 + u * t, 0.3, 0])
        axis = Arrow(X(-0.6), X(25.2), buff=0, color=DIM, stroke_width=3, tip_length=0.18)
        tk = VGroup(*[Line(X(i) + 0.07 * DOWN, X(i) + 0.07 * UP, color=DIM, stroke_width=2) for i in range(25)])
        nums = VGroup(*[math(str(i), 26, DIM).next_to(X(i), DOWN, buff=0.15) for i in range(0, 25, 4)])
        start = Dot(X(7), radius=0.1, color=INK)
        self.play(Create(axis), FadeIn(tk), FadeIn(nums), FadeIn(start), run_time=min(0.8, 0.15 * T))
        exact = DashedVMobject(ArcBetweenPoints(X(7), X(18), angle=-2.2, color=DIM, stroke_width=3), num_dashes=28)
        el = math(r"7 + 11 = 18", 28, DIM).move_to(X(12.5) + 1.95 * UP)
        arr = ArcBetweenPoints(X(7), X(16), angle=-1.6, color=PEEL, stroke_width=5)
        al = tex("arrives at 16", 26, PEEL).move_to(X(11.5) + 0.46 * UP)
        self.play(Create(exact), FadeIn(el), run_time=min(0.7, 0.14 * T))
        self.play(Create(arr), FadeIn(al), run_time=min(0.7, 0.14 * T))
        waits = VGroup(*[Square(0.3, color=PEEL, fill_color=PEEL, fill_opacity=0.35, stroke_width=2).move_to(X(k) + 0.85 * DOWN) for k in (12, 16, 20, 24)])
        hops = VGroup(*[ArcBetweenPoints(X(a) + 1.35 * DOWN, X(b) + 1.35 * DOWN, angle=0.9, color=NEG, stroke_width=4) for a, b in ((7, 12), (12, 16), (16, 20), (20, 24))])
        self.play(FadeIn(waits), LaggedStart(*[Create(h) for h in hops], lag_ratio=0.25), run_time=min(1.2, 0.24 * T))
        cap = tex("the clock hops from arrival to arrival: constant time per queue step", 30, INK).move_to([0, -2.85, 0])
        self.play(FadeIn(cap), run_time=min(0.6, 0.12 * T))
        self.hold("c18.clock")
        self.clear()

    # -- the proof in Isabelle --------------------------------------------------------
    def proof(self):
        self.at("c18.proof")
        T = self.left("c18.proof")
        head = tex("Checked in Isabelle/HOL", 40).to_edge(UP, buff=0.35)
        self.play(Write(head), run_time=min(0.9, 0.1 * T))
        kc = np.array([2.2, -0.4, 0])
        kern = VGroup(Circle(radius=1.0, color=LEAF, stroke_width=4, fill_color=FAINT, fill_opacity=0.6).move_to(kc), tex("kernel", 32).move_to(kc))
        steps = VGroup(*[RoundedRectangle(width=3.2, height=0.42, corner_radius=0.08, color=DIM, stroke_width=2) for _ in range(5)]).arrange(DOWN, buff=0.18).move_to([-3.6, -0.4, 0])
        sl = tex("the steps of a proof", 28, DIM).next_to(steps, UP, buff=0.25)
        self.play(FadeIn(steps, lag_ratio=0.15), FadeIn(sl), run_time=min(1.0, 0.12 * T))
        self.play(GrowFromCenter(kern), run_time=min(0.7, 0.08 * T))
        kl = tex("small, trusted", 28, LEAF).next_to(kern, DOWN, buff=0.25)
        self.play(FadeIn(kl), run_time=min(0.5, 0.06 * T))
        each = 0.5 * T / len(steps)
        for s in steps:
            probe = s.copy().set_color(HI)
            ck = check_mark(0.34).next_to(s, RIGHT, buff=0.15)
            self.play(probe.animate.scale(0.3).move_to(kc), run_time=max(0.6 * each, 0.2))
            self.play(FadeOut(probe), Create(ck), s.animate.set_color(LEAF), run_time=max(0.35 * each, 0.15))
            s.add(ck)
        self.hold("c18.proof")

        # the pipeline: specification, LLVM program, RAM program
        self.at("c18.spec")
        T = self.left("c18.spec")
        small = VGroup(Circle(radius=0.32, color=LEAF, stroke_width=3, fill_color=FAINT, fill_opacity=0.6), tex("kernel", 22, LEAF)).arrange(DOWN, buff=0.08).move_to([-6.1, 3.05, 0])
        self.play(FadeOut(VGroup(steps, sl, kl)), ReplacementTransform(kern, small), run_time=min(0.6, 0.15 * T))
        y = 1.45
        spec = box([("specification", INK), ("67 lines", PRICE)], 3.7, 1.35).move_to([-4.5, y, 0])
        spn = tex(r"\texttt{SSSP\_Spec}", 24, DIM).next_to(spec, DOWN, buff=0.15)
        self.play(FadeIn(spec, shift=0.15 * UP), FadeIn(spn), run_time=min(0.9, 0.3 * T))

        self.at("c18.program")
        T = self.left("c18.program")
        llvm = box([("LLVM program", INK), ("instructions counted", COST)], 3.7, 1.35).move_to([0, y, 0])
        ram = box([("RAM program", INK), ("one array of words", COST)], 3.7, 1.35).move_to([4.5, y, 0])
        a1 = Arrow(spec.get_right(), llvm.get_left(), buff=0.08, color=DIM, stroke_width=3)
        a2 = Arrow(llvm.get_right(), ram.get_left(), buff=0.08, color=DIM, stroke_width=3)
        ln = tex(r"\texttt{mikan\_llvm}", 24, DIM).next_to(llvm, DOWN, buff=0.15)
        rn = tex(r"\texttt{mikan\_word\_ram}", 24, DIM).next_to(ram, DOWN, buff=0.15)
        self.play(GrowArrow(a1), FadeIn(llvm, shift=0.15 * LEFT), run_time=min(1.0, 0.12 * T))
        self.play(FadeIn(ln), run_time=min(0.5, 0.06 * T))
        self.wait(0.25 * T)
        self.play(GrowArrow(a2), FadeIn(ram, shift=0.15 * LEFT), run_time=min(1.0, 0.12 * T))
        self.play(FadeIn(rn), run_time=min(0.5, 0.06 * T))

        # the final theorem
        self.at("c18.theorem")
        T = self.left("c18.theorem")
        frame = RoundedRectangle(width=12.8, height=2.05, corner_radius=0.16, color=PEEL, stroke_width=3).move_to([0, -1.25, 0])
        ft = tex("the final theorem", 26, PEEL).next_to(frame, UP, buff=0.08).align_to(frame, LEFT).shift(0.25 * RIGHT)
        lines = VGroup(
            tex("rejects exactly the malformed inputs", 30),
            tex("returns the distances, or a negative cycle of minimum mean", 30),
            tex(r"time $\le$ a fixed constant $\times$ the growth rate of the bound", 30),
        ).arrange(DOWN, buff=0.22, aligned_edge=LEFT).move_to(frame).align_to(frame, LEFT).shift(0.45 * RIGHT)
        self.play(Create(frame), FadeIn(ft), run_time=min(0.8, 0.07 * T))
        shares = [0.22, 0.3, 0.3]
        for ln_, w in zip(lines, shares):
            self.play(FadeIn(ln_, shift=0.1 * RIGHT), run_time=min(0.8, 0.3 * w * T))
            self.wait(max(w * T - min(0.8, 0.3 * w * T), 0.05))

        # the constants are enormous
        self.at("c18.constants")
        T = self.left("c18.constants")
        self.play(lines[2].animate.set_color(HI), run_time=min(0.5, 0.06 * T))
        const = math(r"\text{charges} \;\le\; 2^{95} \cdot 823\,294 \cdot \Gamma(n, m, W)", 34, COST).move_to([-0.9, -3.1, 0])
        self.play(Write(const), run_time=min(1.4, 0.15 * T))
        sw = self.stopwatch().scale(0.75).move_to([5.4, -3.12, 0])
        self.wait(0.2 * T)
        self.play(FadeIn(sw), run_time=min(0.6, 0.07 * T))
        no = cross_mark(0.55).move_to(sw)
        self.play(Create(no), run_time=min(0.6, 0.07 * T))
        self.hold("c18.constants")

        # what must be trusted
        self.at("c18.trust")
        T = self.left("c18.trust")
        self.play(FadeOut(VGroup(frame, ft, lines, const, sw, no)), run_time=min(0.5, 0.05 * T))
        hk = SurroundingRectangle(small, color=HI, buff=0.1, corner_radius=0.08)
        hs = SurroundingRectangle(spec, color=HI, buff=0.1, corner_radius=0.12)
        cm1 = tex("cost model", 26, HI).next_to(llvm, UP, buff=0.18)
        cm2 = tex("cost model", 26, HI).next_to(ram, UP, buff=0.18)
        trust = tex("you trust: the kernel, the short specification, the two cost models", 30, HI).move_to([0, -1.1, 0])
        self.play(FadeIn(trust), run_time=min(0.7, 0.07 * T))
        self.play(Create(hk), run_time=min(0.6, 0.07 * T))
        self.play(Create(hs), run_time=min(0.6, 0.08 * T))
        self.play(FadeIn(cm1), FadeIn(cm2), Indicate(llvm[0], color=HI, scale_factor=1.03), Indicate(ram[0], color=HI, scale_factor=1.03), run_time=min(1.0, 0.12 * T))
        self.wait(0.12 * T)
        lib = VGroup(tex("the compiled library also relies on", 28, DIM), tex("the export and compiler steps that the paper lists", 28, DIM)).arrange(DOWN, buff=0.12).move_to([0, -2.6, 0])
        self.play(FadeIn(lib, shift=0.1 * UP), run_time=min(0.8, 0.1 * T))
        self.hold("c18.trust")
        self.clear()

    def stopwatch(self) -> VGroup:
        face = Circle(radius=0.45, color=INK, stroke_width=3)
        knob = Rectangle(width=0.16, height=0.14, color=INK, stroke_width=3).next_to(face, UP, buff=0.0)
        hand = Line(face.get_center(), face.get_center() + 0.3 * np.array([0.5, 0.85, 0]), color=INK, stroke_width=3)
        return VGroup(face, knob, hand)

    # -- open problems ------------------------------------------------------------
    def open_problems(self):
        self.at("c18.open")
        T = self.left("c18.open")
        head = tex("Open problems", 44).to_edge(UP, buff=0.35)
        self.play(Write(head), run_time=min(0.8, 0.7 * T))

        # the gap to Li, Mowry and Rao
        self.at("c18.gap")
        T = self.left("c18.gap")
        sx = lambda e: -5.0 + 3.6 * (e - 1)
        ya, yr, yd = -2.0, 1.2, -0.6
        axis = Line([-6.4, ya, 0], [-0.4, ya, 0], color=INK)
        ticks = VGroup()
        for e, s in [(1, r"\log n"), (1.5, r"\log^{3/2} n"), (2, r"\log^2 n")]:
            ticks.add(VGroup(Line([sx(e), ya + 0.08, 0], [sx(e), ya - 0.08, 0], color=INK), math(s, 28).move_to([sx(e), ya - 0.4, 0])))
        lanes = VGroup(DashedLine([-6.4, yr, 0], [-0.4, yr, 0], color=FAINT), DashedLine([-6.4, yd, 0], [-0.4, yd, 0], color=FAINT))
        lr = tex("randomized", 24, DIM).move_to([-1.1, yr + 0.3, 0])
        ld = tex("deterministic", 24, DIM).move_to([-1.1, yd + 0.3, 0])
        lmr = Dot([sx(1), yr, 0], radius=0.14, color=CORE)
        lmrl = tex("Li, Mowry, Rao", 24, DIM).next_to(lmr, UP, buff=0.12)
        lmrt = math(r"\times \log\log n", 24, DIM).move_to(lmr.get_center() + np.array([-0.55, -0.4, 0]))
        mk = Dot([sx(1.5), yd, 0], radius=0.17, color=PEEL)
        mkl = tex(r"\textbf{Mikan}", 24, PEEL).move_to(mk.get_center() + np.array([0.7, 0.32, 0]))
        mkt = math(r"\div \sqrt{\log\log n}", 24, PEEL).next_to(mk, DOWN, buff=0.12)
        cond = math(r"m \ge n \log\log n", 28, DIM).move_to([-3.4, 2.4, 0])
        self.play(FadeIn(cond), Create(axis), FadeIn(ticks), Create(lanes), FadeIn(lr), FadeIn(ld), run_time=min(1.0, 0.07 * T))
        self.play(FadeIn(VGroup(lmr, lmrl, lmrt)), FadeIn(VGroup(mk, mkl, mkt)), run_time=min(0.9, 0.07 * T))
        gap = Arrow(mk.get_center(), lmr.get_center(), buff=0.22, color=HI, stroke_width=4, max_tip_length_to_length_ratio=0.15)
        gl = math(r"\frac{\sqrt{\log n}}{(\log\log n)^{3/2}}", 32, HI).move_to([-2.5, 0.5, 0])
        self.wait(0.06 * T)
        self.play(GrowArrow(gap), run_time=min(0.7, 0.05 * T))
        self.play(Write(gl), run_time=min(1.0, 0.08 * T))
        # a random radius needs no light layer
        rc = np.array([3.9, 0.1, 0])
        ball = Circle(radius=1.75, stroke_width=0, fill_color=CORE_FILL, fill_opacity=0.5).move_to(rc)
        rad = ValueTracker(1.2)
        ring = always_redraw(lambda: DashedVMobject(Circle(radius=rad.get_value(), color=HI, stroke_width=3).move_to(rc), num_dashes=40))
        ctr = Dot(rc, radius=0.07, color=INK)
        pts = [rc + np.array(p) for p in ([-1.5, -0.9, 0], [-0.6, -0.2, 0], [0.4, -0.7, 0], [1.1, 0.3, 0], [0.3, 1.0, 0], [1.5, 1.1, 0])]
        walk = VGroup(*[Line(pts[i], pts[i + 1], color=PRICE, stroke_width=3) for i in range(len(pts) - 1)])
        rl = VGroup(tex("a random radius", 28, HI), tex("needs no light layer", 28, INK)).arrange(DOWN, buff=0.1).move_to([3.9, -2.4, 0])
        self.wait(0.1 * T)
        self.play(FadeIn(ball), FadeIn(ctr), Create(walk), run_time=min(1.0, 0.07 * T))
        self.add(ring)
        self.play(FadeIn(rl), rad.animate.set_value(0.7), run_time=min(1.2, 0.09 * T))
        for v in (1.45, 0.95):
            self.play(rad.animate.set_value(v), run_time=min(1.0, 0.07 * T))
        self.hold("c18.gap")

        self.at("c18.det")
        T = self.left("c18.det")
        q = tex("a deterministic substitute, or a reason why there is none?", 32, HI).move_to([0, -3.05, 0])
        self.play(FadeIn(q, shift=0.1 * UP), run_time=min(0.8, 0.3 * T))
        self.hold("c18.det")
        ring.clear_updaters()

        # one card each
        self.at("c18.exact")
        T = self.left("c18.exact")
        ys = [1.75, 0.0, -1.75]

        def qcard(y, lines_, icon):
            r = RoundedRectangle(width=13.0, height=1.45, corner_radius=0.16, color=DIM, stroke_width=2).move_to([0, y, 0])
            t = VGroup(*[tex(s, 30, c) for s, c in lines_]).arrange(DOWN, buff=0.1, aligned_edge=LEFT)
            t.move_to([0, y, 0]).align_to([-4.4, 0, 0], LEFT)
            icon.move_to([-5.45, y, 0])
            return VGroup(r, icon, t)

        die = VGroup(RoundedRectangle(width=0.8, height=0.8, corner_radius=0.12, color=INK, stroke_width=3), *[Dot(np.array([dx, dy, 0]), radius=0.07, color=INK) for dx, dy in ((-0.2, 0.2), (0, 0), (0.2, -0.2))])
        card1 = qcard(ys[0], [("a deterministic substitute for a random radius,", INK), ("or a reason why there is none?", HI)], die)
        kl = Line(LEFT * 0.75, RIGHT * 0.75, color=DIM, stroke_width=3)
        keys = VGroup(kl, *[Line(UP * 0.13, DOWN * 0.13, color=PRICE, stroke_width=3).move_to(kl.point_from_proportion(p)) for p in (0.1, 0.27, 0.36, 0.71, 0.93)])
        card2 = qcard(ys[1], [("exact radii at the same bound,", INK), ("with a constant-time queue for exact keys?", HI)], keys)
        sc = VGroup(*[Square(0.32, color=INK, stroke_width=2) for _ in range(4)]).arrange(RIGHT, buff=0.06)
        card3 = qcard(ys[2], [(r"every bound since 2023 pays $\log(nW)$ for scaling:", INK), ("can the scales share their work?", HI)], sc)
        sc.shift(0.22 * UP)
        gap_pic = VGroup(cond, axis, ticks, lanes, lr, ld, lmr, lmrl, lmrt, mk, mkl, mkt, gap, gl, ball, ring, ctr, walk, rl)
        self.play(FadeOut(gap_pic), ReplacementTransform(q, card1), run_time=min(0.9, 0.18 * T))
        self.play(FadeIn(card2, shift=0.15 * UP), run_time=min(0.8, 0.16 * T))
        self.play(Indicate(card2[0], color=HI, scale_factor=1.01), run_time=min(1.0, 0.2 * T))

        self.at("c18.scaling")
        T = self.left("c18.scaling")
        self.play(FadeIn(card3, shift=0.15 * UP), run_time=min(0.8, 0.1 * T))
        br = Brace(sc, DOWN, buff=0.08, color=DIM)
        bl = math(r"\log(nW)", 22, DIM).next_to(br, DOWN, buff=0.04)
        self.play(GrowFromCenter(br), FadeIn(bl), run_time=min(0.6, 0.08 * T))
        self.wait(0.25 * T)
        share = VGroup(*[ArcBetweenPoints(sc[i].get_top(), sc[i + 1].get_top(), angle=-1.6, color=HI, stroke_width=3) for i in range(3)])
        self.play(Create(share), Indicate(card3[0], color=HI, scale_factor=1.01), run_time=min(1.2, 0.15 * T))
        self.hold("c18.scaling")
        self.clear()

    # -- credits and the closing frame ------------------------------------------------------
    def credits(self):
        self.at("c18.credits")
        T = self.left("c18.credits")
        m = mikan(0.55).move_to([-2.0, 2.75, 0])
        name = tex("Mikan", 60).next_to(m, RIGHT, buff=0.35)
        self.play(FadeIn(m, scale=0.6), Write(name), run_time=min(1.0, 0.1 * T))
        bt = tex("builds on", 28, DIM).move_to([0, 1.55, 0])
        prior = VGroup(
            tex("Duong 2026", 32, PRICE),
            tex(r"Li 2026 \quad Haeupler, Jiang, Saranurak 2026", 28),
            tex(r"Bringmann, Cassis, Fischer 2023 \quad Bernstein, Nanongkai, Wulff-Nilsen 2022", 28),
            tex("and the work before them", 26, DIM),
        ).arrange(DOWN, buff=0.18).next_to(bt, DOWN, buff=0.22)
        self.play(FadeIn(bt), FadeIn(prior[0], shift=0.1 * UP), run_time=min(0.8, 0.1 * T))
        self.play(LaggedStart(*[FadeIn(p, shift=0.1 * UP) for p in prior[1:]], lag_ratio=0.3), run_time=min(1.2, 0.14 * T))
        self.wait(0.1 * T)
        byline = VGroup(tex("GPT-6.2 Astra, Gemini 4 Neon, Claude Opus 5.5,", 28), tex("Claude Fable 5.2, Yu-Hsun Chiang", 28)).arrange(DOWN, buff=0.12).move_to([0, -1.95, 0])
        how = tex("people and AI systems working together; the paper tells who did what", 26, DIM).next_to(byline, DOWN, buff=0.25)
        self.play(FadeIn(byline, shift=0.1 * UP), run_time=min(0.9, 0.12 * T))
        self.play(FadeIn(how), run_time=min(0.7, 0.1 * T))
        self.hold("c18.credits")
        self.play(FadeOut(VGroup(name, bt, prior, byline, how)), run_time=0.4)

        # the closing frame: the mascot and the bound
        self.at("c18.end")
        T = self.left("c18.end")
        m2 = mikan(0.8).move_to([0, 1.9, 0])
        bound = math(BOUND, 46, PEEL).move_to([0, -0.35, 0])
        thanks = tex("Thanks for watching", 34, DIM).move_to([0, -2.35, 0])
        self.play(ReplacementTransform(m, m2), FadeIn(bound, shift=0.15 * UP), FadeIn(thanks), run_time=min(0.8, max(0.7 * T, 0.4)))
