"""Chapter 17: returning a negative cycle, by reading the failed call or as a cycle of minimum mean (Sec. 8.3, Thm. 8.8)."""

from common import *  # noqa: F403


def check_mark(size: float = 0.5, color=LEAF, width: float = 8) -> VMobject:
    m = VMobject(color=color, stroke_width=width).set_points_as_corners([LEFT * 0.7, LEFT * 0.15 + DOWN * 0.6, RIGHT * 0.9 + UP * 0.8])
    return m.scale(size / 1.6)


def cross_mark(size: float = 0.4, color=NEG, width: float = 8) -> VGroup:
    return VGroup(Line(UL, DR), Line(UR, DL)).set_stroke(color, width).scale(size / 2)


def card(text: str, w: float, h: float = 0.85, color=DIM, size: float = 32) -> VGroup:
    r = RoundedRectangle(width=w, height=h, corner_radius=0.14, color=color, stroke_width=3)
    return VGroup(r, tex(text, size).move_to(r))


def mtex(*parts, size: float = 40, color=INK) -> MathTex:
    return MathTex(*parts, font_size=size, color=color, tex_template=TEX)


class Ch17(NarratedScene):
    chapter = "17"

    def construct(self):
        self.ask()
        self.read_failed()
        self.mean()
        self.threshold()
        self.probes()
        self.last_bit()
        self.window()
        self.finish()

    # -- a report is not enough -----------------------------------------------------
    def ask(self):
        self.at("c17.q")
        T = self.left("c17.q")
        pos = {"s": [-5.4, -1.0], "a": [-2.6, 1.0], "b": [0.6, 1.0], "c": [-1.0, -1.6], "d": [3.4, -0.6]}
        ed = [("s", "a", 3), ("a", "b", 2), ("b", "c", -4), ("c", "a", 1), ("b", "d", 2), ("c", "d", 5)]
        g = WGraph(pos, ed, label_dir={"s": LEFT, "c": DOWN, "d": RIGHT}, size=32)
        g.shift(0.3 * DOWN)
        self.play(Create(g), run_time=min(1.4, 0.2 * T))
        self.play(g.v["s"].animate.set_color(HI), g.name["s"].animate.set_color(HI), run_time=min(0.4, 0.06 * T))
        rep = tex("``negative cycle''", 38, NEG).move_to([4.2, 2.6, 0])
        self.play(FadeIn(rep, scale=0.8), run_time=min(0.6, 0.1 * T))
        which = tex("but which one?", 32, DIM).next_to(rep, DOWN, buff=0.25)
        self.wait(0.12 * T)
        self.play(FadeIn(which), run_time=min(0.6, 0.1 * T))
        self.wait(0.1 * T)
        ring = VGroup(*[g.e[k].copy().set_stroke(NEG, width=8) for k in [("a", "b"), ("b", "c"), ("c", "a")]])
        tot = math(r"2 + (-4) + 1 = -1", 36, NEG).move_to([3.6, -2.6, 0])
        self.play(Create(ring), run_time=min(1.0, 0.15 * T))
        self.play(Write(tot), run_time=min(0.8, 0.12 * T))
        self.hold("c17.q")
        self.clear()

        self.at("c17.two")
        T = self.left("c17.two")
        c1 = card("1. read the failed call", 5.6, 0.95, DIM, 32).move_to([-3.3, 0.5, 0])
        c2 = card("2. a cycle of minimum mean", 5.6, 0.95, DIM, 32).move_to([3.3, 0.5, 0])
        self.play(FadeIn(c1, shift=0.2 * UP), run_time=min(0.6, 0.4 * T))
        self.play(FadeIn(c2, shift=0.2 * UP), run_time=min(0.6, 0.4 * T))
        self.cards = (c1, c2)

    # -- way 1: trace tight edges backward ----------------------------------------------
    def read_failed(self):
        self.at("c17.read")
        T = self.left("c17.read")
        c1, c2 = self.cards
        head = card("1. read the failed call", 5.6, 0.85, HI, 32).to_edge(UP, buff=0.3)
        self.play(ReplacementTransform(c1, head), FadeOut(c2), run_time=min(0.7, 0.06 * T))
        pos = {"s": [-5.6, -1.4], "a": [-3.0, 0.9], "b": [0.0, 0.9], "c": [-1.5, -1.6], "v0": [3.4, -0.9]}
        ed = [("s", "a", 2), ("a", "b", 1), ("b", "c", -2), ("c", "a", -1), ("c", "v0", -5), ("b", "v0", 3)]
        g = WGraph(pos, ed, label_dir={"s": LEFT, "c": DOWN, "v0": RIGHT}, size=32)
        lab = {"s": "0", "a": "-3", "b": "-2", "c": "-4", "v0": "-9"}
        where = {"s": DOWN, "a": LEFT, "b": RIGHT, "c": LEFT, "v0": DOWN}
        tags = {k: tag(lab[k], g.v[k], where[k], PRICE, 32, buff=0.2) for k in pos}
        tags["b"].shift(0.25 * UP)
        self.play(Create(g), run_time=min(1.3, 0.11 * T))
        self.play(FadeIn(VGroup(*tags.values())), run_time=min(0.6, 0.05 * T))
        lname = tex("labels", 26, PRICE).next_to(tags["s"], DOWN, buff=0.15)
        fell = tex("fell too far", 28, NEG).next_to(tags["v0"], DOWN, buff=0.15)
        self.play(g.v["v0"].animate.set_color(NEG), tags["v0"].animate.set_color(NEG), FadeIn(fell), FadeIn(lname), run_time=min(0.6, 0.06 * T))
        rule = math(r"\text{tight edge } (u,v):\quad \ell(u) + c(u,v) \le \ell(v)", 32, HI).move_to([0, -3.15, 0])
        self.play(FadeIn(rule), run_time=min(0.6, 0.05 * T))
        # the trace: v0 <- c <- b <- a <- c, a repeat
        trace = [("c", "v0"), ("b", "c"), ("a", "b"), ("c", "a")]
        each = 0.38 * T / len(trace)
        token = Dot(g.v["v0"].get_center(), radius=0.15, color=HI)
        self.add(token)
        for u, v in trace:
            self.play(g.e[u, v].animate.set_color(HI).set_stroke(width=6), token.animate.move_to(g.v[u]), run_time=max(each, 0.3))
        ring = VGroup(*[g.e[k].copy().set_stroke(NEG, width=8) for k in [("a", "b"), ("b", "c"), ("c", "a")]])
        cost = math(r"1 + (-2) + (-1) = -2", 34, NEG).move_to([3.8, 1.9, 0])
        self.play(FadeOut(token), Create(ring), run_time=min(0.7, 0.07 * T))
        self.play(Write(cost), run_time=min(0.8, 0.07 * T))
        alt = tex("or: a negative path, closed into a cycle by a short walk back", 28, DIM).move_to([0, -3.15, 0])
        self.play(FadeOut(rule, shift=0.1 * DOWN), FadeIn(alt, shift=0.1 * DOWN), run_time=min(0.7, 0.07 * T))
        self.hold("c17.read")
        self.play(FadeOut(VGroup(g, *tags.values(), lname, fell, ring, cost, alt)), run_time=0.4)
        self.head = head

    # -- way 2: the cycle of minimum mean --------------------------------------------------
    def two_cycles(self, y: float):
        tri = WGraph({"a": [-3.2, y + 0.85], "b": [-2.2, y - 0.85], "c": [-4.2, y - 0.85]}, [("a", "b", -3), ("b", "c", 1), ("c", "a", -1)], labels=False, size=34)
        duo = WGraph({"u": [1.8, y], "v": [3.8, y]}, [("u", "v", 2), ("v", "u", -3)], labels=False, size=34, bend={("u", "v"): -PI / 2.2, ("v", "u"): -PI / 2.2})
        return tri, duo

    def mean(self):
        self.at("c17.mean")
        T = self.left("c17.mean")
        head2 = card("2. a cycle of minimum mean", 5.6, 0.85, HI, 32).to_edge(UP, buff=0.3)
        self.play(ReplacementTransform(self.head, head2), run_time=min(0.7, 0.08 * T))
        ver = VGroup(check_mark(0.4), tex("what the verified program returns", 28, LEAF)).arrange(RIGHT, buff=0.2).next_to(head2, DOWN, buff=0.25)
        self.play(FadeIn(ver), run_time=min(0.6, 0.07 * T))
        tri, duo = self.two_cycles(0.6)
        self.play(Create(tri), Create(duo), run_time=min(1.4, 0.17 * T))
        avg = tex("the most negative average weight per edge", 32, HI).move_to([0, -2.4, 0])
        self.wait(0.12 * T)
        self.play(Write(avg), run_time=min(1.2, 0.15 * T))
        self.hold("c17.mean")

        self.at("c17.meandef")
        T = self.left("c17.meandef")
        fdef = math(r"\text{mean}(C) = \frac{\text{weight of } C}{\text{number of edges of } C}", 36).move_to([0, -2.75, 0])
        self.play(FadeOut(avg), FadeOut(ver), FadeIn(fdef), run_time=min(0.7, 0.15 * T))
        m1 = math(r"\frac{-3}{3} = -1", 38, HI).move_to([-3.2, -1.4, 0])
        m2 = math(r"\frac{-1}{2} = -\tfrac12", 38, INK).move_to([2.8, -1.4, 0])
        self.play(Write(m1), run_time=min(0.9, 0.2 * T))
        self.play(Write(m2), run_time=min(0.9, 0.2 * T))
        mn = tex("minimum", 28, HI).next_to(m1, RIGHT, buff=0.35)
        self.play(FadeIn(mn), Indicate(m1, color=HI), run_time=min(0.8, 0.2 * T))

        # how much to add to every edge
        self.at("c17.key")
        T = self.left("c17.key")
        x = ValueTracker(0.0)
        q = tex(r"add $x$ to every edge: when is no cycle negative?", 32).next_to(head2, DOWN, buff=0.3)
        self.play(FadeOut(VGroup(fdef, m1, m2, mn)), FadeIn(q), run_time=min(0.7, 0.1 * T))
        anims = []
        for gph in (tri, duo):
            for k, wl in list(gph.w.items()):
                w0 = int(wl.get_tex_string())
                new = math(rf"{w0}+x", 32, NEG if w0 < 0 else INK).move_to(wl)
                if gph is tri:
                    new.shift(0.25 * normalize(wl.get_center() - tri.get_center()))
                anims.append(ReplacementTransform(wl, new))
                gph.w[k] = new
        self.play(*anims, run_time=min(0.9, 0.13 * T))

        def total(base: int, k: int, at) -> VGroup:
            def draw():
                v = round(base + k * x.get_value(), 2) + 0.0
                col = NEG if v < -1e-6 else LEAF
                t = math(rf"\text{{total}} = {base} + {k}x = {v:.1f}", 32, col)
                return t.move_to(at)
            return always_redraw(draw)

        t1 = total(-3, 3, [-3.2, -1.4, 0])
        t2 = total(-1, 2, [2.8, -1.4, 0])
        nl = NumberLine(x_range=[0, 1.5, 0.5], length=6.0, color=DIM, include_numbers=False, stroke_width=3).move_to([0, -2.55, 0])
        nums = VGroup(*[math(s, 28, DIM).next_to(nl.n2p(v), DOWN, buff=0.15) for s, v in (("0", 0), (r"\tfrac12", 0.5), ("1", 1), (r"\tfrac32", 1.5))])
        xl = math("x", 32).next_to(nl, LEFT, buff=0.3)
        knob = always_redraw(lambda: Triangle(color=HI, fill_color=HI, fill_opacity=1).scale(0.12).rotate(PI).next_to(nl.n2p(x.get_value()), UP, buff=0.02))
        self.play(FadeIn(t1), FadeIn(t2), Create(nl), FadeIn(nums), FadeIn(xl), FadeIn(knob), run_time=min(0.8, 0.12 * T))
        self.play(x.animate.set_value(0.5), run_time=min(1.4, 0.22 * T), rate_func=linear)
        self.play(x.animate.set_value(1.0), run_time=min(1.4, 0.22 * T), rate_func=linear)

        self.at("c17.key2")
        T = self.left("c17.key2")
        star = math(r"x = 1 = -(\text{minimum mean})", 32, HI).next_to(nl.n2p(1.0), UP, buff=0.35)
        star.shift(1.5 * RIGHT)
        self.play(Indicate(t1, color=HI), FadeIn(star), run_time=min(1.0, 0.7 * T))

        self.at("c17.answer")
        T = self.left("c17.answer")
        bad = Line(nl.n2p(0), nl.n2p(1.0), color=NEG, stroke_width=10)
        good = Line(nl.n2p(1.0), nl.n2p(1.5), color=LEAF, stroke_width=10)
        bl = tex("a negative cycle", 26, NEG).next_to(nl.n2p(0.25), DOWN, buff=0.55)
        gl = tex("feasible prices", 26, LEAF).next_to(nl.n2p(1.5), RIGHT, buff=0.35)
        self.play(FadeOut(star), Create(bad), FadeIn(bl), run_time=min(0.9, 0.2 * T))
        self.play(Create(good), FadeIn(gl), run_time=min(0.9, 0.2 * T))
        iff = math(r"\text{feasible prices exist} \iff x \ge -(\text{minimum mean})", 32, HI).next_to(head2, DOWN, buff=0.3)
        self.play(ReplacementTransform(q, iff), run_time=min(0.9, 0.25 * T))
        self.hold("c17.answer")
        t1.clear_updaters()
        t2.clear_updaters()
        knob.clear_updaters()
        self.play(FadeOut(VGroup(tri, duo, t1, t2, nl, nums, xl, knob, bad, good, bl, gl, iff)), run_time=0.4)
        self.head = head2

    # -- one bit at a time ----------------------------------------------------------
    def threshold(self):
        self.at("c17.bits")
        T = self.left("c17.bits")
        nl = NumberLine(x_range=[0, 8, 1], length=10.4, color=DIM, include_numbers=False, stroke_width=3).move_to([0, -0.2, 0])
        thr = 5.3
        t = VGroup(Line(nl.n2p(thr) + 0.35 * DOWN, nl.n2p(thr) + 0.35 * UP, color=HI, stroke_width=5), math("?", 34, HI).next_to(nl.n2p(thr), DOWN, buff=0.45))
        cap = tex("the threshold", 28, HI).next_to(t, DOWN, buff=0.1)
        self.play(Create(nl), FadeIn(t), FadeIn(cap), run_time=min(0.8, 0.14 * T))
        band = Rectangle(width=nl.n2p(8)[0] - nl.n2p(0)[0], height=0.5, stroke_width=0, fill_color=PRICE, fill_opacity=0.3).move_to(nl.n2p(4))
        bits = VGroup()
        blab = tex("bits:", 30, DIM).move_to([-2.0, 1.6, 0])
        self.play(FadeIn(band), FadeIn(blab), run_time=min(0.3, 0.05 * T))
        lo, hi = 0.0, 8.0
        each = 0.7 * T / 4
        for k in range(4):
            mid = (lo + hi) / 2
            b = 1 if thr >= mid else 0
            lo, hi = (mid, hi) if b else (lo, mid)
            nb = Rectangle(width=nl.n2p(hi)[0] - nl.n2p(lo)[0], height=0.5, stroke_width=0, fill_color=PRICE, fill_opacity=0.3).move_to(nl.n2p((lo + hi) / 2))
            bit = math(str(b), 40, PRICE)
            bit.move_to([-0.9 + 0.6 * k, 1.6, 0])
            bits.add(bit)
            self.play(Transform(band, nb), FadeIn(bit, shift=0.2 * DOWN), run_time=max(min(0.9, each * 0.7), 0.25))
            self.wait(max(each * 0.3, 0.05))
        self.hold("c17.bits")
        self.play(FadeOut(VGroup(nl, t, cap, band, bits, blab)), run_time=0.4)

        # scaling by Lambda, a shift psi, prices p
        self.at("c17.scale")
        T = self.left("c17.scale")
        lam = math(r"\Lambda = 2^{k} > 3n^3", 40).move_to([-3.6, 2.0, 0])
        laml = tex("a large power of two", 28, DIM).next_to(lam, RIGHT, buff=0.5)
        self.play(Write(lam), FadeIn(laml), run_time=min(1.0, 0.08 * T))
        wj = math(r"w_j(e) = \big\lfloor \Lambda\, w(e) / 2^j \big\rfloor", 38).move_to([-3.2, 0.85, 0])
        self.wait(0.05 * T)
        self.play(Write(wj), run_time=min(1.0, 0.08 * T))
        cells = VGroup(*[Square(0.42, color=DIM, stroke_width=2) for _ in range(8)]).arrange(RIGHT, buff=0.06).move_to([3.4, 0.85, 0])
        digits = "10110100"
        ds = VGroup(*[math(d, 30, PRICE).move_to(c) for d, c in zip(digits, cells)])
        cover = VGroup(*[Square(0.42, stroke_width=0, fill_color=FAINT, fill_opacity=1).move_to(c) for c in cells])
        self.add(cells, ds, cover)
        self.play(FadeIn(VGroup(cells, ds, cover)), run_time=0.3)
        self.play(LaggedStart(*[FadeOut(c) for c in cover], lag_ratio=0.5), run_time=min(2.2, 0.17 * T))
        # an edge with the shift and the prices
        u = Dot([-2.0, -0.75, 0], radius=0.12, color=INK)
        v = Dot([2.0, -0.75, 0], radius=0.12, color=INK)
        e = Arrow(u.get_center(), v.get_center(), buff=0.16, color=INK, stroke_width=3)
        ul, vl = math("u", 32).next_to(u, LEFT, buff=0.15), math("v", 32).next_to(v, RIGHT, buff=0.15)
        lab = mtex(r"w_j(u,v)", "+", r"\psi", size=34).next_to(e, UP, buff=0.12)
        lab[2].set_color(HI)
        self.play(FadeIn(VGroup(u, v, e, ul, vl)), FadeIn(lab[0]), run_time=min(0.7, 0.06 * T))
        shift = tex("the shift $\\psi$, added to every edge", 28, HI).move_to([4.6, -0.3, 0])
        self.play(FadeIn(lab[1:]), FadeIn(shift), run_time=min(0.8, 0.07 * T))
        pu, pv = tag("p(u)", u, DOWN, PRICE, 30), tag("p(v)", v, DOWN, PRICE, 30)
        self.wait(0.05 * T)
        self.play(FadeIn(pu), FadeIn(pv), run_time=min(0.6, 0.06 * T))
        ch = mtex(r"\hat c(u,v)", "=", r"w_j(u,v)", "+", r"\psi", "+", r"p(u) - p(v)", r"\;\ge\; 0", size=40).move_to([0, -2.4, 0])
        ch[4].set_color(HI)
        ch[6].set_color(PRICE)
        ch[7].set_color(LEAF)
        self.play(Write(ch), run_time=min(1.6, 0.13 * T))
        self.hold("c17.scale")
        self.play(FadeOut(VGroup(lam, laml, wj, cells, ds, u, v, e, ul, vl, lab, shift, pu, pv)), ch.animate.scale(0.85).move_to([0, 1.95, 0]), run_time=0.4)
        self.ch = ch

        # the promise
        self.at("c17.inv")
        T = self.left("c17.inv")
        pt = tex(r"\textbf{the promise}", 32, HI).move_to([0, 0.95, 0])
        alt1 = math(r"\psi \le 2", 42, HI).move_to([-3.6, -0.4, 0])
        orr = tex("or", 32, DIM).move_to([-1.4, -0.4, 0])
        alt2 = tex(r"some simple cycle has mean $< 3$ under $\hat c$", 32).move_to([2.9, -0.4, 0])
        self.play(FadeIn(pt), run_time=min(0.5, 0.06 * T))
        self.play(Write(alt1), run_time=min(0.8, 0.1 * T))
        self.wait(0.1 * T)
        self.play(FadeIn(orr), FadeIn(alt2), run_time=min(0.9, 0.12 * T))
        cyc = WGraph({"a": [1.6, -1.6], "b": [3.6, -1.6], "c": [2.6, -3.0]}, [("a", "b", 1), ("b", "c", 4), ("c", "a", 2)], labels=False, size=30)
        cm = math(r"\frac{1 + 4 + 2}{3} = \frac73 < 3", 32, LEAF).move_to([5.3, -2.3, 0])
        self.play(Create(cyc), run_time=min(1.0, 0.12 * T))
        self.play(Write(cm), run_time=min(0.9, 0.12 * T))
        self.hold("c17.inv")
        promise = VGroup(pt, alt1, orr, alt2)
        target = VGroup(tex(r"\textbf{promise:}", 28, HI), math(r"\psi \le 2", 32, HI), tex("or some simple cycle has mean $< 3$ under $\\hat c$", 28)).arrange(RIGHT, buff=0.25).move_to([0, 2.65, 0])
        box = SurroundingRectangle(target, color=HI, buff=0.15, corner_radius=0.1)
        self.play(FadeOut(VGroup(cyc, cm, self.head)), FadeOut(ch), ReplacementTransform(promise, target), run_time=0.4)
        self.add(box)
        self.promise = VGroup(target, box)

    # -- each bit: double, two probes -------------------------------------------------
    def probes(self):
        self.at("c17.step")
        T = self.left("c17.step")
        psi = math(r"\psi = 6", 44, HI).move_to([-4.6, 1.2, 0])
        pp = math(r"p", 44, PRICE).move_to([-2.2, 1.2, 0])
        self.play(FadeIn(psi), FadeIn(pp), run_time=min(0.5, 0.1 * T))
        psi2 = math(r"\psi = 12", 44, HI).move_to(psi)
        pp2 = math(r"2p", 44, PRICE).move_to(pp)
        dbl = tex("double", 28, DIM).move_to([-3.4, 0.45, 0])
        self.play(Transform(psi, psi2), Transform(pp, pp2), FadeIn(dbl), run_time=min(0.9, 0.18 * T))
        p1 = card("probe 1", 2.6, 0.8, INK, 30).move_to([1.2, 1.2, 0])
        p2 = card("probe 2", 2.6, 0.8, INK, 30).move_to([4.6, 1.2, 0])
        self.play(LaggedStart(FadeIn(p1, shift=0.2 * LEFT), FadeIn(p2, shift=0.2 * LEFT), lag_ratio=0.4), run_time=min(1.2, 0.25 * T))

        self.at("c17.probe")
        T = self.left("c17.probe")
        self.play(p1[0].animate.set_color(HI), FadeOut(dbl), run_time=min(0.4, 0.06 * T))
        corr = card(r"one correction on $\hat c - 2$", 5.0, 0.85, COST, 30).move_to([1.2, -0.4, 0])
        ar = Arrow(p1.get_bottom(), corr.get_top(), buff=0.08, color=DIM, stroke_width=3)
        goal = math(r"\text{try } \psi \to \psi - 2", 34, HI).move_to([-3.8, -0.4, 0])
        self.play(GrowArrow(ar), FadeIn(corr), run_time=min(0.8, 0.15 * T))
        self.play(Write(goal), run_time=min(0.8, 0.15 * T))

        self.at("c17.success")
        T = self.left("c17.success")
        ok = check_mark(0.5).move_to(p1[0].get_right() + 0.05 * LEFT + 0.42 * UP)
        psi3 = math(r"\psi = 10", 44, HI).move_to(psi)
        pp3 = math(r"p + p'", 44, PRICE).move_to(pp).shift(0.2 * RIGHT)
        kept = tex("prices kept", 28, PRICE).next_to(pp3, DOWN, buff=0.25)
        self.play(Create(ok), p1[0].animate.set_color(LEAF), run_time=min(0.6, 0.12 * T))
        self.play(Transform(psi, psi3), Transform(pp, pp3), FadeIn(kept), FadeOut(goal), run_time=min(1.0, 0.2 * T))

        self.at("c17.failure")
        T = self.left("c17.failure")
        self.play(FadeOut(ar), corr.animate.move_to([4.0, -0.4, 0]), p2[0].animate.set_color(HI), run_time=min(0.6, 0.08 * T))
        ar2 = Arrow(p2.get_bottom(), corr.get_top(), buff=0.08, color=DIM, stroke_width=3)
        self.play(GrowArrow(ar2), run_time=min(0.4, 0.06 * T))
        bad = cross_mark(0.42).move_to(p2[0].get_right() + 0.05 * LEFT + 0.42 * UP)
        self.play(Create(bad), p2[0].animate.set_color(NEG), run_time=min(0.5, 0.07 * T))
        chain = VGroup(
            tex(r"the costs were not restricted", 30, NEG),
            math(r"\Rightarrow", 32, DIM),
            tex(r"some cycle has mean $< 3$", 30),
            math(r"\Rightarrow", 32, DIM),
            tex("the promise holds", 30, HI),
        ).arrange(RIGHT, buff=0.2).move_to([0, -2.0, 0])
        stay = math(r"\psi \text{ stays } 10", 30, HI).next_to(psi, DOWN, buff=0.3)
        for i, part in enumerate(chain):
            self.play(FadeIn(part, shift=0.1 * RIGHT), run_time=min(0.45, 0.08 * T))
        self.play(Indicate(self.promise, color=HI, scale_factor=1.03), FadeIn(stay), run_time=min(0.9, 0.14 * T))
        self.hold("c17.failure")
        self.play(FadeOut(VGroup(psi, pp, kept, p1, p2, ok, bad, corr, ar2, chain, stay)), run_time=0.4)

        # at most two corrections per bit
        self.at("c17.two-corrections")
        T = self.left("c17.two-corrections")
        rows = VGroup()
        for j in range(4):
            lab = tex(f"bit {j + 1}", 28, DIM)
            bxs = VGroup(*[RoundedRectangle(width=0.9, height=0.45, corner_radius=0.08, color=COST, fill_color=COST, fill_opacity=0.3, stroke_width=2) for _ in range(2)]).arrange(RIGHT, buff=0.12)
            rows.add(VGroup(lab, bxs).arrange(DOWN, buff=0.15))
        dots = math(r"\cdots", 40, DIM)
        strip = VGroup(*rows, dots).arrange(RIGHT, buff=0.55).move_to([0, 0.55, 0])
        each = tex(r"at most two corrections per bit", 32, COST).next_to(strip, DOWN, buff=0.4)
        self.play(LaggedStart(*[FadeIn(r, shift=0.15 * UP) for r in rows], lag_ratio=0.25), FadeIn(dots), run_time=min(1.4, 0.2 * T))
        self.play(FadeIn(each), run_time=min(0.6, 0.08 * T))
        bs = VGroup(tex("no binary search that repeats a whole", 28, DIM), tex("shortest-path computation at every probe", 28, DIM)).arrange(DOWN, buff=0.1).move_to([0.4, -2.5, 0])
        x = cross_mark(0.36).next_to(bs, LEFT, buff=0.3)
        self.wait(0.12 * T)
        self.play(FadeIn(bs), run_time=min(0.7, 0.1 * T))
        self.play(Create(x), run_time=min(0.6, 0.1 * T))
        self.hold("c17.two-corrections")
        self.clear()

    # -- the last bit: the cycle ----------------------------------------------------------
    def last_bit(self):
        self.at("c17.end")
        T = self.left("c17.end")
        head = tex("the last bit", 36, DIM).to_edge(UP, buff=0.4)
        big = math(r"\psi > 3n", 56, HI).move_to([0, 0.6, 0])
        why = tex("because some cycle is negative", 30, NEG).next_to(big, DOWN, buff=0.4)
        self.play(FadeIn(head), Write(big), run_time=min(1.0, 0.25 * T))
        self.play(FadeIn(why), run_time=min(0.7, 0.15 * T))
        self.hold("c17.end")

        self.at("c17.find")
        T = self.left("c17.find")
        self.play(FadeOut(why), big.animate.scale(0.6).move_to([4.2, 2.2, 0]), run_time=min(0.6, 0.06 * T))
        pos = {"v1": [-5.4, 0.2], "v2": [-3.2, 1.7], "v3": [-0.8, 0.4], "v4": [-1.8, -1.9], "v5": [-4.6, -1.9]}
        ed = [("v1", "v2", 18), ("v2", "v3", 2), ("v3", "v4", 4), ("v4", "v2", 1), ("v1", "v5", 9), ("v5", "v4", 21), ("v4", "v1", 16)]
        g = WGraph(pos, ed, labels=False, size=30)
        for k, wl in g.w.items():
            wl.set_color(INK)
        self.play(Create(g), run_time=min(1.2, 0.11 * T))
        n5 = tex(r"$n = 5$, so $3n = 15$", 30).move_to([3.6, 1.2, 0])
        self.play(FadeIn(n5), run_time=min(0.5, 0.05 * T))
        keep = tex(r"keep the edges with $\hat c < 15$", 30, HI).move_to([3.6, 0.3, 0])
        lit = [k for k, w in [((u, v), w) for u, v, w in ed] if w < 15]
        dim = [k for k, w in [((u, v), w) for u, v, w in ed] if w >= 15]
        self.play(FadeIn(keep), *[g.e[k].animate.set_color(HI).set_stroke(width=5) for k in lit], *[g.w[k].animate.set_color(HI) for k in lit], *[g.e[k].animate.set_opacity(0.25) for k in dim], *[g.w[k].animate.set_opacity(0.3) for k in dim], run_time=min(1.0, 0.1 * T))
        dfs = tex("a depth-first search closes a cycle", 30).move_to([3.6, -0.6, 0])
        self.play(FadeIn(dfs), run_time=min(0.5, 0.05 * T))
        token = Dot(g.v["v1"].get_center(), radius=0.15, color=PRICE)
        self.add(token)
        walk = [("v1", "v5"), ("v5", "v1"), ("v2", "v3"), ("v3", "v4"), ("v4", "v2")]
        each = 0.36 * T / len(walk)
        for u, v in walk:
            if (u, v) == ("v5", "v1"):
                self.play(token.animate.move_to(g.v["v2"]), run_time=max(each, 0.25))
                continue
            self.play(token.animate.move_to(g.v[v]), g.v[v].animate.set_color(PRICE), run_time=max(each, 0.25))
        ring = VGroup(*[g.e[k].copy().set_stroke(LEAF, width=8) for k in [("v2", "v3"), ("v3", "v4"), ("v4", "v2")]])
        self.play(FadeOut(token), Create(ring), run_time=min(0.7, 0.07 * T))
        tot = math(r"2 + 4 + 1 = 7 < 15", 32, LEAF).move_to([3.6, -1.5, 0])
        self.play(Write(tot), run_time=min(0.7, 0.07 * T))
        self.hold("c17.find")
        self.clear()

    # -- the window of means ------------------------------------------------------------
    def window(self):
        self.at("c17.window")
        T = self.left("c17.window")
        axis = Arrow([-6.4, 0, 0], [6.5, 0, 0], buff=0, color=DIM, stroke_width=3, tip_length=0.2)
        al = tex("mean of a cycle", 26, DIM).move_to([5.3, -0.45, 0])
        head = tex("the means of cycles", 36, DIM).to_edge(UP, buff=0.4)
        self.play(FadeIn(head), Create(axis), FadeIn(al), run_time=min(0.8, 0.1 * T))
        L, R = -0.8, 0.6
        win = Rectangle(width=R - L, height=0.8, stroke_color=HI, stroke_width=3, fill_color=HI, fill_opacity=0.18).move_to([(L + R) / 2, 0, 0])
        ll = math(r"-\frac{\psi}{\Lambda}", 32, HI).next_to([L, -0.45, 0], DOWN, buff=0.05).align_to([L, 0, 0], RIGHT)
        rl = math(r"\frac{3n - \psi}{\Lambda}", 32, HI).next_to([R, -0.45, 0], DOWN, buff=0.05).align_to([R, 0, 0], LEFT)
        self.play(FadeIn(win), FadeIn(ll), FadeIn(rl), run_time=min(0.9, 0.12 * T))
        found = Dot([-0.3, 0, 0], radius=0.13, color=HI)
        fl = tex("the cycle found", 26, HI).move_to([-0.1, 1.05, 0])
        self.play(FadeIn(found, scale=0.5), FadeIn(fl), run_time=min(0.6, 0.08 * T))
        br = Brace(win, UP, buff=0.05, color=HI)
        width = math(r"\text{width } \frac{3n}{\Lambda} < \frac{1}{n^2}", 34, HI).move_to([0, 2.1, 0])
        self.wait(0.08 * T)
        self.play(FadeOut(fl), GrowFromCenter(br), Write(width), run_time=min(1.2, 0.17 * T))
        self.play(Circumscribe(width, color=HI), run_time=min(1.0, 0.15 * T))

        self.at("c17.separate")
        T = self.left("c17.separate")
        xs = [-5.5, -3.8, -2.1, -0.3, 1.5, 3.3, 5.0]
        ticks = VGroup(*[Line([x, -0.22, 0], [x, 0.22, 0], color=INK, stroke_width=4) for x in xs])
        tl = tex("possible means of simple cycles", 26).move_to([-3.8, -1.35, 0])
        self.play(LaggedStart(*[Create(t) for t in ticks], lag_ratio=0.1), FadeIn(tl), run_time=min(1.2, 0.3 * T))
        gap = BraceBetweenPoints([1.5, 0.3, 0], [3.3, 0.3, 0], UP, color=INK)
        gl = math(r"\ge \frac{1}{n^2}", 32).next_to(gap, UP, buff=0.08)
        self.play(GrowFromCenter(gap), Write(gl), run_time=min(1.0, 0.3 * T))

        self.at("c17.floor")
        T = self.left("c17.floor")
        shade = Rectangle(width=L + 6.4, height=0.8, stroke_width=0, fill_color=NEG, fill_opacity=0.2).move_to([(L - 6.4) / 2, 0, 0])
        sl = tex(r"no cycle has a mean here", 28, NEG).move_to([-3.6, 1.0, 0])
        self.play(FadeIn(shade), FadeIn(sl), ticks[:3].animate.set_opacity(0.3), tl.animate.set_opacity(0.0), run_time=min(1.0, 0.12 * T))
        because = tex(r"because every reduced cost is $\ge 0$", 28, DIM).move_to([-3.6, -1.35, 0])
        self.play(FadeIn(because), run_time=min(0.6, 0.08 * T))
        self.wait(0.15 * T)
        mn = tex(r"so the minimum mean lies in the window too", 30, INK).move_to([0, -2.6, 0])
        arr = Arrow(mn.get_top() + 0.05 * UP, [(L + R) / 2, -1.25, 0], buff=0.1, color=DIM, stroke_width=3)
        self.play(FadeIn(mn), GrowArrow(arr), run_time=min(0.9, 0.12 * T))

        self.at("c17.exact")
        T = self.left("c17.exact")
        lone = ticks[3]
        self.play(lone.animate.set_color(LEAF).set_stroke(width=7), found.animate.set_color(LEAF), FadeOut(mn), FadeOut(arr), run_time=min(0.7, 0.15 * T))
        res = tex("one possible mean: the cycle found has the minimum mean", 30, LEAF).move_to([0, -2.6, 0])
        self.play(FadeIn(res, shift=0.1 * UP), run_time=min(0.8, 0.2 * T))
        self.hold("c17.exact")
        self.clear()

        self.at("c17.cost")
        T = self.left("c17.cost")
        bound = math(r"O\!\left(n + \frac{m\,\log^{3/2} n\,\log(nW)}{\sqrt{\log\log n}}\right)", 50, PEEL).move_to([0, 0.4, 0])
        same = tex("the same time bound as the distances", 32, DIM).next_to(bound, DOWN, buff=0.4)
        self.play(Write(bound), run_time=min(1.4, 0.5 * T))
        self.play(FadeIn(same), run_time=min(0.6, 0.25 * T))
