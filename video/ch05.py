"""Chapter 5: mass, the deficit and light shells, why a merge needs about L rounds,
credit and the cost per credit (Figs. 8, 10, 19, eq. (currency))."""

from common import *  # noqa: F403


def rect(x0, y0, x1, y1, color=INK, fill=None, opacity=1.0, stroke=2):
    """A rectangle given by its corners."""
    r = Rectangle(width=x1 - x0, height=y1 - y0, stroke_color=color, stroke_width=stroke)
    if fill is not None:
        r.set_fill(fill, opacity)
    return r.move_to([(x0 + x1) / 2, (y0 + y1) / 2, 0])


def p(x, y):
    return np.array([x, y, 0.0])


class Ch05(NarratedScene):
    chapter = "05"

    def fit(self, cue, *steps, share=0.9):
        """Play the steps one after another within a share of what is left of the line.

        A step is (weight, animations): a list, a function that returns one (built when
        its turn comes), or None for a pause."""
        total_time = self.left(cue) * share
        total = sum(w for w, _ in steps)
        for w, a in steps:
            rt = max(total_time * w / total, 0.1)
            if callable(a):
                a = a()
            if a:
                self.play(*a, run_time=rt)
            else:
                self.wait(rt)

    def construct(self):
        self.mass()
        self.shells()
        self.yardstick()
        self.how_many()
        self.progress()
        self.accounting()
        self.old_and_new()
        self.finish()

    # -- mass of a vertex, V and L ------------------------------------------------
    def mass(self):
        pos = {"v": [-2.6, -0.3], "a": [-5.2, 1.4], "b": [-5.0, -2.3], "c": [-0.2, 1.6], "d": [-0.4, -2.4]}
        g = WGraph(pos, [("a", "v", None), ("b", "v", None), ("v", "c", None), ("c", "d", None), ("d", "b", None)], labels=False, radius=0.14)
        star = [("a", "v"), ("b", "v"), ("v", "c")]
        self.at("c05.mass")
        cnt = math(r"\text{mass} = 1", 48, MASS).move_to(p(1.4, 0.4), aligned_edge=LEFT)
        state = {"cnt": cnt}

        def count(k):
            def build():
                new = math(rf"\text{{mass}} = 1 + {k}", 48, MASS).move_to(p(1.4, 0.4), aligned_edge=LEFT)
                return [Indicate(g.e[star[k - 1]], color=MASS, scale_factor=1.15), Transform(state["cnt"], new)]
            return build

        self.fit(
            "c05.mass",
            (2.5, [FadeIn(g.v["v"], scale=0.5), *[FadeIn(g.v[k]) for k in "abc"], *[GrowArrow(g.e[e]) for e in star]]),
            (1.5, [g.v["v"].animate.set_color(HI), Flash(g.v["v"], color=HI), FadeIn(cnt)]),
            (1.2, count(1)),
            (1.2, count(2)),
            (1.2, count(3)),
            (1.5, lambda: [Transform(state["cnt"], math(r"\text{mass} = 1 + 3 = 4", 48, MASS).move_to(p(1.4, 0.4), aligned_edge=LEFT))]),
        )

        # every vertex gets its mass; scanning a set costs its mass
        self.at("c05.massname")
        masses = {"a": 2, "b": 3, "c": 3, "d": 3, "v": 4}
        where = {"a": UP, "b": DOWN, "c": UP, "d": DOWN, "v": DR}
        tags = {k: tag(str(m), g.v[k], where[k], MASS, 32, buff=0.12) for k, m in masses.items()}
        say = math(r"\text{time to scan a set} \;\propto\; \text{its mass}", 36).move_to(p(3.6, -0.9))
        say[0][:4].set_color(COST)
        group = RoundedRectangle(width=3.6, height=5.6, corner_radius=0.4, color=HI, stroke_width=3).move_to(p(-1.3, -0.4))
        group = DashedVMobject(group, num_dashes=60)
        total = math(r"4 + 3 + 3 = 10", 36, MASS).next_to(say, DOWN, buff=0.4)
        self.fit(
            "c05.massname",
            (2, [Create(g.e["c", "d"]), Create(g.e["d", "b"]), FadeIn(g.v["d"]), g.v["v"].animate.set_color(INK)]),
            (2, [LaggedStart(*[FadeIn(t, scale=0.6) for t in tags.values()], lag_ratio=0.15)]),
            (2, [Write(say)]),
            (2, [Create(group)]),
            (1.5, [FadeIn(total, shift=0.2 * UP)]),
        )

        self.at("c05.log")
        whole = DashedVMobject(RoundedRectangle(width=6.4, height=5.9, corner_radius=0.5, color=MASS, stroke_width=3).move_to(p(-2.65, -0.35)), num_dashes=90)
        vdef = math(r"V = \text{mass of the whole graph}", 38).move_to(p(3.5, 2.6))
        vdef[0][0].set_color(MASS)
        ldef = math(r"L \approx \log_2 V", 44).move_to(p(3.5, 1.5))
        ldef[0][0].set_color(HI)
        chain = math(r"1 \to 2 \to 4 \to 8 \to \cdots \to V", 40, MASS).move_to(p(3.5, -0.7))
        br = Brace(chain, DOWN, color=DIM)
        brl = tex(r"$L$ doublings", 32, HI).next_to(br, DOWN, buff=0.15)
        self.fit(
            "c05.log",
            (1.5, [FadeOut(group), FadeOut(total), FadeOut(say), FadeOut(state["cnt"]), Create(whole)]),
            (2, [Write(vdef)]),
            (1.2, None),
            (2, [Write(ldef)]),
            (2.5, [Write(chain)]),
            (1.5, [GrowFromCenter(br), FadeIn(brl)]),
        )
        self.hold("c05.log")
        self.clear()

    # -- shells, the deficit, light shells ----------------------------------------------
    def shells(self):
        C = p(-3.5, -0.5)
        r0, dr, k = 0.9, 0.2, 9
        ms = [3, 2, 4, 1, 3, 2, 4, 1, 2]
        rng = np.random.default_rng(7)
        core = Circle(radius=r0, fill_color=CORE_FILL, fill_opacity=1, stroke_color=CORE, stroke_width=2).move_to(C)
        center = Dot(C, radius=0.07, color=INK)
        dots = VGroup()
        for i, m in enumerate(ms):
            off = rng.uniform(0, TAU)
            for j in range(m):
                ang = off + TAU * j / m + rng.uniform(-0.3, 0.3)
                rad = r0 + dr * i + rng.uniform(0.06, dr - 0.06)
                dots.add(Dot(C + rad * np.array([np.cos(ang), np.sin(ang), 0]), radius=0.045, color=INK))
        thick = Annulus(inner_radius=r0, outer_radius=r0 + k * dr, fill_color=SKIN, fill_opacity=0.12, stroke_color=SKIN, stroke_width=1.5).move_to(C)
        self.at("c05.shells")
        l1 = tex("a thick layer can still have little mass", 30).move_to(p(3.3, 2.1))
        l2 = tex("how thick can we afford?", 34, HI).move_to(p(3.3, 1.3))
        self.fit(
            "c05.shells",
            (1.5, [FadeIn(core), FadeIn(center, scale=0.5)]),
            (2, [FadeIn(thick), LaggedStart(*[FadeIn(d, scale=0.3) for d in dots], lag_ratio=0.03)]),
            (2, [FadeIn(l1, shift=0.2 * UP)]),
            (1.5, [Write(l2)]),
        )

        # thin shells and the bar chart of their masses
        self.at("c05.shellsdef")
        rings = VGroup(*[Circle(radius=r0 + dr * (i + 1), color=SKIN, stroke_width=1.6).move_to(C) for i in range(k)])
        xs = [1.2 + 0.6 * i for i in range(k)]
        base_y, unit = -2.4, 0.5
        bars = VGroup(*[rect(x - 0.21, base_y, x + 0.21, base_y + unit * m, color=INK, fill=INK, opacity=0.55, stroke=1.5) for x, m in zip(xs, ms)])
        base = Line(p(0.85, base_y), p(6.35, base_y), color=DIM, stroke_width=2)
        bcap = tex("mass that each shell adds", 26, DIM).move_to(p(3.6, -2.85))
        pick = 3
        ring_hi = Annulus(inner_radius=r0 + dr * pick, outer_radius=r0 + dr * (pick + 1), fill_color=HI, fill_opacity=0.45, stroke_width=0).move_to(C)
        skinq = VGroup(tex("skin?", 30, HI).move_to(p(xs[pick], 0.05)))
        skinq.add(Arrow(p(xs[pick], -0.15), bars[pick].get_top() + 0.05 * UP, buff=0, color=HI, stroke_width=3, max_tip_length_to_length_ratio=0.15))
        self.fit(
            "c05.shellsdef",
            (1.2, [FadeOut(l1), FadeOut(l2), FadeOut(thick)]),
            (2, [LaggedStart(*[Create(r) for r in rings], lag_ratio=0.1)]),
            (2.5, [Create(base), LaggedStart(*[GrowFromEdge(b, DOWN) for b in bars], lag_ratio=0.08), FadeIn(bcap)]),
            (1.5, [FadeIn(ring_hi), bars[pick].animate.set_fill(HI, 0.8).set_stroke(HI), FadeIn(skinq)]),
        )

        # the ball of mass a in a region of mass mu; its deficit
        self.at("c05.deficit")
        region = RoundedRectangle(width=6.0, height=6.0, corner_radius=0.4, color=MASS, stroke_width=3).move_to(p(-3.5, -0.5))
        mu = math(r"\mu", 40, MASS).move_to(p(-6.1, 2.1))
        a = math("a", 40, MASS).move_to(C)
        f1 = math(r"\delta = \log_2 (\mu / a)", 44).move_to(p(3.6, 2.7))
        f1[0][0].set_color(HI)
        f1[0][7].set_color(MASS)
        f1[0][9].set_color(MASS)
        f1b = tex(r"the \emph{deficit}: how many times the\\ball can still double", 28, DIM).next_to(f1, DOWN, buff=0.2)
        self.fit(
            "c05.deficit",
            (1.5, [FadeOut(ring_hi), FadeOut(skinq), bars[pick].animate.set_fill(INK, 0.55).set_stroke(INK)]),
            (2, [Create(region), FadeIn(mu)]),
            (1.5, [ReplacementTransform(center, a)]),
            (2.5, [Write(f1)]),
            (2, [FadeIn(f1b, shift=0.2 * UP)]),
        )

        # light shells
        self.at("c05.light")
        thr_y = base_y + unit * 1.5
        thr = DashedLine(p(0.85, thr_y), p(6.35, thr_y), color=MASS, stroke_width=3)
        thr_l = math(r"\tfrac{\delta}{L}\, a", 32, MASS).next_to(thr, LEFT, buff=0.12)
        f2 = math(r"\text{light:}\ \text{adds} \le \tfrac{\delta}{L}\cdot a", 42).move_to(p(3.6, 0.55))
        f2[0][:6].set_color(SKIN)
        light = [i for i, m in enumerate(ms) if m <= 1.5]
        heavy = [i for i, m in enumerate(ms) if m > 1.5]
        lrings = VGroup(*[Annulus(inner_radius=r0 + dr * i, outer_radius=r0 + dr * (i + 1), fill_color=SKIN, fill_opacity=0.55, stroke_width=0).move_to(C) for i in light])
        self.fit(
            "c05.light",
            (2, [Write(f2)]),
            (2, [Create(thr), FadeIn(thr_l)]),
            (2, [*[bars[i].animate.set_fill(SKIN, 0.9).set_stroke(SKIN) for i in light], *[bars[i].animate.set_fill(NEG, 0.35).set_stroke(NEG) for i in heavy], FadeIn(lrings)]),
        )

        self.at("c05.yardstick")
        why = tex("why this yardstick?", 32, HI).next_to(f2, DOWN, buff=0.25)
        self.fit("c05.yardstick", (1, [Circumscribe(f2, color=HI), FadeIn(why)]), share=0.6)
        self.hold("c05.yardstick")
        self.clear()

    # -- why delta / L: copies stay below e ------------------------------------------------
    def yardstick(self):
        radii = [1.0, 0.8, 0.64, 0.5, 0.38, 0.28]
        gap = 0.95
        total = sum(2 * r for r in radii) + gap * (len(radii) - 1)
        x = -total / 2
        pieces, centers = VGroup(), []
        for r in radii:
            c = p(x + r, 1.5)
            pieces.add(Circle(radius=r, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=2).move_to(c))
            centers.append(c)
            x += 2 * r + gap
        arrows, dl = VGroup(), VGroup()
        for i in range(len(radii) - 1):
            a0 = pieces[i].get_right() + 0.08 * RIGHT
            a1 = pieces[i + 1].get_left() + 0.08 * LEFT
            arr = Arrow(a0, a1, buff=0, color=DIM, stroke_width=3, max_tip_length_to_length_ratio=0.3)
            arrows.add(arr)
            dl.add(math(rf"\delta_{i + 1}", 34, HI).next_to(arr, UP, buff=0.12))
        head = tex("one vertex on its way down the recursion", 32, DIM).move_to(p(0, 3.2))
        dot = Dot(centers[0], radius=0.09, color=HI)
        self.at("c05.bounded")
        T = self.left("c05.bounded") * 0.9
        self.play(FadeIn(head), FadeIn(pieces[0]), FadeIn(dot, scale=0.5), run_time=0.15 * T)
        for i in range(len(radii) - 1):
            self.play(GrowArrow(arrows[i]), FadeIn(dl[i], shift=0.1 * DOWN), FadeIn(pieces[i + 1]), dot.animate.move_to(centers[i + 1]), run_time=0.1 * T)
        s = math(r"\delta_1 + \delta_2 + \delta_3 + \cdots \;\le\; L", 44).move_to(p(0, -0.2))
        self.play(Write(s), run_time=0.3 * T)

        self.at("c05.e")
        prod = math(r"\text{copies} \;\le\; \Big(1 + \tfrac{\delta_1}{L}\Big)\Big(1 + \tfrac{\delta_2}{L}\Big)\cdots \;\le\; e^{(\delta_1 + \delta_2 + \cdots)/L} \;\le\; e \approx 2.7", 38).move_to(p(0, -1.35))
        prod[0][:6].set_color(SKIN)
        x0, sc = -5.6, 2.6
        one = Line(p(x0 + sc, -2.85), p(x0 + sc, -2.35), color=DIM, stroke_width=2)
        one_l = math("1", 28, DIM).next_to(one, DOWN, buff=0.08)
        ee = DashedLine(p(x0 + sc * np.e, -3.0), p(x0 + sc * np.e, -2.2), color=HI, stroke_width=3)
        ee_l = math("e", 32, HI).next_to(ee, DOWN, buff=0.08)
        bar = rect(x0, -2.75, x0 + sc, -2.45, color=SKIN, fill=SKIN, opacity=0.7, stroke=1.5)
        bar_l = tex("copies", 26, SKIN).move_to(p(x0, -2.2), aligned_edge=LEFT)
        T = self.left("c05.e") * 0.9
        self.play(Write(prod), run_time=0.3 * T)
        self.play(FadeIn(bar), FadeIn(bar_l), Create(one), FadeIn(one_l), Create(ee), FadeIn(ee_l), run_time=0.12 * T)
        vals = [4, 3, 5, 4, 4]  # an example with L = 20: the product ends at 2.48
        prodv = 1.0
        for i, d in enumerate(vals):
            prodv *= 1 + d / 20
            nb = rect(x0, -2.75, x0 + sc * prodv, -2.45, color=SKIN, fill=SKIN, opacity=0.7, stroke=1.5)
            self.play(Transform(bar, nb), Indicate(dl[i], color=HI), run_time=0.1 * T)

        self.at("c05.ok")
        chk = VMobject(color=LEAF, stroke_width=8).set_points_as_corners([p(-0.25, 0), p(-0.08, -0.18), p(0.25, 0.22)]).move_to(p(3.0, -2.6))
        ok = tex("bounded", 34, LEAF).next_to(chk, RIGHT, buff=0.25)
        self.fit("c05.ok", (1, [Create(chk), FadeIn(ok, shift=0.1 * RIGHT)]), share=0.7)
        self.hold("c05.ok")
        self.clear()

    # -- how many shells: L/L + ... + L/1 ----------------------------------------------------
    def how_many(self):

        Lp = 8  # the drawing uses L = 8
        xs = [0.0]
        for j in range(Lp):
            xs.append(xs[-1] + Lp / (Lp - j))
        X = lambda x: -5.6 + 0.5 * x  # noqa: E731
        Y = lambda y: -2.4 + 0.55 * y  # noqa: E731
        xax = Arrow(p(-5.6, -2.4), p(6.0, -2.4), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.02)
        yax = Arrow(p(-5.6, -2.4), p(-5.6, 2.35), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        xl = tex("shells", 28, DIM).next_to(xax.get_end(), UP, buff=0.15).shift(0.3 * LEFT)
        yl = tex(r"$\log_2$ (mass of the ball)", 28, DIM).rotate(PI / 2).move_to(p(-6.15, -0.4))
        top = DashedLine(p(-5.6, Y(Lp)), p(5.8, Y(Lp)), color=MASS, stroke_width=2.5)
        top_l = math(r"\log_2 \mu", 30, MASS).next_to(top, LEFT, buff=0.1).shift(0.0 * UP)
        curve = VMobject(color=PRICE, stroke_width=4).set_points_as_corners([p(X(x), Y(i)) for i, x in enumerate(xs)])
        # one small dot per shell along the curve
        sdots = VGroup()
        for s in range(int(xs[-1]) + 1):
            j = max(i for i in range(Lp + 1) if xs[i] <= s)
            if j == Lp:
                yv = Lp
            else:
                yv = j + (s - xs[j]) / (xs[j + 1] - xs[j])
            sdots.add(Dot(p(X(s), Y(yv)), radius=0.045, color=PRICE))
        grow = math(r"\text{every shell: mass} \times \big(1 + \tfrac{\delta}{L}\big)", 32).move_to(p(-3.0, 1.35))

        self.at("c05.butneed")
        q = tex("how many shells must we offer before one is light?", 34, HI).move_to(p(0, 3.25))
        self.fit("c05.butneed", (1.2, [Write(q)]), (1, [GrowArrow(xax), GrowArrow(yax), FadeIn(xl), FadeIn(yl), Create(top), FadeIn(top_l)]), share=0.9)

        self.at("c05.grow")
        T = self.left("c05.grow") * 0.9
        self.play(Create(curve), LaggedStart(*[FadeIn(d, scale=0.3) for d in sdots], lag_ratio=0.06), run_time=0.65 * T, rate_func=linear)
        self.play(FadeIn(grow, shift=0.2 * UP), run_time=0.3 * T)

        # one doubling at deficit delta takes about L / delta shells
        self.at("c05.doubling")
        k = 5
        a0, a1 = p(X(xs[k]), Y(k)), p(X(xs[k + 1]), Y(k))
        run = DashedLine(a0, a1, color=HI, stroke_width=3)
        rise = DashedLine(a1, p(X(xs[k + 1]), Y(k + 1)), color=HI, stroke_width=3)
        br = Brace(run, DOWN, buff=0.08, color=HI)
        brl = math(r"\approx L/\delta \text{ shells}", 30, HI).next_to(br, DOWN, buff=0.08)
        x2 = math(r"\times 2", 30, HI).next_to(rise, RIGHT, buff=0.12)
        self.fit("c05.doubling", (1, [Create(run), Create(rise)]), (1.4, [GrowFromCenter(br), FadeIn(brl), FadeIn(x2)]))

        # the runs of all the doublings
        self.at("c05.sum")
        cols = [INK, MASS]
        runs = VGroup(*[Line(p(X(xs[j]), -2.4), p(X(xs[j + 1]), -2.4), color=cols[j % 2], stroke_width=9) for j in range(Lp)])
        labs = {0: (r"L/L", 0), 1: (r"L/(L{-}1)", 1), 5: (r"L/3", 0), 6: (r"L/2", 0), 7: (r"L/1", 0)}
        rlabs = VGroup()
        for j, (s, row) in labs.items():
            rlabs.add(math(s, 28, cols[j % 2]).move_to(p((X(xs[j]) + X(xs[j + 1])) / 2, -2.8 - 0.45 * row)))
        dots3 = math(r"\cdots", 28, DIM).move_to(p(X(xs[3]) + 0.2, -2.8))
        sumf = math(r"\frac{L}{L} + \frac{L}{L-1} + \cdots + \frac{L}{1} \;\approx\; L \ln L \text{ shells}", 36).move_to(p(0.5, 3.15))
        end = Dot(curve.get_end(), radius=0.1, color=MASS)
        outl = tex("outgrows the region", 26, MASS).next_to(end, DOWN, buff=0.4).shift(0.6 * LEFT)
        T = self.left("c05.sum") * 0.9
        self.play(FadeOut(q), FadeOut(br), FadeOut(brl), FadeOut(run), FadeOut(rise), FadeOut(x2), FadeOut(grow), run_time=0.08 * T)
        for j in range(Lp):
            extra = [FadeIn(rlabs[list(labs).index(j)])] if j in labs else []
            if j == 3:
                extra.append(FadeIn(dots3))
            self.play(Create(runs[j]), *extra, run_time=0.065 * T)
        self.play(Write(sumf), run_time=0.25 * T)
        self.play(FadeIn(end, scale=0.5), FadeIn(outl), run_time=0.12 * T)

        self.at("c05.many")
        many = tex(r"so at least about $L$ shells must be on offer", 32, HI).move_to(p(0.5, 2.4))
        self.fit("c05.many", (1, [Write(many)]), share=0.8)

        # all of them inside a fixed range of radii: each is thin
        self.at("c05.thin")
        n = 22
        rx0, rx1, ry = -5.2, 5.2, -0.6
        ruler = Line(p(rx0, ry), p(rx1, ry), color=INK, stroke_width=3)
        ticks = VGroup(*[Line(p(rx0 + (rx1 - rx0) * i / n, ry - 0.12), p(rx0 + (rx1 - rx0) * i / n, ry + 0.12), color=INK, stroke_width=2) for i in range(n + 1)])
        r0l = math("0", 30, DIM).next_to(ticks[0], DOWN, buff=0.15)
        r1l = tex("diameter of the region", 28, DIM).next_to(ticks[-1], DOWN, buff=0.15).shift(0.9 * LEFT)
        cap = tex("one fixed range of radii", 30).move_to(p(0, -2.0))
        w = (rx1 - rx0) / n
        one = rect(rx0 + 9 * w, ry - 0.12, rx0 + 10 * w, ry + 0.12, color=HI, fill=HI, opacity=0.6, stroke=0)
        ob = Brace(one, UP, buff=0.12, color=HI)
        obl = tex("one shell: thin, so cheap to cross", 30, HI).next_to(ob, UP, buff=0.12)
        old = VGroup(xax, yax, xl, yl, top, top_l, curve, sdots, end, outl, rlabs, dots3)
        T = self.left("c05.thin") * 0.9
        self.play(FadeOut(old), ReplacementTransform(runs, ruler), run_time=0.25 * T)
        self.play(LaggedStart(*[Create(t) for t in ticks], lag_ratio=0.03), FadeIn(r0l), FadeIn(r1l), FadeIn(cap), run_time=0.3 * T)
        self.play(FadeIn(one), GrowFromCenter(ob), FadeIn(obl), run_time=0.25 * T)

        # so a merge with only the skin needs about L rounds over everything
        self.at("c05.rounds")
        O = p(-2.4, -2.9)
        ax1 = Arrow(O, O + 4.7 * UP, buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        ax2 = Arrow(O, O + 5.6 * RIGHT, buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        ax1l = tex("rounds", 28, DIM).next_to(ax1.get_end(), LEFT, buff=0.15)
        ax2l = tex("mass scanned", 28, DIM).next_to(ax2.get_end(), DOWN, buff=0.15).shift(0.4 * LEFT)
        work = rect(O[0], O[1], O[0] + 4.6, O[1] + 4.1, color=INK, fill=CORE_FILL, opacity=1)
        wl = tex("one merge", 32).move_to(work)
        lr = math(r"\approx L", 40, COST).next_to(work, LEFT, buff=0.25)
        wr = tex("the whole region", 28, MASS).next_to(work, DOWN, buff=0.2)
        T = self.left("c05.rounds") * 0.9
        self.play(FadeOut(VGroup(ruler, ticks, r0l, r1l, cap, one, ob, obl, sumf, many)), run_time=0.2 * T)
        self.play(GrowArrow(ax1), GrowArrow(ax2), FadeIn(ax1l), FadeIn(ax2l), run_time=0.2 * T)
        only = tex("with the skin as the only layer", 30, DIM).move_to(p(0, 2.55))
        self.play(GrowFromPoint(work, O), FadeIn(wl), FadeIn(only), run_time=0.3 * T)
        self.play(FadeIn(lr), FadeIn(wr), run_time=0.2 * T)

        self.at("c05.classic")
        cl = tex("the classical trade-off", 40, HI).move_to(p(0, 3.25))
        self.fit("c05.classic", (1, [Write(cl)]), share=0.6)
        self.hold("c05.classic")
        self.clear()

    # -- bits of progress, credit (Fig. 8) ---------------------------------------------------
    def progress(self):
        q = tex("what does it cost overall?", 40, HI).move_to(p(0, 3.2))
        O = p(-5.4, -2.9)
        sx, sy = 0.95, 0.2
        P = lambda x, y: O + np.array([sx * x, sy * y, 0])  # noqa: E731
        xax = Arrow(O, P(7.6, 0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.03)
        yax = Arrow(O, P(0, 22.3), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        xl = tex("depth in the recursion", 26, DIM).next_to(xax.get_end(), DOWN, buff=0.12).shift(1.2 * LEFT)
        yl = tex(r"bits of progress still open for $v$", 26, DIM).next_to(yax.get_end(), RIGHT, buff=0.15)
        ticks = VGroup()
        for y, s in [(0, "0"), (5, "5"), (10, "10"), (15, "15"), (20, "L = 20")]:
            ticks.add(Line(P(0, y), P(0, y) + 0.08 * LEFT, color=INK, stroke_width=2), math(s, 24, DIM).next_to(P(0, y), LEFT, buff=0.14))
        steps = [(20, 17), (17, 15), (15, 14.6), (14.6, 10), (10, 6), (6, 3), (3, 0)]
        stairs, drops = [], []
        for i, (a, b) in enumerate(steps):
            stairs.append(VMobject(color=INK, stroke_width=5).set_points_as_corners([P(i, a), P(i + 1, a), P(i + 1, b)]))
            drops.append(Polygon(P(i + 1, b), P(i + 1.18, b), P(i + 1.18, a), P(i + 1, a), fill_color=MASS, fill_opacity=0.75, stroke_width=0))
        v = Dot(P(0, 20), radius=0.09, color=HI)
        col = 4.45  # the column of notes on the right
        self.at("c05.cost-q")
        self.fit("c05.cost-q", (1, [Write(q)]), (1, [GrowArrow(xax), GrowArrow(yax), FadeIn(xl), FadeIn(yl), FadeIn(ticks)]), share=0.85)

        self.at("c05.bit")
        a1 = tex(r"a piece with at most half the\\mass of its region: one bit", 28).move_to(p(-0.9, 0.85))
        a1arr = Arrow(a1.get_left() + 0.1 * LEFT, P(1.3, 18.5), buff=0.05, color=DIM, stroke_width=2.5, max_tip_length_to_length_ratio=0.2)
        T = self.left("c05.bit") * 0.9
        self.play(FadeOut(q), run_time=0.2 * T)
        self.play(FadeIn(v, scale=0.5), run_time=0.08 * T)
        for i in range(2):
            self.play(Create(stairs[i]), v.animate.move_to(P(i + 1, steps[i][1])), run_time=0.15 * T)
            self.play(FadeIn(drops[i]), run_time=0.07 * T)
        self.play(FadeIn(a1), GrowArrow(a1arr), run_time=0.2 * T)

        self.at("c05.diam")
        a2 = tex(r"a small drop:\\the diameter shrank,\\not the mass", 26, INK).move_to(P(1.6, 7.4))
        a2arr = Arrow(a2.get_top() + 0.05 * UP, P(2.95, 13.9), buff=0.05, color=DIM, stroke_width=2.5, max_tip_length_to_length_ratio=0.15)
        eighth = math(r"\text{halving it} = \tfrac18 \text{ bit}", 30, HI).next_to(a2, DOWN, buff=0.2)
        self.fit(
            "c05.diam",
            (1.3, [Create(stairs[2]), v.animate.move_to(P(3, 14.6))]),
            (0.7, [FadeIn(drops[2])]),
            (1.5, [FadeIn(a2), GrowArrow(a2arr)]),
            (1.5, [FadeIn(eighth, shift=0.1 * UP)]),
        )

        self.at("c05.lifetime")
        allL = tex(r"at most $L$ in all", 28, MASS).next_to(P(7.2, 1.5), RIGHT, buff=0.3)
        vl = tex(r"one correction: about $V\cdot L$\\units of progress to spend", 30).move_to(p(col, -1.1))
        T = self.left("c05.lifetime") * 0.9
        for i in range(3, 7):
            self.play(Create(stairs[i]), FadeIn(drops[i]), v.animate.move_to(P(i + 1, steps[i][1])), run_time=0.11 * T)
        self.play(FadeIn(allL), run_time=0.16 * T)
        self.play(FadeIn(vl, shift=0.1 * UP), run_time=0.3 * T)

        self.at("c05.credit")
        cr = tex(r"a unit of progress is a \emph{credit}", 30, MASS).move_to(p(col, 2.2))
        cf1 = tex(r"a child of mass $y$, cut from a\\region of mass $M$, earns about", 28).move_to(p(col, 1.05))
        cf2 = math(r"y \log_2 \tfrac{M}{y} \ \text{credits}", 38, MASS).move_to(p(col, 0.0))
        self.fit(
            "c05.credit",
            (2, [FadeIn(cr)]),
            (1.5, [LaggedStart(*[Indicate(d, color=HI, scale_factor=1.3) for d in drops], lag_ratio=0.1)]),
            (1.5, [FadeIn(cf1)]),
            (2, [Write(cf2)]),
        )
        self.hold("c05.credit")
        self.clear()

    # -- the parent pays with the credit of its children (Fig. 19), eq. (currency) ----------
    def accounting(self):
        self.at("c05.pay")
        parent = rect(-5.4, 1.65, 1.0, 2.4, color=INK, fill=CORE_FILL, opacity=1)
        pl = math(r"\text{parent call, mass } M", 32).move_to(parent)
        xs = [(-5.4, -3.7), (-3.35, -2.25), (-1.9, 0.4), (0.75, 1.55)]
        kids = VGroup(*[rect(a, -0.6, b, 0.1, color=INK, fill=CORE_FILL, opacity=0.6) for a, b in xs])
        kl = VGroup(*[math(f"y_{i + 1}", 30).move_to(k) for i, k in enumerate(kids)])
        links = VGroup(*[Arrow(parent.get_bottom() + (k.get_center()[0] - parent.get_center()[0]) * 0.7 * RIGHT, k.get_top(), buff=0.06, color=DIM, stroke_width=2.5, max_tip_length_to_length_ratio=0.12) for k in kids])
        work = tex("work of the call", 30, COST).move_to(p(4.4, 2.0))
        paid = tex(r"paid with the credit\\its children earn", 30, MASS).move_to(p(4.4, -0.25))
        coins = VGroup(*[Dot(k.get_top() + 0.15 * UP, radius=0.08, color=MASS) for k in kids for _ in range(2)])
        for i, c in enumerate(coins):
            c.shift((0.25 if i % 2 else -0.25) * RIGHT)
        T = self.left("c05.pay") * 0.9
        self.play(FadeIn(parent), FadeIn(pl), run_time=0.15 * T)
        self.play(LaggedStart(*[GrowArrow(a) for a in links], lag_ratio=0.1), LaggedStart(*[FadeIn(k) for k in kids], lag_ratio=0.1), FadeIn(kl), run_time=0.25 * T)
        self.play(FadeIn(work), FadeIn(coins, scale=0.5), run_time=0.15 * T)
        self.play(*[c.animate.move_to(parent.get_bottom() + 0.2 * UP + (i - 3.5) * 0.25 * RIGHT) for i, c in enumerate(coins)], FadeIn(paid), run_time=0.3 * T)
        self.play(FadeOut(coins), parent.animate.set_stroke(MASS, width=4), run_time=0.15 * T)

        # skins are counted twice
        self.at("c05.duong")
        skins = VGroup(*[rect(xs[i][1] - 0.1, -0.6, xs[i + 1][0] + 0.1, 0.1, color=SKIN, fill=SKIN, opacity=0.85, stroke=0) for i in range(3)])
        x2 = VGroup(*[math(r"\times 2", 26, SKIN).next_to(sk, DOWN, buff=0.12) for sk in skins])
        twice = tex(r"skins: counted twice", 28, SKIN).move_to(p(-2.0, -1.6))
        du = tex(r"Duong's accounting: light skins\\do not inflate the total", 30, INK).move_to(p(-2.0, -2.7))
        self.fit(
            "c05.duong",
            (1.5, [FadeIn(skins), FadeIn(x2)]),
            (1.2, [FadeIn(twice, shift=0.1 * UP)]),
            (2.5, [Write(du)]),
        )
        self.hold("c05.duong")
        self.clear()

        # the time of one correction
        self.at("c05.currency")
        lhs = math(r"\text{time of one correction} \;=", 40).move_to(p(-3.2, 2.7))
        vl = math(r"O(V L)", 42, MASS)
        times = VGroup(math(r"\times", 40), math(r"\max_{\text{large splits}}", 40)).arrange(RIGHT, buff=0.15)
        num = math(r"\text{work of the call outside its children}", 34, COST)
        den = math(r"\text{credit earned by its children}", 34, MASS)
        line = Line(LEFT, RIGHT, color=INK, stroke_width=2.5).set_width(num.width + 0.2)
        frac = VGroup(num, line, den).arrange(DOWN, buff=0.15)
        VGroup(vl, times, frac).arrange(RIGHT, buff=0.25).move_to(p(0.1, 1.15))
        vl.set_y(line.get_y())
        times.shift((line.get_y() - times[0].get_y()) * UP)
        self.fit(
            "c05.currency",
            (2, [Write(lhs)]),
            (1.5, [FadeIn(vl, shift=0.1 * UP)]),
            (1.5, [FadeIn(times)]),
            (2.2, [Write(num)]),
            (2.2, [Create(line), Write(den)]),
        )

        self.at("c05.large")
        tri = Polygon(p(-1.9, -0.6), p(-4.6, -3.3), p(0.8, -3.3), color=DIM, stroke_width=2.5)
        cut_y = -2.55
        cutl = DashedLine(p(-4.0, cut_y), p(0.2, cut_y), color=HI, stroke_width=2.5)
        low = Polygon(p(-3.85, cut_y), p(-4.6, -3.3), p(0.8, -3.3), p(0.05, cut_y), fill_color=CORE_FILL, fill_opacity=0.8, stroke_width=0)
        big = tex(r"large calls: the maximum is over these", 28).move_to(p(3.3, -1.5))
        small = tex(r"small calls near the bottom:\\paid for separately", 28, DIM).move_to(p(3.3, -2.85))
        hl = SurroundingRectangle(times[1], color=HI, buff=0.08)
        self.fit(
            "c05.large",
            (1.5, [Create(hl)]),
            (1.5, [Create(tri)]),
            (1.5, [FadeIn(big, shift=0.1 * LEFT)]),
            (2, [FadeIn(low), Create(cutl), FadeIn(small, shift=0.1 * LEFT)]),
        )

        self.at("c05.everything")
        box = SurroundingRectangle(frac, color=HI, buff=0.15)
        cpc = tex("the cost per credit", 40, HI).next_to(box, DOWN, buff=0.3)
        self.fit(
            "c05.everything",
            (1, [FadeOut(VGroup(tri, cutl, low, big, small)), ReplacementTransform(hl, box)]),
            (1.3, [Write(cpc)]),
        )
        self.hold("c05.everything")
        self.clear()

    # -- the old cost per credit, and Mikan's -------------------------------------------------
    def old_and_new(self):
        self.at("c05.old")
        head = tex("one merge per cut", 36, DIM).move_to(p(0, 3.3))
        # work: about L rounds over mass M
        wk = math(r"\text{work} \approx L \cdot M", 44, COST).move_to(p(-3.6, 1.9))
        R = rect(1.0, 1.15, 4.6, 2.75, color=COST, fill=COST, opacity=0.15, stroke=2.5)
        Rl = math(r"L \text{ rounds}", 28, COST).next_to(R, LEFT, buff=0.15)
        Rm = math(r"\text{mass } M", 28, COST).next_to(R, DOWN, buff=0.12)
        # credit: a constant times M
        cr = math(r"\text{credit} \approx \text{const} \cdot M", 44, MASS).move_to(p(-3.6, -0.2))
        parts = [0.38, 0.27, 0.35]
        kx, ky = 1.0, -0.2
        kids = VGroup()
        for f in parts:
            kids.add(rect(kx, ky - 0.25, kx + 3.6 * f, ky + 0.25, color=MASS, fill=MASS, opacity=0.3, stroke=2))
            kx += 3.6 * f
        kidl = tex(r"each child: at most $7/8$ of the mass,\\or at most half the diameter", 26, DIM).next_to(kids, DOWN, buff=0.2)
        self.fit(
            "c05.old",
            (1.5, [FadeIn(head)]),
            (2.2, [Write(wk)]),
            (2.2, [GrowFromEdge(R, LEFT), FadeIn(Rl), FadeIn(Rm)]),
            (2.5, [Write(cr)]),
            (2.0, [LaggedStart(*[FadeIn(k) for k in kids], lag_ratio=0.2)]),
            (2.5, [FadeIn(kidl, shift=0.1 * UP)]),
        )

        self.at("c05.old2")
        cpc = math(r"\text{cost per credit} \approx \frac{L \cdot M}{\text{const} \cdot M} \approx L", 40).move_to(p(0, -2.15))
        corr = math(r"\text{one correction} \approx V L \cdot L = V L^2 \approx m \log^2 n", 36, COST).move_to(p(0, -3.25))
        self.fit("c05.old2", (2, [Write(cpc)]), (2.3, [Write(corr)]))
        self.hold("c05.old2")

        self.at("c05.mikan")
        m = mikan(0.55).move_to(p(-4.6, -0.6))
        oldc = math(r"\text{one merge per cut:}\ \ \text{cost per credit} \approx L", 36, DIM).move_to(p(0, 1.6))
        new = math(r"\text{Mikan:}\ \ \text{cost per credit} \approx \sqrt{L / \log L}", 50, PEEL).move_to(p(0.8, -0.6))
        self.fit(
            "c05.mikan",
            (1.5, [FadeOut(VGroup(head, wk, R, Rl, Rm, cr, kids, kidl, corr)), ReplacementTransform(cpc, oldc)]),
            (1.2, [FadeIn(m, shift=0.3 * UP)]),
            (2.5, [Write(new)]),
        )

        self.at("c05.end")
        self.fit(
            "c05.end",
            (1, [FadeOut(oldc), new.animate.move_to(p(0, 2.2))]),
            (1.6, lambda: [m.animate.move_to(p(0, -0.6)).scale(1.6)]),
            (1, lambda: [m.animate.shift(0.3 * UP)]),
            (1, lambda: [m.animate.shift(0.3 * DOWN)]),
        )
        self.hold("c05.end")
