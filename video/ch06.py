"""Chapter 6: one cut with a thin skin and a thick peel, the two steps of the merge,
work as area, two covers, cut trees with peels, the chain of merges
(Figs. 2, 9, 10, 20, 21)."""

from common import *  # noqa: F403


def rect(x0, y0, x1, y1, color=INK, fill=None, opacity=1.0, stroke=2):
    """A rectangle given by its corners."""
    r = Rectangle(width=x1 - x0, height=y1 - y0, stroke_color=color, stroke_width=stroke)
    if fill is not None:
        r.set_fill(fill, opacity)
    return r.move_to([(x0 + x1) / 2, (y0 + y1) / 2, 0])


def p(x, y):
    return np.array([x, y, 0.0])


OUT_FILL = "#23262c"  # the rest / the outside / the high side: plain, darker than a core


class Ch06(NarratedScene):
    chapter = "06"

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
        self.fruit()
        self.one_cut()
        self.step_one()
        self.step_two()
        self.areas()
        self.covers()
        self.tree()
        self.chain()
        self.finish()

    # -- the fruit becomes the picture of a cut (Fig. 2) -------------------------------------
    def fruit(self):
        c = p(-3.4, -0.3)
        self.c = c
        act = tex(r"Act II $\cdot$ One cut", 30, DIM).to_corner(UL, buff=0.4)
        flesh = VGroup(*[Sector(radius=1.55, angle=TAU / 10 - 0.03, start_angle=i * TAU / 10, fill_color="#f7b35a", fill_opacity=1, stroke_width=0) for i in range(10)]).move_to(c)
        skin = Annulus(inner_radius=1.55, outer_radius=1.66, fill_color=SKIN, fill_opacity=1, stroke_width=0).move_to(c)
        peel = Annulus(inner_radius=1.88, outer_radius=2.4, fill_color=PEEL, fill_opacity=1, stroke_width=0).move_to(c)
        a_skin = VGroup(Arrow(p(0.9, 0.55), c + p(1.62, 0.3), color=SKIN, buff=0.05, stroke_width=3), tex("thin skin", 34, SKIN).move_to(p(1.9, 0.6)))
        a_peel = VGroup(Arrow(p(0.9, -1.15), c + p(2.13, -0.95), color=PEEL, buff=0.05, stroke_width=3), tex("thick, loose peel", 34, PEEL).move_to(p(2.6, -1.15)))
        self.at("c06.fruit")
        self.fit(
            "c06.fruit",
            (1, [FadeIn(act), FadeIn(peel, scale=1.1)]),
            (1, [FadeIn(skin), FadeIn(flesh)]),
            (1, [FadeIn(a_skin)]),
            (1, [FadeIn(a_peel)]),
        )

        # two layers around one cut
        self.at("c06.two")
        core = Circle(radius=1.3, fill_color=CORE_FILL, fill_opacity=1, stroke_width=0).move_to(c)
        band = Annulus(inner_radius=0.65, outer_radius=1.95, fill_color=PEEL, fill_opacity=0.5, stroke_width=0).move_to(c)
        edges = VGroup(Circle(radius=0.65, color=PEEL_SOFT, stroke_width=1.5).move_to(c), Circle(radius=1.95, color=PEEL_SOFT, stroke_width=1.5).move_to(c))
        cut = Circle(radius=1.3, color=INK, stroke_width=5).move_to(c)
        skin_d = DashedVMobject(Circle(radius=1.42, color=SKIN, stroke_width=2.5).move_to(c), num_dashes=40)
        words = tex(r"two layers around the same cut,\\with two different jobs", 34, HI).move_to(p(3.3, 2.5))
        self.bring_to_front(peel)
        self.fit(
            "c06.two",
            (1, [FadeOut(a_skin), FadeOut(a_peel)]),
            (2.5, [ReplacementTransform(flesh, core), ReplacementTransform(skin, skin_d), ReplacementTransform(peel, band), FadeIn(edges)]),
            (1.2, [Create(cut)]),
            (2, [Write(words)]),
        )
        self.act, self.words = act, words
        self.pic = VGroup(core, band, edges, cut, skin_d)
        self.core, self.band, self.cut, self.skin_d, self.edges = core, band, cut, skin_d, edges
        self.hold("c06.two")

    def one_cut(self):
        c = self.c
        self.at("c06.skin")
        region = RoundedRectangle(width=6.2, height=4.7, corner_radius=0.35, color=INK, stroke_width=2.5).move_to(c)
        S = math("S", 34).move_to(c + p(2.75, 2.0))
        x0 = 0.55
        sw1 = Line(p(x0, 1.3), p(x0 + 0.6, 1.3), color=INK, stroke_width=5)
        r1 = tex(r"the cut: the core (gray) is inside", 28).next_to(sw1, RIGHT, buff=0.25)
        sw2 = DashedLine(p(x0, 0.45), p(x0 + 0.6, 0.45), color=SKIN, stroke_width=2.5, dash_length=0.08)
        r2 = tex(r"the skin: one shell thick", 28, SKIN).next_to(sw2, RIGHT, buff=0.25)
        r2b = tex(r"the only overlap the recursion sees", 26, DIM).next_to(r2, DOWN, buff=0.12, aligned_edge=LEFT)
        self.fit(
            "c06.skin",
            (1.5, [FadeOut(self.words), Create(region), FadeIn(S)]),
            (1.2, [Create(sw1), FadeIn(r1)]),
            (1.5, [Create(sw2), FadeIn(r2), Indicate(self.skin_d, color=WHITE, scale_factor=1.04)]),
            (1.5, [FadeIn(r2b, shift=0.1 * UP)]),
        )

        self.at("c06.peel")
        sw3 = rect(x0, -1.25, x0 + 0.6, -0.9, color=PEEL, fill=PEEL, opacity=0.5, stroke=0)
        r3 = tex(r"the peel: $\gamma$ shells to both sides", 28, PEEL).next_to(sw3, RIGHT, buff=0.25)
        d = np.array([np.cos(-0.6), np.sin(-0.6), 0])
        n_ = np.array([-d[1], d[0], 0])
        g_in = Arrow(c + 1.3 * d, c + 0.65 * d, buff=0, color=HI, stroke_width=4, max_tip_length_to_length_ratio=0.3)
        g_out = Arrow(c + 1.3 * d, c + 1.95 * d, buff=0, color=HI, stroke_width=4, max_tip_length_to_length_ratio=0.3)
        l_in = math(r"\gamma", 32, HI).move_to(c + 0.97 * d - 0.25 * n_)
        l_out = math(r"\gamma", 32, HI).move_to(c + 1.62 * d - 0.25 * n_)
        self.fit(
            "c06.peel",
            (1.5, [Indicate(self.band, color=PEEL, scale_factor=1.03)]),
            (1.5, [GrowArrow(g_in), GrowArrow(g_out), FadeIn(l_in), FadeIn(l_out)]),
            (2, [FadeIn(sw3), FadeIn(r3)]),
        )

        self.at("c06.notrec")
        r3b = tex(r"never given to the recursion", 26, DIM).next_to(r3, DOWN, buff=0.12, aligned_edge=LEFT)
        r4 = tex(r"used only by the merge, in two steps", 30, HI).move_to(p(3.4, -2.25))
        self.fit("c06.notrec", (1.5, [FadeIn(r3b, shift=0.1 * UP)]), (2, [Write(r4)]))
        self.hold("c06.notrec")
        self.legend = VGroup(sw1, r1, sw2, r2, r2b, sw3, r3, r3b, r4, g_in, g_out, l_in, l_out)
        self.region, self.S = region, S

    # -- step 1: the peel priced by a merge of the pad and the rest, restricted ---------------
    def step_one(self):
        X = lambda r: -6.0 + 0.78 * r  # noqa: E731
        self.X = X
        ya, yb, yc, h = 0.5, -0.25, -1.0, 0.5
        self.rows = (ya, yb, yc, h)
        thumb = VGroup(self.region, self.pic)
        self.at("c06.step1")
        head = tex(r"Step 1: price the peels", 36, PEEL).move_to(p(-3.6, 3.15), aligned_edge=LEFT)
        axis = Line(p(X(0), -2.6), p(X(10), -2.6), color=INK, stroke_width=2.5)
        ticks = VGroup(*[Line(p(X(0.4 * i), -2.68), p(X(0.4 * i), -2.52), color=DIM, stroke_width=1.5) for i in range(26)])
        lc = tex("center", 26, DIM).next_to(p(X(0), -2.6), DOWN, buff=0.15)
        lcut = tex("cut", 26, HI).next_to(p(X(5), -2.6), DOWN, buff=0.15)
        lr = tex(r"distance from the center $\to$", 26, DIM).next_to(p(X(10), -2.6), DOWN, buff=0.15).shift(1.3 * LEFT)
        lit = rect(X(3), -2.6, X(7), 0.95, color=PEEL, fill=PEEL, opacity=0.13, stroke=0)
        self.fit(
            "c06.step1",
            (1, [FadeOut(self.legend), FadeOut(self.act), FadeOut(self.S), thumb.animate.scale(0.42).move_to(p(-5.3, 2.55))]),
            (1, lambda: [Write(head), Create(axis), FadeIn(ticks), FadeIn(lc), FadeIn(lcut), FadeIn(lr), FadeIn(lit), self.core.animate.set_fill(opacity=0.35), self.cut.animate.set_stroke(opacity=0.35)]),
        )
        self.head, self.axis_parts, self.lit, self.thumb = head, VGroup(axis, ticks, lc, lcut, lr), lit, thumb

        self.at("c06.step1b")
        cap = tex(r"the recursion gave prices on the pad and on the rest", 28, PRICE).move_to(p(-3.6, 2.45), aligned_edge=LEFT)
        pad = rect(X(0), ya - h / 2, X(5.4), ya + h / 2, color=PRICE, fill=CORE_FILL, opacity=1)
        rest = rect(X(5), yb - h / 2, X(10), yb + h / 2, color=PRICE, fill=OUT_FILL, opacity=1)
        padl = tex("pad", 28).move_to(pad)
        restl = tex("rest", 28).move_to(rest)
        pad2 = rect(X(3), ya - h / 2, X(5.4), ya + h / 2, color=PRICE, fill=CORE_FILL, opacity=1)
        rest2 = rect(X(5), yb - h / 2, X(7), yb + h / 2, color=PRICE, fill=OUT_FILL, opacity=1)
        self.fit(
            "c06.step1b",
            (1.5, [FadeIn(cap)]),
            (1.5, [GrowFromEdge(pad, LEFT), FadeIn(padl), GrowFromEdge(rest, RIGHT), FadeIn(restl)]),
            (0.5, None),
            (2, [Transform(pad, pad2), Transform(rest, rest2), padl.animate.move_to(pad2), restl.animate.move_to(rest2)]),
        )

        self.at("c06.step1c")
        ov = rect(X(5), yb - h / 2 - 0.05, X(5.4), ya + h / 2 + 0.05, color=SKIN, fill=SKIN, opacity=0.75, stroke=0)
        ovl = tex("overlap: the thin skin", 26, SKIN).move_to(p(X(5.2), 1.2))
        asb = tex("merge as before", 30).move_to(p(1.0, 0.12))
        self.fit(
            "c06.step1c",
            (1.5, [FadeIn(ov), FadeIn(ovl)]),
            (1, None),
            (1.5, [Write(asb)]),
        )

        # many rounds, one per shell, each over the peel only: a tall thin rectangle
        self.at("c06.step1d")
        s = 0.75
        W0 = p(2.95, -2.95)
        plot, ya_, xa_, thin, wide = self.work_plot()
        plot.scale(s, about_point=ORIGIN).shift(W0)
        rl = tex("rounds", 24, DIM).next_to(ya_.get_end(), UP, buff=0.08)
        ml = tex("mass", 24, DIM).next_to(xa_.get_end(), DOWN, buff=0.1)
        s1 = tex("step 1", 26, PEEL).next_to(thin, RIGHT, buff=0.15).align_to(thin, UP)
        shells = [t for t in ticks if X(3) - 1e-6 <= t.get_x() <= X(7) + 1e-6]
        self.fit(
            "c06.step1d",
            (1.5, [LaggedStart(*[Indicate(t, color=HI, scale_factor=2.2) for t in shells], lag_ratio=0.25)]),
            (1, [Create(xa_), Create(ya_), FadeIn(rl), FadeIn(ml)]),
            (1.5, [GrowFromEdge(thin, DOWN), FadeIn(s1)]),
        )
        self.hold("c06.step1d")
        self.plot, self.thin, self.wide, self.plot_labels = plot, thin, wide, VGroup(rl, ml, s1)
        self.step1 = VGroup(pad, rest, padl, restl, ov, ovl, asb)
        self.cap = cap

    def work_plot(self):
        """Fig. 10, right: axes and the two rectangles of the merge with a peel, in units."""
        ya_ = Arrow(ORIGIN, p(0, 4.9), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        xa_ = Arrow(ORIGIN, p(4.9, 0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        wide = rect(0, 0, 3.8, 0.5, color=INK, fill=CORE_FILL, opacity=1)
        thin = rect(0, 0, 0.42, 4.4, color=INK, fill=PEEL, opacity=0.6)
        return VGroup(ya_, xa_, wide, thin), ya_, xa_, thin, wide

    # -- step 2: core, peel, outside --------------------------------------------------------------
    def step_two(self):
        X = self.X
        ya, yb, yc, h = self.rows
        self.at("c06.step2")
        head2 = tex(r"Step 2: merge the whole region", 36, PEEL).move_to(self.head, aligned_edge=LEFT)
        cap2 = tex(r"three pieces, in this order:", 28).move_to(self.cap, aligned_edge=LEFT)
        core = rect(X(0), ya - h / 2, X(5), ya + h / 2, color=INK, fill=CORE_FILL, opacity=1)
        peel = rect(X(3), yb - h / 2, X(7), yb + h / 2, color=PEEL, fill=PEEL, opacity=0.55)
        outside = rect(X(5), yc - h / 2, X(10), yc + h / 2, color=DIM, fill=OUT_FILL, opacity=1)
        cl, pl, ol = tex("core", 28).move_to(core), tex("peel", 28).move_to(p(X(4), yb)), tex("outside", 28).move_to(outside)
        nums = VGroup(*[math(str(i + 1), 30, HI).move_to(p(-6.4, y)) for i, y in enumerate((ya, yb, yc))])
        old = self.step1
        self.fit(
            "c06.step2",
            (1.5, [Transform(self.head, head2), Transform(self.cap, cap2), FadeOut(VGroup(old[4], old[5], old[6]))]),
            (2, [ReplacementTransform(VGroup(old[0], old[1]), peel), ReplacementTransform(VGroup(old[2], old[3]), pl)]),
            (2, [GrowFromEdge(core, LEFT), FadeIn(cl), GrowFromEdge(outside, RIGHT), FadeIn(ol)]),
            (1.5, [LaggedStart(*[FadeIn(n, scale=0.5) for n in nums], lag_ratio=0.3)]),
        )

        self.at("c06.step2b")
        t1 = tex("prices: recursion", 24, PRICE).next_to(core, RIGHT, buff=0.15)
        t2 = tex("prices: step 1", 24, PRICE).next_to(peel, RIGHT, buff=0.15)
        t3 = tex("prices: recursion", 24, PRICE).next_to(outside, LEFT, buff=0.15)
        self.fit(
            "c06.step2b",
            (1.5, [FadeIn(t1, shift=0.1 * LEFT), FadeIn(t3, shift=0.1 * RIGHT)]),
            (1, [Indicate(core, color=PRICE, scale_factor=1.03), Indicate(outside, color=PRICE, scale_factor=1.03)]),
            (1.5, [FadeIn(t2, shift=0.1 * LEFT), Indicate(peel, color=PRICE, scale_factor=1.03)]),
        )

        self.at("c06.step2c")
        cutl = DashedLine(p(X(5), -2.6), p(X(5), ya + h / 2 + 0.2), color=HI, stroke_width=3)
        cap3 = tex(r"core and outside: no overlap; the peel overlaps both", 28).move_to(self.cap, aligned_edge=LEFT)
        o1 = rect(X(3), ya - h / 2, X(5), ya + h / 2, color=PEEL, fill=PEEL, opacity=0.35, stroke=0)
        o2 = rect(X(5), yc - h / 2, X(7), yc + h / 2, color=PEEL, fill=PEEL, opacity=0.35, stroke=0)
        self.fit(
            "c06.step2c",
            (1, [FadeOut(VGroup(t1, t2, t3)), Create(cutl), Transform(self.cap, cap3)]),
            (1.2, [Indicate(core, color=HI, scale_factor=1.0), Indicate(outside, color=HI, scale_factor=1.0)]),
            (1.5, [FadeIn(o1), FadeIn(o2)]),
        )

        # a forced step up climbs half the peel
        self.at("c06.climb")
        ay = -1.8
        A = Arrow(p(X(3), ay), p(X(5), ay), buff=0.02, color=NEG, stroke_width=5, max_tip_length_to_length_ratio=0.15)
        B = Arrow(p(X(5), ay), p(X(7), ay), buff=0.02, color=NEG, stroke_width=5, max_tip_length_to_length_ratio=0.15)
        cap4 = tex(r"forced up: from the inner edge to the cut, or from the cut to the outer edge", 26, NEG).move_to(self.cap, aligned_edge=LEFT)
        e_in = Dot(p(X(3), ay), radius=0.07, color=NEG)
        self.fit(
            "c06.climb",
            (1.5, [Transform(self.cap, cap4)]),
            (2, [FadeIn(e_in), GrowArrow(A), Indicate(o1, color=NEG, scale_factor=1.0)]),
            (1, None),
            (2, [GrowArrow(B), Indicate(o2, color=NEG, scale_factor=1.0)]),
        )

        self.at("c06.half")
        g1 = math(r"\gamma \text{ shells}", 28, HI).next_to(A, DOWN, buff=0.12)
        g2 = math(r"\gamma \text{ shells}", 28, HI).next_to(B, DOWN, buff=0.12)
        cap5 = tex(r"either way: half the peel, $\gamma$ shells at once", 28, HI).move_to(self.cap, aligned_edge=LEFT)
        self.fit("c06.half", (1, [FadeIn(g1), FadeIn(g2)]), (1.2, [Transform(self.cap, cap5)]))

        self.at("c06.fewer")
        s2 = tex("step 2", 26).next_to(self.wide, UP, buff=0.1).align_to(self.wide, RIGHT)
        cap6 = tex(r"so: about one round per $\gamma$ shells", 30, HI).move_to(self.cap, aligned_edge=LEFT)
        self.fit("c06.fewer", (1.2, [GrowFromEdge(self.wide, LEFT), FadeIn(s2)]), (1.2, [Transform(self.cap, cap6)]))
        self.plot_labels.add(s2)
        self.hold("c06.fewer")
        self.step2 = VGroup(core, peel, outside, cl, pl, ol, nums, cutl, o1, o2, A, B, e_in, g1, g2)

    # -- work as area (Fig. 10) -----------------------------------------------------------------------
    def areas(self):
        OL, OR = p(-5.0, -2.4), p(1.8, -2.4)
        self.at("c06.area")
        W0 = p(2.95, -2.95)
        top = tex(r"work = rounds $\times$ mass scanned per round", 34).move_to(p(0, 3.25))
        old = VGroup(self.step2, self.head, self.cap, self.thumb, self.axis_parts, self.lit, self.plot_labels)
        # the left plot: one merge with the skin only
        lp, lya, lxa, _, _ = self.work_plot()
        big = rect(0, 0, 3.8, 4.4, color=INK, fill=CORE_FILL, opacity=1)
        left = VGroup(lya, lxa, big).shift(OL)
        bigl = tex("one merge", 30).move_to(big)
        lab = VGroup(
            tex("rounds", 26, DIM).next_to(lya.get_end(), UP, buff=0.08),
            tex(r"one per\\shell", 24, DIM).next_to(OL + p(0, 4.4), LEFT, buff=0.12),
            tex("whole region", 24, DIM).next_to(OL + p(3.8, 0), DOWN, buff=0.12),
            tex("skin only", 30).move_to(OL + p(1.9, -0.95)),
        )
        self.fit(
            "c06.area",
            (1.2, [FadeOut(old), self.plot.animate.scale(1 / 0.75, about_point=W0).shift(OR - W0)]),
            (1.5, [Write(top)]),
            (2, [Create(lya), Create(lxa), FadeIn(lab[0])]),
            (2, [GrowFromPoint(big, OL), FadeIn(bigl), FadeIn(lab[1]), FadeIn(lab[2]), FadeIn(lab[3])]),
        )

        self.at("c06.trade")
        rlab = VGroup(
            tex("rounds", 26, DIM).next_to(self.plot[0].get_end(), UP, buff=0.08),
            tex(r"one per\\shell", 24, DIM).next_to(OR + p(0, 4.4), LEFT, buff=0.12),
            tex(r"one per\\$\gamma$ shells", 24, DIM).next_to(OR + p(0, 0.5), LEFT, buff=0.12),
            tex("whole region", 24, DIM).next_to(OR + p(3.8, 0), DOWN, buff=0.12),
            tex("peels", 24, PEEL).next_to(OR + p(0.21, 0), DOWN, buff=0.12),
            tex("skin and peel", 30).move_to(OR + p(1.9, -0.95)),
        )
        n1 = tex(r"step 1: many rounds,\\on the peels only", 26, PEEL).next_to(OR + p(0.55, 3.6), RIGHT, buff=0)
        n2 = tex(r"step 2: few rounds,\\on everything", 26).move_to(OR + p(2.6, 1.6))
        n2a = Arrow(n2.get_bottom(), OR + p(2.6, 0.55), buff=0.05, color=DIM, stroke_width=2.5, max_tip_length_to_length_ratio=0.2)
        self.fit(
            "c06.trade",
            (1, [FadeIn(rlab)]),
            (1.5, [Indicate(self.thin, color=PEEL, scale_factor=1.05), FadeIn(n1)]),
            (1.5, [Indicate(self.wide, color=HI, scale_factor=1.05), FadeIn(n2), GrowArrow(n2a)]),
        )

        self.at("c06.depends")
        q = tex(r"how light can the peel be?", 32, HI).move_to(p(4.1, -3.35))
        nxt = tex(r"(next chapter)", 26, DIM).next_to(q, LEFT, buff=0.25)
        self.fit(
            "c06.depends",
            (1, [FadeOut(rlab[5]), rlab[4].animate.set_color(HI), self.thin.animate.set_stroke(HI, width=4)]),
            (1.5, [Write(q)]),
            (1, [FadeIn(nxt)]),
        )
        self.hold("c06.depends")
        self.clear()

    # -- the two covers of one cut (Fig. 20) -------------------------------------------------------------
    def covers(self):
        LX = lambda h: -6.4 + 0.92 * h  # noqa: E731
        RX = lambda h: 0.7 + 0.92 * h  # noqa: E731
        self.at("c06.covers")
        t1 = tex(r"padded cover (for the recursion)", 28).move_to(p(-3.55, 2.35))
        t2 = tex(r"partition with a peel (for the merge)", 28).move_to(p(3.55, 2.35))
        q1c = rect(LX(0), 0.9, LX(2.3), 1.7, color=INK, fill=CORE_FILL, opacity=1)
        q1s = rect(LX(2.3), 0.9, LX(2.75), 1.7, color=INK, fill=SKIN, opacity=0.8)
        q2s = rect(LX(2.3), -0.3, LX(2.75), 0.5, color=INK, fill=SKIN, opacity=0.8)
        q2r = rect(LX(2.75), -0.3, LX(6.2), 0.5, color=INK, fill=OUT_FILL, opacity=1)
        padb = Brace(VGroup(q1c, q1s), UP, buff=0.08, color=DIM)
        padl = tex("the pad", 26, DIM).next_to(padb, UP, buff=0.06)
        left = VGroup(q1c, q1s, q2s, q2r, tex("core", 28).move_to(q1c), tex("rest", 28).move_to(q2r))
        lo = rect(RX(0), 1.35, RX(2.3), 1.85, color=INK, fill=CORE_FILL, opacity=1)
        pe = rect(RX(1.45), 0.6, RX(3.15), 1.1, color=PEEL, fill=PEEL, opacity=0.55)
        hi_ = rect(RX(2.3), -0.55, RX(6.2), -0.05, color=INK, fill=OUT_FILL, opacity=1)
        th = DashedLine(p(RX(2.3), -0.8), p(RX(2.3), 2.1), color=HI, stroke_width=2.5)
        thl = math(r"\theta", 30, HI).next_to(th, UP, buff=0.06)
        e1 = DoubleArrow(p(RX(1.45), 0.38), p(RX(2.3), 0.38), buff=0, color=INK, stroke_width=2, tip_length=0.12, max_tip_length_to_length_ratio=0.3)
        e2 = DoubleArrow(p(RX(2.3), 0.38), p(RX(3.15), 0.38), buff=0, color=INK, stroke_width=2, tip_length=0.12, max_tip_length_to_length_ratio=0.3)
        el = VGroup(math(r"\eta", 26).next_to(e1, DOWN, buff=0.03), math(r"\eta", 26).next_to(e2, DOWN, buff=0.03))
        right = VGroup(lo, pe, hi_, tex("low side", 26).move_to(lo), tex("peel", 26).move_to(p(RX(1.87), 0.85)), tex("high side", 26).move_to(hi_))
        div = DashedLine(p(0, 2.6), p(0, -3.3), color=FAINT, stroke_width=2)
        VGroup(left, padb, padl, right, th, thl, e1, e2, el).shift(0.45 * DOWN)
        self.fit(
            "c06.covers",
            (1, [FadeIn(t1), FadeIn(t2), Create(div)]),
            (1.5, [FadeIn(left), GrowFromCenter(padb), FadeIn(padl)]),
            (1.5, [FadeIn(right), Create(th), FadeIn(thl), FadeIn(e1), FadeIn(e2), FadeIn(el)]),
        )

        self.at("c06.covers2")
        sb = Brace(q2s, DOWN, buff=0.08, color=SKIN)
        sbl = tex(r"thin: solved twice", 26, SKIN).next_to(sb, DOWN, buff=0.08)
        n1 = tex(r"overlaps as little as possible", 28).move_to(p(-3.55, -1.85))
        n2 = tex(r"overlaps more: a merge only scans", 28, PEEL).move_to(p(3.55, -1.85))
        n3 = tex(r"order: low side, peel, high side", 26, DIM).move_to(p(3.55, -2.5))
        self.fit(
            "c06.covers2",
            (1.5, [Indicate(left, color=HI, scale_factor=1.02)]),
            (1.5, [GrowFromCenter(sb), FadeIn(sbl)]),
            (1.5, [FadeIn(n1, shift=0.1 * UP)]),
            (1.5, [Indicate(right, color=HI, scale_factor=1.02)]),
            (2, [FadeIn(n2, shift=0.1 * UP), FadeIn(n3)]),
        )
        self.hold("c06.covers2")
        self.clear()

    # -- a tree of cuts, the peeled cover, the lemma ----------------------------------------------------
    def tree(self):
        def node(at):
            g = VGroup(
                Circle(radius=0.25, fill_color=CORE_FILL, fill_opacity=1, stroke_width=0),
                Annulus(inner_radius=0.13, outer_radius=0.38, fill_color=PEEL, fill_opacity=0.55, stroke_width=0),
                Circle(radius=0.25, color=INK, stroke_width=2.5),
            )
            return g.move_to(at)

        R, A, B = p(-2.95, 2.3), p(-4.65, 0.8), p(-1.25, 0.8)
        leaves = [p(-5.45, -0.7), p(-3.85, -0.7), p(-2.05, -0.7), p(-0.45, -0.7)]
        nodes = VGroup(node(R), node(A), node(B))
        labs = VGroup(*[math(s, 28).next_to(n, RIGHT, buff=0.15) for s, n in zip([r"h_1, \theta_1", r"h_2, \theta_2", r"h_3, \theta_3"], nodes)])
        lv = VGroup()
        for i, at in enumerate(leaves):
            sq = RoundedRectangle(width=0.6, height=0.6, corner_radius=0.08, fill_color=CORE_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2).move_to(at)
            lv.add(VGroup(sq, math(str(i + 1), 26).move_to(at)))
        ends = [(R, A), (R, B), (A, leaves[0]), (A, leaves[1]), (B, leaves[2]), (B, leaves[3])]
        lines = VGroup(*[Line(a, b, color=DIM, stroke_width=2.5, buff=0.4 if b is A or b is B else 0.0) for a, b in ends])
        for ln, (a, b) in zip(lines, ends):
            ln.put_start_and_end_on(a + 0.4 * normalize(b - a), b - (0.45 if (b is A or b is B) else 0.35) * normalize(b - a))
        lowl = tex("low", 24, DIM).move_to((R + A) / 2 + p(-0.35, 0.15))
        highl = tex("high", 24, DIM).move_to((R + B) / 2 + p(0.4, 0.15))
        self.at("c06.tree")
        self.fit(
            "c06.tree",
            (1, [FadeIn(nodes[0], scale=0.6)]),
            (1.5, [Create(lines), FadeIn(nodes[1:]), LaggedStart(*[FadeIn(l_) for l_ in lv], lag_ratio=0.15)]),
        )

        self.at("c06.height")
        f1 = math(r"h(v) - h(u) \;\le\; c^{+}(u, v)", 40).move_to(p(3.7, 2.2))
        f1b = tex(r"along every edge $(u, v)$", 26, DIM).next_to(f1, DOWN, buff=0.15)
        f2 = math(r"\text{low side: } h \le \theta \qquad \text{high side: } h > \theta", 34).move_to(p(3.7, 0.75))
        self.fit(
            "c06.height",
            (1.5, [FadeIn(labs)]),
            (2.5, [Write(f1)]),
            (1.2, [FadeIn(f1b)]),
            (2.5, [Write(f2), FadeIn(lowl), FadeIn(highl)]),
        )

        # the peeled cover: low side, peel, high side at every cut
        self.at("c06.list")
        order = ["1", "A", "2", "R", "3", "B", "4"]
        items, xs = VGroup(), []
        x = -6.1
        for o in order:
            w = 0.62 if o.isdigit() else 0.5
            xs.append(x + w / 2)
            if o.isdigit():
                it = VGroup(RoundedRectangle(width=w, height=0.6, corner_radius=0.08, fill_color=CORE_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2), math(o, 26))
            else:
                it = VGroup(Rectangle(width=w, height=0.6, fill_color=PEEL, fill_opacity=0.6, stroke_color=PEEL, stroke_width=2))
            items.add(it.move_to(p(x + w / 2, -2.1)))
            x += w + 0.22
        src = {"1": lv[0], "2": lv[1], "3": lv[2], "4": lv[3], "R": nodes[0][1], "A": nodes[1][1], "B": nodes[2][1]}
        lcap = tex(r"at every cut: low side, then the peel, then high side", 26, DIM).move_to(p(-3.0, -2.95))
        self.fit(
            "c06.list",
            (3, [LaggedStart(*[TransformFromCopy(src[o], items[i]) for i, o in enumerate(order)], lag_ratio=0.15)]),
            (1.5, [FadeIn(lcap)]),
        )

        self.at("c06.lemma")
        walk = CurvedArrow(items[2].get_top() + 0.05 * UP, items[4].get_top() + 0.05 * UP, angle=-1.2, color=NEG, stroke_width=4, tip_length=0.16)
        wl = math(r"\ge \eta", 28, NEG).next_to(walk, UP, buff=0.05)
        lem = math(r"\text{crossing cost} \;\ge\; \eta + 1", 44, HI).move_to(p(3.7, -0.75))
        lemb = tex(r"$\eta$: the half-width of the peels", 26, DIM).next_to(lem, DOWN, buff=0.18)
        anyt = tex(r"whatever the shape or depth of the tree", 26, DIM).next_to(lemb, DOWN, buff=0.18)
        self.fit(
            "c06.lemma",
            (2, [Create(walk)]),
            (1.5, [Indicate(items[3], color=NEG, scale_factor=1.15), FadeIn(wl)]),
            (2.5, [Write(lem)]),
            (1.5, [FadeIn(lemb)]),
            (1.5, [FadeIn(anyt)]),
        )

        self.at("c06.lemma2")
        depth = BraceBetweenPoints(p(-6.0, -0.95), p(-6.0, 2.55), direction=LEFT, color=HI)
        dl = tex("depth", 26, HI).rotate(PI / 2).next_to(depth, LEFT, buff=0.05)
        nod = tex(r"the depth does not enter; it matters in Act III", 26, HI).move_to(anyt, aligned_edge=LEFT)
        self.fit(
            "c06.lemma2",
            (1.5, [GrowFromCenter(depth), FadeIn(dl)]),
            (2, [Transform(anyt, nod)]),
        )
        self.hold("c06.lemma2")
        self.clear()

    # -- a chain of merges (Fig. 21) ---------------------------------------------------------------------
    def chain(self):
        self.at("c06.chain")
        A = RoundedRectangle(width=5.4, height=3.3, corner_radius=0.3, fill_color=OUT_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2.5).move_to(p(-3.65, -0.2))
        U2 = rect(-5.25, -1.45, -2.05, 1.05, color=PEEL, fill=PEEL, opacity=0.35, stroke=2.5)
        U1 = rect(-4.35, -0.95, -2.95, 0.55, color=PEEL, fill=PEEL, opacity=0.85, stroke=2.5)
        Al = math("A", 30).move_to(p(-1.3, 1.1))
        U2l = math("U_2", 30).move_to(p(-2.45, 0.75))
        U1l = math("U_1", 30, BG).move_to(p(-4.0, -0.65))
        cuts = DashedLine(p(-3.65, -2.05), p(-3.65, 1.65), color=HI, stroke_width=2.5)
        cutl = tex("the cuts", 26, HI).next_to(cuts, UP, buff=0.08)
        key = tex(r"$U_1$: narrow peels $\subset$ $U_2$: wide peels $\subset$ $A$", 28).move_to(p(-3.65, -2.7))
        self.fit(
            "c06.chain",
            (1, [FadeIn(A), FadeIn(Al), Create(cuts), FadeIn(cutl)]),
            (1, [FadeIn(U2), FadeIn(U2l)]),
            (1, [FadeIn(U1), FadeIn(U1l)]),
            (1, [FadeIn(key)]),
        )

        self.at("c06.chain2")
        C0 = p(0.8, -2.2)
        ya_ = Arrow(C0, C0 + p(0, 4.2), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        xa_ = Arrow(C0, C0 + p(5.85, 0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        rl = tex("rounds", 26, DIM).next_to(ya_.get_end(), UP, buff=0.08)
        ml = tex("mass", 26, DIM).next_to(xa_.get_end(), DOWN, buff=0.1)
        m2 = rect(C0[0], C0[1], C0[0] + 5.0, C0[1] + 0.36, color=INK, fill=OUT_FILL, opacity=1)
        m1 = rect(C0[0], C0[1], C0[0] + 1.4, C0[1] + 1.3, color=PEEL, fill=PEEL, opacity=0.35)
        m0 = rect(C0[0], C0[1], C0[0] + 0.5, C0[1] + 3.6, color=PEEL, fill=PEEL, opacity=0.85)
        l0 = tex(r"merge 0 on $U_1$", 26).next_to(C0 + p(0.5, 3.4), RIGHT, buff=0.15)
        l1 = tex(r"merge 1 on $U_2$", 26).next_to(C0 + p(1.4, 1.1), RIGHT, buff=0.15)
        l2 = tex(r"merge 2 on $A$", 26).next_to(C0 + p(3.0, 0.36), UP, buff=0.12)
        same = tex(r"fewer rounds on more mass:\\about the same area each", 28, HI).move_to(p(4.6, 0.45))
        self.fit(
            "c06.chain2",
            (1.2, [Create(ya_), Create(xa_), FadeIn(rl), FadeIn(ml)]),
            (1.3, [GrowFromEdge(m0, DOWN), FadeIn(l0), Indicate(U1, color=HI, scale_factor=1.03)]),
            (1.3, [GrowFromEdge(m1, DOWN), FadeIn(l1), Indicate(U2, color=HI, scale_factor=1.02)]),
            (1.3, [GrowFromEdge(m2, LEFT), FadeIn(l2), Indicate(A, color=HI, scale_factor=1.01)]),
            (1.6, [FadeIn(same, shift=0.1 * UP)]),
        )
        self.hold("c06.chain2")
