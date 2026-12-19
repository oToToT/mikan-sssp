"""Chapter 11: how deep a division goes, the balance at sqrt(L/b) (Fig. 14)."""

from common import *  # noqa: F403

ACTS = ["The framework", "One cut", "One division", "One call", "Why it works"]


def icicle(depth: int, x0: float = -6.4, width: float = 4.6, top: float = 2.35, h: float = 0.3, step: float = 0.44) -> VGroup:
    """The levels of a division as rows of the same total width: every level holds the whole mass."""
    rows = VGroup()
    for lvl in range(depth + 1):
        n = 2**lvl
        g = 0.05 if lvl else 0.0
        w = (width - g * (n - 1)) / n
        rows.add(VGroup(*[
            Rectangle(width=w, height=h, stroke_color=CORE, stroke_width=1.5, fill_color=CORE_FILL, fill_opacity=1).move_to([x0 + w / 2 + i * (w + g), top - lvl * step, 0])
            for i in range(n)
        ]))
    return rows


class Ch11(NarratedScene):
    chapter = "11"

    def construct(self):
        self.balance()
        self.bound()
        self.parameters()
        self.catch()
        self.finish()

    # -- the two curves of Fig. 14 ------------------------------------------------
    def balance(self):
        head = tex("How deep should a division go?", 40).to_edge(UP, buff=0.35)
        rows = icicle(4)
        brace = Brace(VGroup(*rows[1:3]), RIGHT, buff=0.12, color=DIM)
        blab = math(r"\tau", 36, HI).next_to(brace, RIGHT, buff=0.1)
        slot = [-0.85, -1.55, -2.25, -2.95]
        self.at("c11.q")
        T = self.left("c11.q")
        self.play(Write(head), FadeIn(rows[0]), run_time=0.45 * T)
        self.play(LaggedStart(*[FadeIn(r, shift=0.1 * DOWN) for r in rows[1:3]], lag_ratio=0.4), GrowFromCenter(brace), FadeIn(blab), run_time=0.45 * T)

        # the axes of Fig. 14, empty for now
        ax = Axes(x_range=[0, 10.9, 1], y_range=[0, 4.6, 1], x_length=5.8, y_length=5.0, tips=True,
                  axis_config={"include_ticks": False, "color": INK, "stroke_width": 2, "tip_length": 0.18, "tip_width": 0.15})
        ax.move_to([0.7, -2.95, 0], aligned_edge=DL)
        xl = tex(r"depth $\tau$", 26, DIM).next_to(ax.x_axis.get_end(), DOWN, buff=0.15).shift(0.35 * LEFT)
        yl = tex("cost per credit", 26, DIM).next_to(ax.y_axis.get_end(), RIGHT, buff=0.15)
        merge_c = ax.plot(lambda x: 5.6 / x, x_range=[1.3, 10.4], color=PRICE, stroke_width=5)
        search_c = ax.plot(lambda x: 0.105 * x, x_range=[0.2, 10.4], color=LEAF, stroke_width=5)
        mlab = math(r"\frac{L}{b\tau}", 34, PRICE).next_to(ax.c2p(2.4, 5.6 / 2.4), RIGHT, buff=0.4)
        mtext = tex("the merge", 26, PRICE).next_to(mlab, RIGHT, buff=0.15)
        slab_ = math(r"\tau", 34, LEAF).next_to(ax.c2p(10.4, 1.092), UP, buff=0.3).shift(0.15 * LEFT)
        stext = tex("the searches", 26, LEAF).next_to(slab_, LEFT, buff=0.15)

        # deeper: two more levels, smaller leaves, more credit
        self.at("c11.deeper")
        T = self.left("c11.deeper")
        slab = lambda d, rr: Rectangle(width=4.6, height=0.09 * d, stroke_width=0, fill_color=MASS, fill_opacity=0.85).next_to(rr, DOWN, buff=0.1).align_to(rr, LEFT)
        credit = slab(2, rows[2])
        clab = tex("credit", 26, MASS).next_to(credit, RIGHT, buff=0.15)
        self.play(FadeIn(credit), FadeIn(clab), Create(ax), FadeIn(xl), FadeIn(yl), run_time=0.15 * T)
        for d in (3, 4):
            new_c = slab(d, rows[d])
            nb = Brace(VGroup(*rows[1 : d + 1]), RIGHT, buff=0.12, color=DIM)
            self.play(
                FadeIn(rows[d], shift=0.1 * DOWN),
                Transform(credit, new_c),
                clab.animate.next_to(new_c, RIGHT, buff=0.15),
                Transform(brace, nb),
                blab.animate.next_to(nb, RIGHT, buff=0.1),
                run_time=0.22 * T,
            )
        note1 = tex("deeper: smaller leaves, more credit", 28, MASS).move_to([-4.1, slot[0], 0])
        self.play(FadeIn(note1, shift=0.1 * UP), run_time=0.2 * T)

        # every level costs another round of searches over the same mass
        self.at("c11.butsearch")
        T = self.left("c11.butsearch")
        sweeps = VGroup(*[Rectangle(width=4.6, height=0.36, stroke_width=0, fill_color=LEAF, fill_opacity=0.45).move_to(VGroup(*r)) for r in rows[:4]])
        self.play(LaggedStart(*[GrowFromEdge(s, LEFT) for s in sweeps], lag_ratio=0.6), run_time=0.6 * T)
        note2 = tex("but: one more search at every level", 28, LEAF).move_to([-4.1, slot[1], 0])
        self.play(FadeIn(note2, shift=0.1 * UP), run_time=0.25 * T)

        # the merge: about L/b scans of the region
        self.at("c11.merge")
        T = self.left("c11.merge")
        self.play(FadeOut(sweeps), run_time=0.06 * T)
        frame = SurroundingRectangle(VGroup(*rows[0]), color=PRICE, buff=0.06, stroke_width=3)
        scan = Line([-6.4, 2.6, 0], [-6.4, 2.1, 0], color=PRICE, stroke_width=6)
        note3 = tex(r"merge: about $L/b$ scans of the region", 28, PRICE).move_to([-4.1, slot[2], 0])
        self.play(Create(frame), FadeIn(scan), run_time=0.08 * T)
        for _ in range(3):
            self.play(scan.animate.shift(4.6 * RIGHT), run_time=0.1 * T, rate_func=linear)
            scan.shift(4.6 * LEFT)
        self.play(FadeOut(scan), FadeIn(note3, shift=0.1 * UP), run_time=0.12 * T)
        note4 = tex(r"$b = \tfrac18\log_2 L$, so $\log\log n \approx 8b$", 28, DIM).move_to([-4.1, slot[3], 0])
        self.play(FadeIn(note4, shift=0.1 * UP), run_time=0.15 * T)

        # the merge, per credit
        self.at("c11.leaves")
        T = self.left("c11.leaves")
        lv = tex(r"leaves: $\tau$ credits per unit of mass", 28, MASS).move_to([-4.1, slot[0], 0])
        self.play(Indicate(credit, color=MASS), Transform(note1, lv), run_time=0.25 * T)
        n3 = tex(r"merge: $(L/b)/\tau = L/(b\tau)$ per credit", 28, PRICE).move_to([-4.1, slot[1], 0])
        self.play(Transform(note3, n3), note2.animate.move_to([-4.1, slot[2], 0]), run_time=0.25 * T)
        self.play(Create(merge_c), run_time=0.25 * T)
        self.play(FadeIn(mlab), FadeIn(mtext), run_time=0.15 * T)

        # the searches, per credit
        self.at("c11.search")
        T = self.left("c11.search")
        self.play(LaggedStart(*[FadeIn(s) for s in sweeps], lag_ratio=0.3), run_time=0.2 * T)
        n2 = tex(r"searches: $\tau M / M = \tau$ per credit", 28, LEAF).move_to([-4.1, slot[2], 0])
        self.play(Transform(note2, n2), run_time=0.2 * T)
        self.play(Create(search_c), run_time=0.25 * T)
        aligned = tex(r"a queue step: $O(1)$, by aligned labels", 28, DIM).move_to([-4.1, slot[3], 0])
        self.play(FadeIn(slab_), FadeIn(stext), FadeOut(sweeps), Transform(note4, aligned), run_time=0.2 * T)

        self.at("c11.meet")
        T = self.left("c11.meet")
        x0 = 7.303
        p = ax.c2p(x0, 0.767)
        dot = Dot(p, radius=0.09, color=HI)
        dv = DashedLine(ax.c2p(x0, 0), p, color=HI, stroke_width=2, dash_length=0.06)
        dh = DashedLine(ax.c2p(0, 0.767), p, color=HI, stroke_width=2, dash_length=0.06)
        xv = math(r"\sqrt{L/b}", 28, HI).next_to(ax.c2p(x0, 0), DOWN, buff=0.12)
        yv = math(r"\sqrt{L/b}", 28, HI).next_to(ax.c2p(0, 0.767), LEFT, buff=0.12)
        self.play(Indicate(merge_c, color=PRICE, scale_factor=1.0), Indicate(search_c, color=LEAF, scale_factor=1.0), run_time=0.25 * T)
        self.play(FadeIn(dot, scale=0.4), Create(dv), Create(dh), run_time=0.25 * T)
        self.play(FadeIn(xv), FadeIn(yv), run_time=0.15 * T)
        h2 = math(r"\text{they meet at } \tau \approx \sqrt{L/b}", 40, HI).move_to(head)
        self.play(Transform(head, h2), run_time=0.25 * T)
        self.hold("c11.meet")
        self.clear()

    # -- from the cost per credit to the bound -------------------------------------
    def bound(self):
        self.at("c11.result")
        T = self.left("c11.result")
        per = math(r"\text{cost per credit} \approx \sqrt{L/b}", 44, HI).move_to([0, 2.7, 0])
        self.play(Write(per), run_time=0.25 * T)
        a = math(r"V L", 52, MASS)
        x = math(r"\times", 44)
        b = math(r"\sqrt{L/b}", 52, HI)
        e = math(r"=", 44)
        c = math(r"V L \sqrt{L/b}", 52, COST)
        row = VGroup(a, x, b, e, c).arrange(RIGHT, buff=0.45).move_to([0, 1.1, 0])
        la = tex("credits", 26, MASS).next_to(a, DOWN, buff=0.25)
        lb = tex("per credit", 26, HI).next_to(b, DOWN, buff=0.25)
        lc = tex("one correction", 26, COST).next_to(c, DOWN, buff=0.25)
        self.play(FadeIn(a, shift=0.2 * UP), FadeIn(la), run_time=0.2 * T)
        self.play(FadeIn(x), FadeIn(b, shift=0.2 * UP), FadeIn(lb), run_time=0.2 * T)
        self.play(FadeIn(e), FadeIn(c, shift=0.2 * LEFT), FadeIn(lc), run_time=0.2 * T)

        self.at("c11.translate")
        T = self.left("c11.translate")
        mp = math(r"V \approx m, \qquad L \approx \log n, \qquad 8b \approx \log\log n", 36, DIM).move_to([0, -0.55, 0])
        self.play(FadeIn(mp, shift=0.15 * DOWN), run_time=0.3 * T)
        res = math(r"m \,\log n \,\sqrt{\frac{\log n}{\log\log n}}", 46, COST).move_to([0, -2.0, 0])
        res2 = math(r"\frac{m\,\log^{3/2} n}{\sqrt{\log\log n}}", 50, COST).move_to([0, -2.0, 0])
        self.play(TransformFromCopy(c, res), run_time=0.3 * T)
        self.play(TransformMatchingShapes(res, res2), run_time=0.3 * T)

        self.at("c11.scales")
        T = self.left("c11.scales")
        final = math(r"\frac{m\,\log^{3/2} n\,\log(nW)}{\sqrt{\log\log n}}", 58, PEEL).move_to([0, -0.9, 0])
        why = tex(r"$\times \log(nW)$ corrections, one per bit", 32, INK).move_to([0, 0.8, 0])
        self.play(FadeOut(VGroup(per, row, la, lb, lc)), mp.animate.move_to([0, 2.2, 0]).set_opacity(0.7), res2.animate.move_to([0, -0.9, 0]), FadeIn(why, shift=0.1 * DOWN), run_time=0.3 * T)
        self.play(TransformMatchingShapes(res2, final), run_time=0.35 * T)
        logo = mikan(0.42).next_to(final, RIGHT, buff=0.5)
        self.play(FadeIn(logo, scale=0.6), run_time=0.2 * T)
        self.hold("c11.scales")
        self.clear()

    # -- the exact choice of tau -----------------------------------------------------
    def parameters(self):
        self.at("c11.exact")
        T = self.left("c11.exact")
        rule = math(r"\tau = \text{the largest power of two with } 16\,b\,\tau^2 \le L", 44).move_to([0, 0.6, 0])
        pw = VGroup(*[math(str(2**k), 36, DIM) for k in range(5)]).arrange(RIGHT, buff=0.8).next_to(rule, DOWN, buff=0.7)
        self.play(Write(rule), run_time=0.5 * T)
        self.play(LaggedStart(*[FadeIn(x, shift=0.1 * UP) for x in pw], lag_ratio=0.3), run_time=0.35 * T)

        self.at("c11.real")
        T = self.left("c11.real")
        given = math(r"b = 1, \qquad L = 2^{8b} = 256", 40, PRICE).move_to([0, 1.5, 0])
        self.play(rule.animate.move_to([0, 2.6, 0]), FadeOut(pw), run_time=0.12 * T)
        self.play(FadeIn(given, shift=0.1 * DOWN), run_time=0.15 * T)
        taus = [1, 2, 4, 8]
        hdr = VGroup(math(r"\tau", 36, DIM), math(r"16\,b\,\tau^2", 36, DIM), math(r"\le 256\,?", 36, DIM))
        cols_x = [-3.0, 0.0, 3.0]
        for h, cx in zip(hdr, cols_x):
            h.move_to([cx, 0.45, 0])
        line = Line([-4.2, 0.05, 0], [4.2, 0.05, 0], color=FAINT)
        rows = VGroup()
        for i, t in enumerate(taus):
            ok = 16 * t * t <= 256
            y = -0.4 - 0.62 * i
            r = VGroup(math(str(t), 36), math(str(16 * t * t), 36), math(r"\checkmark" if ok else r"\times", 36, LEAF if ok else NEG))
            for m_, cx in zip(r, cols_x):
                m_.move_to([cx, y, 0])
            rows.add(r)
        self.play(FadeIn(hdr), Create(line), run_time=0.12 * T)
        self.play(LaggedStart(*[FadeIn(r, shift=0.1 * DOWN) for r in rows], lag_ratio=0.5), run_time=0.35 * T)
        box = SurroundingRectangle(rows[2], color=HI, buff=0.12)
        ans = math(r"\tau = 4", 44, HI).next_to(box, RIGHT, buff=0.6)
        self.play(Create(box), FadeIn(ans), run_time=0.2 * T)
        self.hold("c11.real")
        self.clear()

    # -- the catch: leaves that do not lose tau bits --------------------------------------
    def catch(self):
        self.at("c11.but")
        T = self.left("c11.but")
        boxes = VGroup()
        for i, s in enumerate(ACTS):
            r = RoundedRectangle(width=2.3, height=0.9, corner_radius=0.12, color=DIM, stroke_width=2.5)
            t = tex(s, 24).move_to(r)
            n = tex(["I", "II", "III", "IV", "V"][i], 22, DIM).next_to(r, UP, buff=0.1)
            boxes.add(VGroup(r, t, n))
        boxes.arrange(RIGHT, buff=0.22).move_to([0, 2.6, 0])
        self.play(FadeIn(boxes, shift=0.1 * DOWN), run_time=0.15 * T)
        self.play(boxes[3][0].animate.set_color(PEEL).set_stroke(width=5), boxes[3][1].animate.set_color(PEEL), run_time=0.15 * T)
        n, w, g = 16, 0.62, 0.08
        leaves = VGroup(*[Rectangle(width=w, height=0.6, stroke_color=CORE, stroke_width=1.5, fill_color=CORE_FILL, fill_opacity=1) for _ in range(n)]).arrange(RIGHT, buff=g).move_to([0, -0.3, 0])
        self.play(LaggedStart(*[FadeIn(b, shift=0.1 * UP) for b in leaves], lag_ratio=0.05), run_time=0.25 * T)
        said = tex(r"assumed: every leaf loses $\tau$ bits of mass", 32).next_to(leaves, DOWN, buff=0.6)
        self.play(FadeIn(said), run_time=0.2 * T)

        self.at("c11.catch")
        T = self.left("c11.catch")
        big = Rectangle(width=4 * w + 3 * g, height=0.95, stroke_color=LEAF, stroke_width=3, fill_color=LEAF, fill_opacity=0.35).move_to(VGroup(*leaves[9:13]))
        q = math("?", 52, NEG).next_to(big, UP, buff=0.2)
        self.play(ReplacementTransform(VGroup(*leaves[9:13]), big), FadeIn(q, scale=0.5), run_time=0.6 * T)
        self.mobjects = [m for m in self.mobjects if m not in set(leaves[9:13])]
        self.hold("c11.catch")
        self.clear(0.6)
