"""Chapter 7: the block test (Fig. 11), the count of rejected blocks (Fig. 23), the worked
example of App. A.1 (numbers from paper/byhand.py, part 1) and the heavy rule."""

from common import *  # noqa: F403


def rect(x0, y0, x1, y1, color=INK, fill=None, opacity=1.0, stroke=2):
    """A rectangle given by its corners."""
    r = Rectangle(width=x1 - x0, height=y1 - y0, stroke_color=color, stroke_width=stroke)
    if fill is not None:
        r.set_fill(fill, opacity)
    return r.move_to([(x0 + x1) / 2, (y0 + y1) / 2, 0])


def p(x, y):
    return np.array([x, y, 0.0])


# App. A.1: L = 4, gamma = 2, one peel, mu = 1024; the masses beta_0 .. beta_24 of paper/byhand.py
BETA = [40, 41, 43, 46, 50, 55, 61, 68, 76, 79, 82, 85, 88, 91, 94, 97, 100, 102, 104, 108, 109, 109, 110, 110, 110]

# Fig. 11: the mass of the ball (log scale) against the radius, blocks of 4 units
PROFILE = [(0, 0.35), (1.3, 0.95), (2.6, 1.7), (4, 2.3), (5.2, 2.95), (6.6, 3.35), (8, 3.6), (9.9, 3.68), (12, 3.75)]


def prof(x):
    for (x0, y0), (x1, y1) in zip(PROFILE, PROFILE[1:]):
        if x0 <= x <= x1:
            return y0 + (y1 - y0) * (x - x0) / (x1 - x0)
    return PROFILE[-1][1]


def F(x, y):
    return p(-6.0 + 0.9 * x, -2.7 + 1.0 * y)


class Ch07(NarratedScene):
    chapter = "07"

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

    def row(self, s, y, color=INK, size=32):
        return tex(s, size, color).move_to(p(0, y))

    def construct(self):
        self.block_test()
        self.count()
        self.by_hand()
        self.heavy()
        self.finish()

    # -- Fig. 11: light at two widths, blocks, flat and steep -------------------------------------
    def block_test(self):
        xax = Arrow(F(0, 0), F(13.0, 0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.02)
        xl = tex("radius", 26, DIM).next_to(xax.get_end(), RIGHT, buff=0.12)
        ticks = VGroup(*[Line(F(0.25 * i, -0.07), F(0.25 * i, 0.07), color=DIM, stroke_width=1.5) for i in range(52)])
        cx = 9.75  # the cut, a shell boundary in the middle half of block 3
        skin = rect(*F(cx, 0)[:2], *F(cx + 0.25, 1.3)[:2], color=SKIN, fill=SKIN, opacity=0.85, stroke=0)
        band = rect(*F(cx - 1, 0)[:2], *F(cx + 1, 1.3)[:2], color=PEEL, fill=PEEL, opacity=0.3, stroke=0)
        cut0 = Line(F(cx, 0), F(cx, 1.6), color=HI, stroke_width=4)
        r1 = self.row(r"the cut must be light at two widths at once", 3.25, HI)
        self.at("c07.need")
        sl = tex("skin: one shell", 28, SKIN).move_to(p(5.0, -0.75))
        sla = Arrow(sl.get_left() + 0.05 * LEFT, F(cx + 0.2, 1.15), buff=0.05, color=SKIN, stroke_width=2.5, max_tip_length_to_length_ratio=0.2)
        pl = tex(r"peel: $\gamma$ shells to each side", 28, PEEL).move_to(p(1.75, -1.0), aligned_edge=RIGHT)
        self.fit(
            "c07.need",
            (1.2, [GrowArrow(xax), FadeIn(xl), FadeIn(ticks)]),
            (1, [Create(cut0), FadeIn(skin)]),
            (1, [FadeIn(band), FadeIn(sl), GrowArrow(sla)]),
            (1, [FadeIn(pl)]),
            (1.3, [Write(r1)]),
        )

        self.at("c07.need2")
        sl2 = tex("little mass", 26, SKIN).next_to(sl, DOWN, buff=0.1)
        pl2 = tex(r"$2\gamma$ shells, and little mass too", 26, PEEL).next_to(pl, DOWN, buff=0.1, aligned_edge=RIGHT)
        self.fit(
            "c07.need2",
            (1, [Indicate(skin, color=WHITE, scale_factor=1.2), FadeIn(sl2)]),
            (1, [Indicate(band, color=PEEL, scale_factor=1.05), FadeIn(pl2)]),
        )

        # the profile, seen only at the ends of blocks
        self.at("c07.how")
        yax = Arrow(F(0, 0), F(0, 4.6), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.05)
        yl = tex("mass of the ball (log scale)", 26, DIM).rotate(PI / 2).move_to(p(-6.4, -0.45))
        curve = VMobject(color=DIM, stroke_width=3).set_points_as_corners([F(x, y) for x, y in PROFILE])
        seps = VGroup(*[DashedLine(F(x, 0), F(x, 4.0), color=FAINT, stroke_width=2) for x in (4, 8, 12)])
        ends = VGroup(*[Dot(F(x, prof(x)), radius=0.09, color=HI) for x in (0, 4, 8, 12)])
        r1b = self.row(r"look at the mass of the ball only at the ends of blocks", 3.25, INK)
        self.fit(
            "c07.how",
            (1, [FadeOut(VGroup(skin, band, cut0, sl, sla, pl, sl2, pl2))]),
            (1.2, [GrowArrow(yax), FadeIn(yl), Transform(r1, r1b)]),
            (2, [Create(curve), Create(seps)]),
            (1.5, [LaggedStart(*[FadeIn(d, scale=0.4) for d in ends], lag_ratio=0.25), curve.animate.set_stroke(opacity=0.5)]),
        )

        self.at("c07.block")
        shades = VGroup(*[rect(*F(x, 0)[:2], *F(x + 4, 4.0)[:2], color=INK, fill=INK, opacity=0.06, stroke=0) for x in (0, 4, 8)])
        br = BraceBetweenPoints(F(4.08, 4.1), F(7.92, 4.1), direction=UP, color=INK)
        brl = tex(r"one block $= 4\gamma$ shells", 26).next_to(br, UP, buff=0.08)
        self.fit(
            "c07.block",
            (1.5, [LaggedStart(*[FadeIn(s) for s in shades], lag_ratio=0.3)]),
            (1, [GrowFromCenter(br), FadeIn(brl)]),
        )

        self.at("c07.flat")
        r_flat = math(r"\text{flat: gain across the block} \le 2\gamma \times \text{(what one light shell may add)}", 32).move_to(p(0, 3.25))
        gains = VGroup()
        for x0 in (0, 4, 8):
            x1 = x0 + 4
            g = VGroup(
                DashedLine(F(x0, prof(x0)), F(x1, prof(x0)), color=MASS, stroke_width=2, dash_length=0.08),
                Arrow(F(x1, prof(x0)), F(x1, prof(x1)), buff=0, color=MASS, stroke_width=4, max_tip_length_to_length_ratio=0.25, tip_length=0.15) if x0 < 8 else Line(F(x1, prof(x0)), F(x1, prof(x1)), color=MASS, stroke_width=4),
            )
            gains.add(g)
        self.fit(
            "c07.flat",
            (1.5, [FadeOut(r1), FadeOut(br), FadeOut(brl)]),
            (2.5, [Write(r_flat)]),
            (2, [LaggedStart(*[Create(g) for g in gains], lag_ratio=0.3)]),
        )

        # steep blocks red, the flat block gray; averaging finds a light skin in the middle half
        self.at("c07.average")
        labels = VGroup(
            tex("block 1: steep", 26, NEG).move_to(F(2, -0.4)),
            tex("block 2: steep", 26, NEG).move_to(F(6, -0.4)),
            tex("block 3: flat", 26, CORE).move_to(F(10, -0.4)),
        )
        mid = rect(*F(9, 0.45)[:2], *F(11, 4.0)[:2], color=CORE, fill=CORE_FILL, opacity=0.7, stroke=0)
        midl = tex("middle half", 26).next_to(F(10, 4.0), UP, buff=0.1)
        skin2 = rect(*F(cx, 0.45)[:2], *F(cx + 0.25, 4.0)[:2], color=SKIN, fill=SKIN, opacity=0.85, stroke=0)
        r2 = self.row(r"by averaging, one of its $2\gamma$ middle shells is light: the skin", 2.55, SKIN, 30)
        self.fit(
            "c07.average",
            (2, [shades[0].animate.set_fill(NEG, 0.2), shades[1].animate.set_fill(NEG, 0.2), shades[2].animate.set_fill(CORE, 0.25), FadeIn(labels)]),
            (2, [FadeIn(mid), FadeIn(midl), curve.animate.set_stroke(opacity=1)]),
            (2, [FadeIn(skin2), Write(r2)]),
        )

        self.at("c07.inside")
        peel = rect(*F(cx - 1, 0)[:2], *F(cx + 1, 0.32)[:2], color=PEEL, fill=PEEL, opacity=0.9, stroke=0)
        pll = tex("peel", 26, PEEL).next_to(peel, RIGHT, buff=0.15)
        r3 = self.row(r"its peel lies inside the block: mass at most the block's gain", 1.95, PEEL, 30)
        self.fit(
            "c07.inside",
            (2, [GrowFromCenter(peel), FadeIn(pll)]),
            (2, [Write(r3)]),
            (1.5, [Indicate(gains[2], color=HI, scale_factor=1.3)]),
        )

        self.at("c07.cut")
        cutl = Line(F(cx, 0), F(cx, prof(cx)), color=HI, stroke_width=4)
        cutt = tex("cut", 28, HI).move_to(F(cx, 2.0)).shift(0.35 * LEFT)
        r4 = self.row(r"the cut: a light skin and a light peel, with one test per block", 3.25, HI, 32)
        self.fit(
            "c07.cut",
            (1.5, [Create(cutl), FadeIn(cutt)]),
            (2, [FadeOut(VGroup(r2, r3)), Transform(r_flat, r4)]),
        )
        self.hold("c07.cut")

        # rejection is progress; the ball cannot grow forever
        self.at("c07.reject")
        r5 = self.row(r"a steep block is rejected: the ball has grown by a definite factor", 2.55, NEG, 30)
        self.fit(
            "c07.reject",
            (2.5, [Write(r5)]),
            (2, [Indicate(gains[0], color=NEG, scale_factor=1.15), Indicate(gains[1], color=NEG, scale_factor=1.15), shades[0].animate.set_fill(NEG, 0.35), shades[1].animate.set_fill(NEG, 0.35)]),
        )

        self.at("c07.forever")
        ceil_ = DashedLine(F(0, 4.42), F(12.9, 4.42), color=MASS, stroke_width=3)
        ceil_l = math(r"\mu \le 2^L", 30, MASS).next_to(F(12.9, 4.42), DOWN, buff=0.12).shift(0.6 * LEFT)
        r6 = self.row(r"inside a region of mass at most $2^L$, it cannot grow forever", 2.03, MASS, 30)
        self.fit("c07.forever", (1.5, [Create(ceil_), FadeIn(ceil_l)]), (2, [Write(r6)]))
        self.hold("c07.forever")
        self.clear()

    # -- Fig. 23: how many blocks; the first saving ------------------------------------------------
    def count(self):
        H = lambda x, y: p(-5.4 + 0.72 * x, -2.45 + 0.5 * y)  # noqa: E731
        xax = Arrow(H(0, 0), H(15.8, 0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.02)
        yax = Arrow(H(0, 0), H(0, 6.6), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.05)
        xl = tex("blocks tested", 26, DIM).next_to(xax.get_end(), DOWN, buff=0.12).shift(0.6 * LEFT)
        yl = tex("lg (mass of the ball)", 26, DIM).move_to(H(0, 6.6) + p(-0.1, 0.25), aligned_edge=LEFT)
        lines = VGroup()
        for y, s in [(6, r"\lg \mu"), (5, r"\lg \mu - 1"), (4, r"\lg \mu - 2"), (2, r"\lg \mu - 4")]:
            lines.add(DashedLine(H(0, y), H(15.2, y), color=FAINT, stroke_width=2), math(s, 24, DIM).next_to(H(0, y), LEFT, buff=0.12))
        pts = [(0, 0.6), (0.7, 1.3), (1.4, 2.0), (2.4, 2.5), (3.4, 3.0), (4.4, 3.5), (5.4, 4.0), (7.4, 4.33), (9.4, 4.67), (11.4, 5.0)]
        curve = VMobject(color=INK, stroke_width=5).set_points_as_corners([H(x, y) for x, y in pts])
        bdots = VGroup(*[Dot(H(x, y), radius=0.05, color=INK) for x, y in pts[:-1]])
        hv = Dot(H(11.4, 5.0), radius=0.1, color=NEG)
        hvl = tex("heavy", 26, NEG).next_to(hv, RIGHT, buff=0.15)
        braces, blabs = VGroup(), VGroup()
        for (a, b), s in [((0.05, 1.4), r"deficit $\ge 4$"), ((1.5, 5.4), r"epoch $h = 2$:\\two doublings"), ((5.5, 11.4), r"epoch $h = 1$:\\one doubling, slower")]:
            bb = BraceBetweenPoints(H(a, -0.35), H(b, -0.35), direction=DOWN, color=DIM)
            braces.add(bb)
            blabs.add(tex(s, 24, DIM).next_to(bb, DOWN, buff=0.08))
        self.at("c07.epochs")
        r1 = self.row(r"count the rejected blocks, grouped by the deficit", 3.25, INK, 30)
        self.fit(
            "c07.epochs",
            (1, [GrowArrow(xax), GrowArrow(yax), FadeIn(xl), FadeIn(yl), FadeIn(lines)]),
            (2, [Create(curve), FadeIn(bdots), Write(r1)]),
            (1, [FadeIn(hv), FadeIn(hvl)]),
            (1.5, [LaggedStart(*[AnimationGroup(GrowFromCenter(b), FadeIn(t)) for b, t in zip(braces, blabs)], lag_ratio=0.3)]),
        )

        self.at("c07.b")
        steep = VMobject(color=HI, stroke_width=8).set_points_as_corners([H(x, y) for x, y in pts[:3]])
        r2 = self.row(r"while the deficit is large, with peels of about $L^{1/4}$ shells,", 2.55, INK, 30)
        r3 = self.row(r"a rejected block multiplies the mass of the ball by more than $2^b$, \ $b = \tfrac18 \log_2 L$", 1.85, HI, 30)
        self.fit(
            "c07.b",
            (2, [Indicate(braces[0], color=HI), blabs[0].animate.set_color(HI)]),
            (3, [Write(r2)]),
            (1.5, [Create(steep)]),
            (4, [Write(r3)]),
        )

        self.at("c07.blocks")
        r4 = self.row(r"at most $L/b$ such blocks, and few near the full mass:", 3.25, INK, 30)
        r5 = self.row(r"a search needs about $L / \log L$ blocks", 2.55, HI, 34)
        self.fit(
            "c07.blocks",
            (1.5, [FadeOut(VGroup(r2, r3)), Transform(r1, r4)]),
            (1.5, [Indicate(VGroup(braces[1], braces[2], blabs[1], blabs[2]), color=HI, scale_factor=1.03)]),
            (2, [Write(r5)]),
        )
        self.hold("c07.blocks")

        # step 2 of the merge: a constant number of rounds per block
        self.at("c07.saving")
        O = p(-3.2, -3.0)
        ax1 = Arrow(O, O + p(0, 5.0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        ax2 = Arrow(O, O + p(5.4, 0), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        ax1l = tex("rounds", 26, DIM).next_to(ax1.get_end(), LEFT, buff=0.12)
        ax2l = tex("the whole region", 26, DIM).next_to(O + p(2.4, 0), DOWN, buff=0.15)
        ghost = DashedVMobject(rect(O[0], O[1], O[0] + 4.8, O[1] + 4.4, color=DIM, stroke=2.5), num_dashes=70)
        gl = tex(r"$L$ rounds: one merge per cut", 28, DIM).next_to(O + p(4.8, 4.4), RIGHT, buff=0.2).shift(0.2 * DOWN)
        new = rect(O[0], O[1], O[0] + 4.8, O[1] + 1.4, color=INK, fill=CORE_FILL, opacity=1)
        nl = tex(r"about $L/\log L$ rounds: step 2", 28, HI).next_to(O + p(4.8, 1.4), RIGHT, buff=0.2).shift(0.2 * DOWN)
        r6 = self.row(r"step 2 of the merge: a constant number of rounds per block", 3.25, INK, 30)
        old = VGroup(xax, yax, xl, yl, lines, curve, bdots, hv, hvl, braces, blabs, steep, r1)
        self.fit(
            "c07.saving",
            (1.5, [FadeOut(old), r5.animate.move_to(p(0, 2.55)), Write(r6)]),
            (1.5, [GrowArrow(ax1), GrowArrow(ax2), FadeIn(ax1l), FadeIn(ax2l), Create(ghost), FadeIn(gl)]),
            (2, [GrowFromEdge(new, DOWN), FadeIn(nl)]),
        )

        self.at("c07.first")
        first = tex("the first saving", 40, HI).move_to(p(4.3, -0.3))
        box = SurroundingRectangle(first, color=HI, buff=0.15)
        self.fit("c07.first", (1, [FadeIn(first, scale=0.8), Create(box)]), share=0.6)
        self.hold("c07.first")
        self.clear()

    # -- App. A.1 by hand --------------------------------------------------------------------------
    def by_hand(self):
        self.at("c07.example")
        title = tex("by hand, with toy numbers", 40, HI).move_to(p(0.4, 0.3))
        m = mikan(0.4).next_to(title, LEFT, buff=0.4)
        self.fit("c07.example", (1, [FadeIn(m, shift=0.3 * UP), Write(title)]), share=0.75)

        P = lambda i, b: p(-6.2 + 0.27 * i, -2.6 + 0.046 * (b - 30))  # noqa: E731
        self.at("c07.params")
        params = math(r"L = 4 \qquad \gamma = 2 \qquad \text{block} = 4\gamma = 8 \text{ shells} \qquad \mu = 1024", 34).move_to(p(0, 3.3))
        xax = Arrow(P(0, 30), P(26.2, 30), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        yax = Arrow(P(0, 30), P(0, 116), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.06)
        xt = VGroup(*[math(str(i), 24, DIM).next_to(P(i, 30), DOWN, buff=0.1) for i in (0, 8, 16, 24)])
        yt = VGroup(*[VGroup(Line(P(0, b) + 0.06 * LEFT, P(0, b), color=INK, stroke_width=2), math(str(b), 22, DIM).next_to(P(0, b), LEFT, buff=0.1)) for b in (40, 60, 80, 100)])
        xl = math("i", 28, DIM).next_to(xax.get_end(), RIGHT, buff=0.1)
        yl = math(r"\beta_i", 30, DIM).next_to(yax.get_end(), RIGHT, buff=0.25)
        seps = VGroup(*[DashedLine(P(i, 30), P(i, 113), color=FAINT, stroke_width=2) for i in (8, 16, 24)])
        blabs = VGroup(*[tex(f"block {k}", 24, DIM).move_to(P(8 * k + 4, 30) + p(0, -0.65)) for k in range(3)])
        self.fit(
            "c07.params",
            (1.2, [FadeOut(title), m.animate.scale(0.6).move_to(p(-6.3, 3.3))]),
            (3, [Write(params)]),
            (2, [GrowArrow(xax), GrowArrow(yax), FadeIn(xt), FadeIn(yt), FadeIn(xl), FadeIn(yl), Create(seps), FadeIn(blabs)]),
        )

        self.at("c07.rule")
        al1 = math(r"\text{allowance} = \Big\lfloor \frac{a \cdot \gamma \cdot \delta(z)}{12 L} \Big\rfloor", 34).move_to(p(0.3, 2.45))
        al2 = math(r"\text{allowance} = \Big\lfloor \frac{a \cdot 2 \cdot \delta(z)}{48} \Big\rfloor", 34).move_to(p(0.3, 2.45))
        note = tex(r"$a$, $z$: the mass at the start and at the end", 24, DIM).move_to(p(3.9, 1.65))
        self.fit(
            "c07.rule",
            (3, [Write(al1)]),
            (1.5, [FadeIn(note)]),
            (2, [TransformMatchingShapes(al1, al2)]),
        )

        self.at("c07.deficit")
        de = math(r"\delta(x) = \big\lfloor \log_2 (1024 / x) \big\rfloor = 3 \quad \text{for } 65 \le x \le 128", 30).move_to(p(-1.9, 1.75))
        al3 = math(r"\text{allowance} = \Big\lfloor \frac{a \cdot 2 \cdot 3}{48} \Big\rfloor", 34).move_to(p(0.3, 2.45))
        self.fit(
            "c07.deficit",
            (0.8, [FadeOut(note)]),
            (2.5, [Write(de)]),
            (1.5, [TransformMatchingShapes(al2, al3)]),
        )

        # the table and the profile, block by block
        cols = [1.0, 1.85, 2.75, 3.65, 4.8, 6.05]
        hy, rys = 0.8, [0.2, -0.4, -1.0]
        head = VGroup(tex("block", 26, DIM), math("a", 28, DIM), math("z", 28, DIM), math("z - a", 28, DIM), tex("allowance", 26, DIM))
        for h_, x in zip(head, cols):
            h_.move_to(p(x, hy))
        hline = Line(p(0.55, hy - 0.28), p(6.7, hy - 0.28), color=FAINT, stroke_width=2)
        rows = [(0, 40, 76, 36, 5, False), (1, 76, 100, 24, 9, False), (2, 100, 110, 10, 12, True)]
        cues = ["c07.b0", "c07.b1", "c07.b2"]
        segs, dots, vals, shades = [], [], [], []
        for k in range(3):
            pts = [P(i, BETA[i]) for i in range(8 * k, 8 * k + 9)]
            segs.append(VMobject(color=PRICE, stroke_width=4).set_points_as_corners(pts))
            dots.append(Dot(pts[-1], radius=0.08, color=HI))
            vals.append(math(str(BETA[8 * k + 8]), 24, HI).next_to(pts[-1], UP + LEFT, buff=0.06))
            ok = rows[k][5]
            shades.append(rect(*P(8 * k, 30)[:2], *P(8 * k + 8, 113)[:2], color=INK, fill=CORE if ok else NEG, opacity=0.22 if ok else 0.16, stroke=0))
        d0 = Dot(P(0, 40), radius=0.08, color=HI)
        v0 = math("40", 24, HI).next_to(P(0, 40), UP + RIGHT, buff=0.06)
        self.table_rows = []
        for k, cue in enumerate(cues):
            self.at(cue)
            blk, a, z, g, al, ok = rows[k]
            cells = VGroup(math(str(blk), 28), math(str(a), 28), math(str(z), 28), math(str(g), 28), math(str(al), 28),
                           tex("accepted" if ok else "rejected", 26, LEAF if ok else NEG))
            for c_, x in zip(cells, cols):
                c_.move_to(p(x, rys[k]))
            self.table_rows.append(cells)
            first = [FadeIn(head), Create(hline), FadeIn(d0), FadeIn(v0)] if k == 0 else []
            self.fit(
                cue,
                (1.5, [*first, Create(segs[k]), FadeIn(dots[k]), FadeIn(vals[k])]),
                (1.5, [FadeIn(cells[0]), FadeIn(cells[1]), FadeIn(cells[2])]),
                (1.2, [FadeIn(cells[3], shift=0.1 * LEFT)]),
                (1.2, [FadeIn(cells[4], shift=0.1 * LEFT), Indicate(al3, color=HI, scale_factor=1.05)]),
                (1.2, [FadeIn(cells[5]), FadeIn(shades[k])]),
            )

        # zoom into the accepted block
        Z = lambda i, b: p(-6.0 + 0.72 * (i - 16), -2.5 + 0.27 * (b - 98))  # noqa: E731
        zx = Arrow(Z(16, 98), Z(24.5, 98), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.04)
        zy = Arrow(Z(16, 98), Z(16, 112.5), buff=0, color=INK, stroke_width=2.5, max_tip_length_to_length_ratio=0.06)
        zxt = VGroup(*[math(str(i), 22, DIM).next_to(Z(i, 98), DOWN, buff=0.1) for i in range(16, 25)])
        zyt = VGroup(*[VGroup(Line(Z(16, b) + 0.06 * LEFT, Z(16, b), color=INK, stroke_width=2), math(str(b), 22, DIM).next_to(Z(16, b), LEFT, buff=0.1)) for b in (100, 105, 110)])
        zcurve = VMobject(color=PRICE, stroke_width=4).set_points_as_corners([Z(i, BETA[i]) for i in range(16, 25)])
        zdots = VGroup(*[Dot(Z(i, BETA[i]), radius=0.06, color=PRICE) for i in range(16, 25)])
        zvals = VGroup(*[math(str(BETA[i]), 22, INK).next_to(Z(i, BETA[i]), DR, buff=0.08) for i in range(16, 25)])
        zmid = rect(*Z(18, 98)[:2], *Z(22, 112)[:2], color=CORE, fill=CORE_FILL, opacity=0.5, stroke=0)
        zmidl = tex("middle half: shells 18 to 21", 26).next_to(Z(20, 112), UP, buff=0.1)
        old = VGroup(xax, yax, xt, yt, xl, yl, seps, blabs, d0, v0, *dots, *vals, *shades, segs[0], segs[1], head, hline, *self.table_rows, al3, de)
        self.at("c07.middle")
        self.fit(
            "c07.middle",
            (1.5, [FadeOut(old), ReplacementTransform(segs[2], zcurve)]),
            (1.5, [GrowArrow(zx), GrowArrow(zy), FadeIn(zxt), FadeIn(zyt), FadeIn(zdots), FadeIn(zvals)]),
            (1.5, [FadeIn(zmid), FadeIn(zmidl)]),
        )

        self.at("c07.i18")
        s18 = Line(Z(18, 104), Z(19, 108), color=NEG, stroke_width=8)
        t18 = tex(r"shell 18: grows by 4 $>$ 3.25", 28, NEG).move_to(p(0.7, 1.0), aligned_edge=LEFT)
        self.fit("c07.i18", (1, [Create(s18), Indicate(zvals[2], color=NEG), Indicate(zvals[3], color=NEG)]), (1.5, [Write(t18)]))

        self.at("c07.i19")
        s19 = Line(Z(19, 108), Z(20, 109), color=LEAF, stroke_width=8)
        t19 = tex(r"shell 19: grows by 1 $\le$ 3.375: the cut", 28, LEAF).move_to(p(0.7, 0.3), aligned_edge=LEFT)
        zcut = Line(Z(19, 98), Z(19, 108), color=HI, stroke_width=4)
        zskin = rect(*Z(19, 98)[:2], *Z(20, 109)[:2], color=SKIN, fill=SKIN, opacity=0.35, stroke=0)
        self.fit(
            "c07.i19",
            (1, [Create(s19), Indicate(zvals[4], color=LEAF)]),
            (1.5, [Write(t19)]),
            (1, [Create(zcut), FadeIn(zskin)]),
        )

        self.at("c07.peel")
        zpeel = rect(*Z(17, 98)[:2], *Z(21, 98.9)[:2], color=PEEL, fill=PEEL, opacity=0.9, stroke=0)
        tp = tex(r"peel: gains $109 - 102 = 7 \le 13.5$", 28, PEEL).move_to(p(0.7, -0.4), aligned_edge=LEFT)
        self.fit(
            "c07.peel",
            (1.5, [GrowFromCenter(zpeel), Indicate(zvals[1], color=PEEL), Indicate(zvals[5], color=PEEL)]),
            (2.5, [Write(tp)]),
        )

        # core, skin and peel on the mass axis (broken between 0 and 100)
        self.at("c07.result")
        M = lambda m: 0.8 + m / 100 if m <= 100 else 1.8 + 0.42 * (m - 100)  # noqa: E731
        cy, py = -1.75, -2.45
        core = rect(M(0), cy - 0.22, M(108), cy + 0.22, color=INK, fill=CORE_FILL, opacity=1)
        brk = VGroup(*[Line(p(1.25 + d, cy - 0.3), p(1.4 + d, cy + 0.3), color=BG, stroke_width=6) for d in (0, 0.12)])
        corel = tex("core 108", 26).move_to(p((M(100) + M(108)) / 2, cy))
        sk = rect(M(108), cy - 0.22, M(109), cy + 0.22, color=SKIN, fill=SKIN, opacity=0.9, stroke=1)
        skl = tex("skin 1", 26, SKIN).next_to(sk, UP, buff=0.12)
        pe = rect(M(102), py - 0.17, M(109), py + 0.17, color=PEEL, fill=PEEL, opacity=0.9, stroke=0)
        pel = tex("peel 7", 26, PEEL).next_to(pe, RIGHT, buff=0.15)
        b6 = BraceBetweenPoints(p(M(102), py - 0.22), p(M(108), py - 0.22), direction=DOWN, color=DIM)
        b6l = tex("6 in the core", 24, DIM).next_to(b6, DOWN, buff=0.06)
        b1 = BraceBetweenPoints(p(M(108), py - 0.22), p(M(109), py - 0.22), direction=DOWN, color=DIM)
        b1l = tex("1 in the skin", 24, DIM).next_to(b1, DOWN, buff=0.06).align_to(p(6.6, 0), RIGHT)
        self.fit(
            "c07.result",
            (1.5, [FadeIn(core), FadeIn(brk), FadeIn(corel)]),
            (1, [FadeIn(sk), FadeIn(skl)]),
            (1.5, [GrowFromCenter(pe), FadeIn(pel)]),
            (1.5, [GrowFromCenter(b6), FadeIn(b6l), GrowFromCenter(b1), FadeIn(b1l)]),
        )

        self.at("c07.why")
        why = tex(r"a peel of 7 around a core of 108", 36, HI).move_to(p(0.4, 2.5))
        why2 = tex(r"that is what makes the merge on the peels cheap", 28).next_to(why, DOWN, buff=0.2)
        self.fit(
            "c07.why",
            (2, [Write(why)]),
            (1.2, [Indicate(pe, color=HI, scale_factor=1.1)]),
            (2, [FadeIn(why2, shift=0.1 * UP)]),
        )
        self.hold("c07.why")
        self.clear()

    # -- the heavy rule --------------------------------------------------------------------------------
    def heavy(self):
        c = p(-3.3, -0.4)
        R = 2.6
        region = Circle(radius=R, color=MASS, stroke_width=3).move_to(c)
        mu = math(r"\mu", 36, MASS).move_to(c + p(-1.95, 1.95))
        lim = DashedVMobject(Circle(radius=R / np.sqrt(8), color=NEG, stroke_width=3).move_to(c), num_dashes=30)
        liml = math(r"\tfrac{\mu}{8}", 34, NEG).next_to(lim, RIGHT, buff=0.15)
        ball = Circle(radius=0.35, fill_color=CORE_FILL, fill_opacity=1, stroke_color=CORE, stroke_width=2).move_to(c)
        rule = math(r"\text{end of a block: } 8z \ge \mu", 36).move_to(p(3.5, 1.2))
        stop = tex(r"the search stops: this side is \emph{heavy}", 32, NEG).move_to(p(3.5, 0.35))
        toy = tex(r"(by hand: $z \le 110 < 128 = \mu/8$, never heavy)", 26, DIM).move_to(p(3.5, -0.6))
        self.at("c07.heavy")
        T = self.left("c07.heavy") * 0.9
        self.play(Create(region), FadeIn(mu), FadeIn(ball), run_time=0.12 * T)
        self.play(Create(lim), FadeIn(liml), Write(rule), run_time=0.2 * T)
        for r in (0.5, 0.65, 0.8):
            self.play(ball.animate.scale_to_fit_width(2 * r), run_time=0.08 * T)
        self.play(ball.animate.scale_to_fit_width(2 * R / np.sqrt(8)).set_fill(NEG, 0.5).set_stroke(NEG), run_time=0.1 * T)
        self.play(Write(stop), run_time=0.2 * T)
        self.play(FadeIn(toy), run_time=0.14 * T)

        self.at("c07.heavy2")
        nxt = tex(r"what happens then: the next chapter", 30, HI).move_to(p(3.5, -1.7))
        self.fit("c07.heavy2", (1, [FadeIn(nxt, shift=0.1 * UP)]), share=0.7)
        self.hold("c07.heavy2")
