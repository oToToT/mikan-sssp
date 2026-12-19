"""Chapter 15: a whole correction by hand (App. A.3); paper/byhand.py part 3 checks the numbers."""

from common import *  # noqa: F403

SHORT = "#7b93ff"  # the two shortcuts (blue in the paper's figure), apart from the cyan of prices
GY = 1.5  # the row of vertices
X = {0: -3.9, 1: -2.2, 2: -0.5, 3: 1.2, 4: 2.9, 5: 4.6, 447: 6.3}
R = 0.27


def curved(a, b, angle: float, color, r: float = R, width: float = 3) -> CurvedArrow:
    """An arc from circle a to circle b (centers), leaving and entering at their rims."""
    chord = normalize(b - a)
    p = a + r * rotate_vector(chord, -angle / 2)
    q = b - r * rotate_vector(chord, angle / 2)
    return CurvedArrow(p, q, angle=angle, color=color, stroke_width=width, tip_length=0.16)


class Ch15(NarratedScene):
    chapter = "15"

    def construct(self):
        self.build()
        self.trial()
        self.first_cut()
        self.division()
        self.merges()
        self.finish()

    # -- timing within a line -------------------------------------------------------
    def beat(self, cue: str, frac: float) -> None:
        c = self.cues[cue]
        dt = c["start"] + frac * c["secs"] - self.time
        if dt > 1e-3:
            self.wait(dt)

    def span(self, cue: str, a: float, b: float) -> float:
        return max(0.88 * (b - a) * self.cues[cue]["secs"], 0.2)

    # -- small pieces ---------------------------------------------------------------
    def row(self, values, y: float, color=INK, size: float = 32, others: bool = True) -> VGroup:
        """Numbers under the vertices 0..4, and a dim 0 under 5 and 447 for all the others."""
        g = VGroup(*[math(str(v), size, color).move_to([X[i], y, 0]) for i, v in enumerate(values)])
        if others:
            g.add(math("0", size, DIM).move_to([X[5], y, 0]), math("0", size, DIM).move_to([X[447], y, 0]))
        return g

    def rlabel(self, s: str, y: float, color=DIM) -> Tex:
        return tex(s, 28, color).move_to([-4.45, y, 0], aligned_edge=RIGHT)

    def lines(self, items, y0: float = -1.55, dy: float = 0.62) -> VGroup:
        g = VGroup(*items)
        for k, m in enumerate(g):
            m.move_to([0.4, y0 - k * dy, 0])
        return g

    def show(self, new: VGroup, cue: str, a: float, b: float, lag: float = 0.0) -> None:
        """Replace the text board under the graph."""
        anims, old = [], self.board
        if old is not None:
            anims.append(FadeOut(old))
        if lag:
            anims.append(LaggedStart(*[FadeIn(m, shift=0.15 * UP) for m in new], lag_ratio=lag))
        else:
            anims.append(FadeIn(new, shift=0.15 * UP))
        self.board = new
        self.play(*anims, run_time=self.span(cue, a, b))
        if old is not None:
            self.remove(*old.get_family())  # members added on their own stay on screen otherwise

    def light(self, keys, color=HI, width: float = 6) -> list:
        return [self.e[k].animate.set_color(color).set_stroke(width=width) for k in keys]

    def unlight(self, keys) -> list:
        return [self.e[k].animate.set_color(self.ecolor[k]).set_stroke(width=3) for k in keys]

    def fade(self, keys, out: bool) -> list:
        """Gray out vertex 0 and the edges at it once it is removed, or bring them back."""
        wc = {k: (INK if k == (0, 1) else self.ecolor[k]) for k in keys}
        return [
            *[self.e[k].animate.set_color(FAINT if out else self.ecolor[k]) for k in keys],
            *[self.w[k].animate.set_color(FAINT if out else wc[k]) for k in keys],
            self.v[0][0].animate.set_stroke(FAINT) if out else self.v[0][0].animate.set_stroke(INK).set_fill(BG, 1),
            self.v[0][1].animate.set_color(FAINT if out else INK),
        ]

    def ring(self, i: int, color=HI) -> Circle:
        return Circle(radius=R + 0.1, color=color, stroke_width=5).move_to(self.v[i])

    # -- the graph -------------------------------------------------------------------
    def build(self):
        self.board = None
        v, e, w = {}, {}, {}
        for i, x in X.items():
            r = 0.31 if i == 447 else R
            c = Circle(radius=r, color=INK, stroke_width=3, fill_color=BG, fill_opacity=1).move_to([x, GY, 0])
            v[i] = VGroup(c, math(str(i), 22 if i == 447 else 28).move_to(c))
        dots = math(r"\cdots", 34).move_to([5.45, GY, 0])
        for i in range(5):
            a, b = v[i].get_center(), v[i + 1].get_center()
            e[i, i + 1] = Arrow(a + R * RIGHT, b + R * LEFT, buff=0.02, color=INK, stroke_width=3, max_tip_length_to_length_ratio=0.2, tip_length=0.16)
            w[i, i + 1] = math("8", 28).move_to((a + b) / 2 + 0.3 * UP)
        tail = VGroup(
            Line(v[5].get_center() + R * RIGHT, dots.get_left() + 0.08 * LEFT, color=INK, stroke_width=3),
            Arrow(dots.get_right() + 0.08 * RIGHT, v[447].get_center() + 0.31 * LEFT, buff=0.0, color=INK, stroke_width=3, max_tip_length_to_length_ratio=0.35, tip_length=0.14),
        )
        for i, j in [(1, 0), (2, 1), (4, 3)]:
            e[i, j] = curved(v[i].get_center(), v[j].get_center(), -2.0, NEG)
            w[i, j] = math("-2", 28, NEG).move_to(e[i, j].point_from_proportion(0.5) + 0.27 * DOWN)
        e[0, 3] = curved(v[0].get_center(), v[3].get_center(), -1.6, SHORT)
        e[0, 4] = curved(v[0].get_center(), v[4].get_center(), -1.8, SHORT)
        w[0, 3] = math("2", 28, SHORT).move_to(e[0, 3].point_from_proportion(0.5) + 0.24 * DOWN)
        w[0, 4] = math("2", 28, SHORT).move_to(e[0, 4].point_from_proportion(0.5) + 0.25 * UP)
        self.v, self.e, self.w, self.dots, self.tail = v, e, w, dots, tail
        self.ecolor = {k: (NEG if k in [(1, 0), (2, 1), (4, 3)] else SHORT if k in [(0, 3), (0, 4)] else INK) for k in e}

        cue = "c15.graph"
        self.at(cue)
        fwd = [(i, i + 1) for i in range(5)]
        self.play(LaggedStart(*[FadeIn(v[i], scale=0.6) for i in (0, 1, 2, 3, 4, 5)], FadeIn(dots), FadeIn(v[447], scale=0.6), lag_ratio=0.12), run_time=self.span(cue, 0, 0.4))
        self.play(LaggedStart(*[AnimationGroup(GrowArrow(e[k]), FadeIn(w[k])) for k in fwd], Create(tail), lag_ratio=0.15), run_time=self.span(cue, 0.4, 0.8))
        self.bring_to_front(*v.values())
        t1 = tex(r"448 vertices, $0$ to $447$; an edge of cost $8$ from each to the next", 30)
        self.show(self.lines([t1], -0.3), cue, 0.8, 1.0)

        cue = "c15.extra"
        self.at(cue)
        back = [(1, 0), (2, 1), (4, 3)]
        t2 = tex(r"backward: $1\to0$, $2\to1$, $4\to3$, cost $-2$", 30, NEG)
        t3 = tex(r"shortcuts: $0\to3$, $0\to4$, cost $2$", 30, SHORT)
        t2.move_to([0.4, -0.95, 0])
        t3.move_to([0.4, -1.6, 0])
        self.play(LaggedStart(*[AnimationGroup(Create(e[k]), FadeIn(w[k])) for k in back], lag_ratio=0.3), FadeIn(t2), run_time=self.span(cue, 0.1, 0.5))
        self.bring_to_front(*v.values())
        self.beat(cue, 0.62)
        self.play(LaggedStart(*[AnimationGroup(Create(e[k]), FadeIn(w[k])) for k in [(0, 3), (0, 4)]], lag_ratio=0.3), FadeIn(t3), run_time=self.span(cue, 0.62, 0.95))
        self.bring_to_front(*v.values())
        self.board.add(t2, t3)

        cue = "c15.restricted"
        self.at(cue)
        head = tex(r"restricted costs", 32, HI)
        cyc = tex(r"every simple cycle: one backward edge and the forward edge beside it", 28)
        sums = math(r"8 + (-2) = 6 \;\ge\; 2 = |C|", 40, HI)
        self.show(self.lines([head, cyc, sums], -0.4, 0.7), cue, 0, 0.2)
        self.play(*self.light([(0, 1), (1, 0)]), run_time=self.span(cue, 0.2, 0.4))
        self.play(*self.unlight([(0, 1), (1, 0)]), *self.light([(1, 2), (2, 1)]), run_time=self.span(cue, 0.4, 0.6))
        self.play(*self.unlight([(1, 2), (2, 1)]), *self.light([(3, 4), (4, 3)]), run_time=self.span(cue, 0.6, 0.8))
        self.play(*self.unlight([(3, 4), (4, 3)]), run_time=self.span(cue, 0.8, 0.95))

        # the coarse grids, then Delta; the parameters settle in a column at the left
        cue = "c15.coarse"
        self.at(cue)
        why = tex("the coarse grids of the reference tests", 30, DIM)
        gam = math(r"\text{peel width } \gamma = 2", 40)
        blk = math(r"13 \text{ blocks}", 40)
        self.show(self.lines([why, gam, blk], -0.5, 0.8), cue, 0, 0.3, lag=0.3)
        self.side = VGroup()
        side_g = math(r"\gamma = 2", 32).move_to([-5.6, 2.75, 0])
        side_b = math(r"13 \text{ blocks}", 32).move_to([-5.6, 2.2, 0])

        cue = "c15.delta"
        self.at(cue)
        self.play(ReplacementTransform(gam, side_g), ReplacementTransform(blk, side_b), FadeOut(why), run_time=self.span(cue, 0, 0.2))
        self.side.add(side_g, side_b)
        self.board = None
        self.delta = math(r"\Delta = 4 \cdot 448 = 1792", 48, INK).move_to([0.4, -1.0, 0])
        self.play(Write(self.delta), run_time=self.span(cue, 0.2, 0.75))

    # -- the trial passes --------------------------------------------------------------
    def trial(self):
        cue = "c15.trial"
        self.at(cue)
        y0, y1, y2 = 0.0, -0.65, -1.3
        start = self.row([0, 0, 0, 0, 0], y0, PRICE)
        l0 = self.rlabel("start", y0)
        note = tex("labels of vertices 0 to 4; every other label stays 0", 28, DIM).move_to([0.4, -2.6, 0])
        side_d = math(r"\Delta = 1792", 32).move_to([-5.6, 3.3, 0])
        self.play(ReplacementTransform(self.delta, side_d), run_time=self.span(cue, 0, 0.25))
        self.side.add(side_d)
        self.play(FadeIn(l0), LaggedStart(*[FadeIn(m, shift=0.1 * DOWN) for m in start], lag_ratio=0.08), run_time=self.span(cue, 0.25, 0.6))
        self.play(FadeIn(note), run_time=self.span(cue, 0.6, 0.85))

        marker = Triangle(color=HI, fill_color=HI, fill_opacity=1).scale(0.12).rotate(PI).move_to([X[0], GY + 0.5, 0])
        marker.set_opacity(0)

        def run_pass(cue, src, dst, changes, a, b):
            """Copy the row down, then walk the tails 0..4 and lower the labels that change."""
            n = 5
            each = (b - a) / (n + 1.2)
            self.play(*[TransformFromCopy(s, d) for s, d in zip(src, dst)], marker.animate.set_opacity(1).move_to([X[0], GY + 0.5, 0]), run_time=self.span(cue, a, a + each))
            out = {0: [(0, 1), (0, 3), (0, 4)], 1: [(1, 0), (1, 2)], 2: [(2, 1), (2, 3)], 3: [(3, 4)], 4: [(4, 3), (4, 5)]}
            for t in range(n):
                s0 = a + each * (t + 1)
                anims = [marker.animate.move_to([X[t], GY + 0.5, 0])] if t else []
                anims += [Indicate(self.e[k], color=HI, scale_factor=1.0) for k in out[t]]
                if t in changes:
                    j, val = changes[t]
                    new = math(str(val), 32, HI).move_to(dst[j])
                    anims.append(Transform(dst[j], new))
                self.play(*anims, run_time=self.span(cue, s0, s0 + each))
            self.play(marker.animate.set_opacity(0), *[d.animate.set_color(PRICE) for d in dst[:5]], run_time=self.span(cue, b - 0.2 * each, b))

        cue = "c15.pass1"
        self.at(cue)
        p1 = self.row([0, 0, 0, 0, 0], y1, PRICE)
        l1 = self.rlabel("pass 1", y1)
        self.add(marker)
        self.play(FadeIn(l1), run_time=self.span(cue, 0, 0.05))
        run_pass(cue, start, p1, {1: (0, -2), 2: (1, -2), 4: (3, -2)}, 0.05, 0.95)

        cue = "c15.late"
        self.at(cue)
        self.play(*self.light([(1, 0)]), Indicate(p1[0], color=HI), Indicate(p1[1], color=HI), run_time=self.span(cue, 0, 0.35))
        late = tex(r"vertex 1 dropped after its edges were scanned", 28, HI).move_to(note)
        self.play(FadeOut(note), FadeIn(late), run_time=self.span(cue, 0.35, 0.6))
        self.play(*self.unlight([(1, 0)]), run_time=self.span(cue, 0.7, 0.95))

        cue = "c15.pass2"
        self.at(cue)
        p2 = self.row([-2, -2, 0, -2, 0], y2, PRICE)
        l2 = self.rlabel("pass 2", y2)
        self.play(FadeIn(l2), FadeOut(late), run_time=self.span(cue, 0, 0.05))
        run_pass(cue, p1, p2, {1: (0, -4)}, 0.05, 0.95)

        cue = "c15.split"
        self.at(cue)
        boxes = VGroup(*[SurroundingRectangle(m, color=HI, buff=0.08) for m in (p1[0], p1[1], p1[3], p2[0])])
        say = tex(r"both passes changed a label $\Rightarrow$ the call splits", 32, HI).move_to([0.4, -2.6, 0])
        self.play(Create(boxes), FadeIn(say), run_time=self.span(cue, 0, 0.6))
        self.hold(cue)
        self.play(FadeOut(VGroup(start, p1, p2, l0, l1, l2, boxes, say, marker)), run_time=0.4)

    # -- the first cut -------------------------------------------------------------------
    def first_cut(self):
        cue = "c15.volume"
        self.at(cue)
        ym = 0.0
        mass = VGroup(*[math(str(m), 32, MASS).move_to([X[i], ym, 0]) for i, m in zip((0, 1, 2, 3, 4, 5, 447), (5, 5, 4, 5, 5, 3, 2))])
        lm = self.rlabel("mass", ym, MASS)
        vol = math(r"452 \text{ edges:} \quad \mathrm{vol} = 448 + 2 \cdot 452 = 1352", 40, MASS)
        self.play(FadeIn(lm), LaggedStart(*[FadeIn(m, shift=0.1 * DOWN) for m in mass], lag_ratio=0.08), run_time=self.span(cue, 0, 0.4))
        self.show(self.lines([vol], -1.3), cue, 0.4, 0.9)

        cue = "c15.grid"
        self.at(cue)
        g1 = math(r"D = 1792 / 32 = 56", 40)
        g2 = math(r"4 \cdot 2 \cdot 13 = 104 \text{ shells}, \quad r_i = \lfloor 56\, i / 104 \rfloor", 40)
        self.show(self.lines([g1, g2], -1.3, 0.8), cue, 0, 0.45, lag=0.4)
        side_D = math(r"D = 56", 32).move_to([-5.6, 1.65, 0])
        side_k = math(r"104 \text{ shells}", 32).move_to([-5.6, 1.1, 0])
        self.beat(cue, 0.62)
        self.play(TransformFromCopy(g1, side_D), TransformFromCopy(g2, side_k), run_time=self.span(cue, 0.62, 0.95))
        self.side.add(side_D, side_k)

        # the two balls from vertex 0 up to the first block's end
        cue = "c15.ball"
        self.at(cue)
        b0 = math(r"\text{the first block ends at } r_8 = 4", 36)
        self.show(self.lines([b0], -1.3), cue, 0, 0.15)
        out_r = VGroup(*[self.ring(i) for i in (0, 3, 4)])
        o_t = tex(r"out-ball $\{0, 3, 4\}$: mass $5 + 5 + 5 = 15$", 32, HI).move_to([0.4, -2.0, 0])
        self.beat(cue, 0.2)
        self.play(Create(out_r), *self.light([(0, 3), (0, 4)]), FadeIn(o_t), run_time=self.span(cue, 0.2, 0.45))
        self.beat(cue, 0.6)
        in_r = VGroup(*[self.ring(i, PRICE) for i in (0, 1, 2)])
        in_r[0].scale(1.25)
        i_t = tex(r"in-ball $\{0, 1, 2\}$: mass $5 + 5 + 4 = 14$", 32, PRICE).move_to([0.4, -2.65, 0])
        self.play(Create(in_r), *self.light([(1, 0), (2, 1)], PRICE), FadeIn(i_t), run_time=self.span(cue, 0.6, 0.9))
        self.board.add(o_t, i_t)

        cue = "c15.budget"
        self.at(cue)
        bud = VGroup()
        for k, (val, ok) in enumerate([(5, False), (10, False), (20, True)]):
            lab = math(rf"\text{{budget }} {val}", 34)
            if ok:
                mark = VMobject(color=LEAF, stroke_width=6).set_points_as_corners([LEFT * 0.18 + UP * 0.02, LEFT * 0.04 + DOWN * 0.14, RIGHT * 0.22 + UP * 0.2])
            else:
                mark = math(r"\times", 40, NEG)
            bud.add(VGroup(lab, mark).arrange(RIGHT, buff=0.2))
        bud.arrange(RIGHT, buff=0.9).move_to([0.4, -3.3, 0])
        self.play(LaggedStart(FadeIn(bud[0]), FadeIn(bud[1]), lag_ratio=0.5), run_time=self.span(cue, 0.05, 0.45))
        light = tex("both finish the block, both light", 30, LEAF).next_to(bud, UP, buff=0.12)
        self.beat(cue, 0.5)
        self.play(FadeIn(bud[2]), run_time=self.span(cue, 0.5, 0.7))
        self.play(FadeOut(self.board[1:]), FadeIn(light), run_time=self.span(cue, 0.7, 0.95))
        self.board.remove(*self.board[1:])
        self.board.add(bud, light)

        cue = "c15.out"
        self.at(cue)
        grow = math(r"\text{growth } 15 - 5 = 10 \;\le\; 60 = \text{allowance}", 40, HI)
        self.play(FadeOut(in_r), *self.unlight([(1, 0), (2, 1)]), run_time=self.span(cue, 0, 0.2))
        self.show(self.lines([tex(r"the local split takes the \emph{outward} search", 32, HI), grow], -1.3, 0.8), cue, 0.2, 0.6, lag=0.4)

        cue = "c15.cut"
        self.at(cue)
        c1 = math(r"r_2 = r_3 = 1\text{: the first candidate shell has an empty skin}", 34)
        c2 = math(r"\text{core} = \text{pad} = \{0\}", 40, CORE)
        self.show(self.lines([c1, c2], -1.3, 0.8), cue, 0, 0.35, lag=0.4)
        self.beat(cue, 0.5)
        self.play(self.v[0][0].animate.set_fill(CORE_FILL, 1), run_time=self.span(cue, 0.5, 0.75))

        cue = "c15.peel"
        self.at(cue)
        yl = -0.65
        lab = VGroup(*[math(str(x), 32, PRICE).move_to([X[i], yl, 0]) for i, x in ((0, 0), (3, 2), (4, 2))])
        ll = self.rlabel("label", yl, PRICE)
        p1 = math(r"\text{peel, half-width } 1\text{: labels in } (0, 2]", 40, PEEL)
        p2 = math(r"= \{3, 4\}", 40, PEEL)
        self.play(FadeIn(ll), FadeIn(lab), run_time=self.span(cue, 0, 0.2))
        self.show(self.lines([p1, p2], -1.55, 0.8), cue, 0.2, 0.5, lag=0.4)
        self.beat(cue, 0.6)
        self.play(self.v[3][0].animate.set_fill(PEEL, 0.85), self.v[4][0].animate.set_fill(PEEL, 0.85), FadeOut(out_r[1:]), Indicate(lab[1:], color=HI), run_time=self.span(cue, 0.6, 0.9))
        self.hold(cue)
        self.play(FadeOut(VGroup(mass, lm, lab, ll, out_r[0], self.board)), *self.unlight([(0, 3), (0, 4)]), run_time=0.4)
        self.board = None

    # -- the division -------------------------------------------------------------------
    def division(self):
        cue = "c15.division"
        self.at(cue)
        gone = [(1, 0), (0, 1), (0, 3), (0, 4)]
        self.play(*self.fade(gone, True), run_time=self.span(cue, 0, 0.15))
        rg = self.ring(1)
        d1 = tex(r"next center $1$: the only edge forward costs $8$", 30)
        d2 = tex(r"the backward edges lead to vertices already removed", 30, DIM)
        self.play(Create(rg), *self.light([(1, 2)]), run_time=self.span(cue, 0.15, 0.35))
        self.show(self.lines([d1], -0.3), cue, 0.35, 0.5)
        self.beat(cue, 0.55)
        d2.move_to([0.4, -0.92, 0])
        self.play(FadeIn(d2), Indicate(self.e[1, 0], color=HI, scale_factor=1.0), run_time=self.span(cue, 0.55, 0.85))
        self.board.add(d2)

        cue = "c15.single"
        self.at(cue)
        s1 = tex(r"each cut takes a single vertex: empty skin, empty peel", 30, CORE)
        self.play(*self.unlight([(1, 2)]), FadeOut(rg), run_time=self.span(cue, 0, 0.12))
        self.show(self.lines([s1], -0.3), cue, 0.12, 0.3)
        order = [1, 2, 3, 4, 5]
        self.play(*[self.v[i][0].animate(rate_func=squish_rate_func(smooth, 0.15 * k, 0.15 * k + 0.4)).set_fill(CORE_FILL, 1) for k, i in enumerate(order)], run_time=self.span(cue, 0.3, 0.95))

        cue = "c15.levels"
        self.at(cue)
        starts = [1352, 1013, 758, 566, 422, 314, 233, 173, 128, 95]
        singles = [110, 85, 64, 48, 36, 27, 20, 15, 11, 8]
        xs = [-3.55 + 1.05 * k for k in range(10)]
        ya, yb = -0.3, -0.95
        la = tex("starting mass", 28, MASS).move_to([-4.2, ya, 0], aligned_edge=RIGHT)
        lb = tex("singletons", 28, CORE).move_to([-4.2, yb, 0], aligned_edge=RIGHT)
        ca = VGroup(*[math(str(s), 30, MASS).move_to([x, ya, 0]) for s, x in zip(starts, xs)])
        cb = VGroup(*[math(str(s), 30, INK).move_to([x, yb, 0]) for s, x in zip(singles, xs)])
        rule = VGroup(
            tex(r"each local split stops once it has removed $\tfrac14$ of its starting mass", 30),
            tex(r"the division goes on with the remaining suffix until its mass is $\le 84$", 30),
        )
        rule[0].move_to([0.4, -1.9, 0])
        rule[1].move_to([0.4, -2.55, 0])
        self.play(FadeOut(self.board), FadeIn(la), FadeIn(lb), run_time=self.span(cue, 0, 0.08))
        self.board = None
        self.play(FadeIn(rule[0], shift=0.15 * UP), run_time=self.span(cue, 0.08, 0.25))
        self.play(LaggedStart(*[AnimationGroup(FadeIn(a, shift=0.1 * DOWN), FadeIn(b, shift=0.1 * DOWN)) for a, b in zip(ca, cb)], lag_ratio=0.25), run_time=self.span(cue, 0.25, 0.75))
        self.play(FadeIn(rule[1], shift=0.15 * UP), run_time=self.span(cue, 0.75, 0.95))

        cue = "c15.leaves"
        self.at(cue)
        tot = math(r"110 + 85 + 64 + \dots + 8 = 424 \text{ singletons}", 36)
        grp = math(r"\text{and the last 24 vertices as one group}", 36)
        acc = tex(r"all small leaves; no compact leaf $\Rightarrow$ accepted", 32, LEAF)
        box24 = RoundedRectangle(width=1.68, height=0.9, corner_radius=0.2, color=CORE, stroke_width=3, fill_color=CORE_FILL, fill_opacity=0.5).move_to([5.88, GY, 0])
        tag24 = math("24", 28, CORE).next_to(box24, DOWN, buff=0.1)
        self.play(FadeOut(rule), run_time=self.span(cue, 0, 0.06))
        self.show(self.lines([tot], -1.9), cue, 0.06, 0.3)
        self.play(FadeIn(box24), FadeIn(tag24), FadeIn(grp.move_to([0.4, -2.55, 0])), run_time=self.span(cue, 0.3, 0.55))
        self.bring_to_front(self.dots, self.v[447], self.tail)
        acc.move_to([0.4, -3.25, 0])
        self.beat(cue, 0.62)
        self.play(FadeIn(acc, shift=0.15 * UP), run_time=self.span(cue, 0.62, 0.85))
        self.board.add(grp, acc)

        cue = "c15.children"
        self.at(cue)
        calls = math(r"424 + 1 + 1 = 426 \text{ calls}", 44, HI)
        under = tex(r"singletons, the group, and the root", 28, DIM)
        zero = tex(r"each child: zero prices after its first trial pass", 30, PRICE)
        self.play(FadeOut(VGroup(la, lb, ca, cb)), run_time=self.span(cue, 0, 0.08))
        self.show(self.lines([zero, calls, under], -0.5, 0.75), cue, 0.08, 0.6, lag=0.4)
        self.hold(cue)
        # back to the plain graph for the merges
        self.play(
            FadeOut(self.board), FadeOut(box24), FadeOut(tag24),
            *self.fade(gone, False),
            *[self.v[i][0].animate.set_fill(BG, 1) for i in (1, 2, 5)],
            *[self.v[i][0].animate.set_fill(PEEL, 0.85) for i in (3, 4)],
            run_time=0.4,
        )
        self.board = None
        for k in self.e:
            self.e[k].set_color(self.ecolor[k])

    # -- the merges ----------------------------------------------------------------------
    def merges(self):
        cue = "c15.merge1"
        self.at(cue)
        yc = -0.35
        p3 = VGroup(Square(0.6, color=INK, stroke_width=2, fill_color=PEEL, fill_opacity=0.85), math("3", 30)).move_to([-3.2, yc, 0])
        p4 = VGroup(Square(0.6, color=INK, stroke_width=2, fill_color=PEEL, fill_opacity=0.85), math("4", 30)).move_to([-2.5, yc, 0])
        p3[1].move_to(p3[0])
        p4[1].move_to(p4[0])
        lc = self.rlabel("first merge", yc, PEEL)
        m1 = tex(r"the first merge has two pieces, $\{3\}$ and $\{4\}$: the peel", 32, PEEL).move_to([0.4, -1.55, 0])
        self.play(FadeOut(self.side), FadeIn(lc), TransformFromCopy(self.v[3], p3), TransformFromCopy(self.v[4], p4), run_time=self.span(cue, 0, 0.4))
        self.play(FadeIn(m1, shift=0.15 * UP), run_time=self.span(cue, 0.4, 0.7))

        cue = "c15.merge1b"
        self.at(cue)
        pr3 = math("-2", 30, PRICE).next_to(p3, DOWN, buff=0.12)
        pr4 = math("0", 30, PRICE).next_to(p4, DOWN, buff=0.12)
        m2 = tex(r"the descent $4 \to 3$ prices them $-2$ and $0$, in one round", 32, PRICE).move_to([0.4, -2.2, 0])
        self.play(*self.light([(4, 3)]), run_time=self.span(cue, 0, 0.3))
        self.play(FadeIn(pr3, shift=0.1 * DOWN), FadeIn(pr4, shift=0.1 * DOWN), FadeIn(m2), run_time=self.span(cue, 0.3, 0.65))
        self.play(*self.unlight([(4, 3)]), run_time=self.span(cue, 0.7, 0.95))

        # the last cover: {0}, the priced peel, {1}, {2}, ...
        cue = "c15.merge2"
        self.at(cue)
        names = ["0", "3\\;4", "1", "2", "3", "4", "5", "\\cdots"]
        cover = VGroup()
        for k, s in enumerate(names):
            wdt = 1.0 if k == 1 else 0.6
            fill, op = (PEEL, 0.85) if k == 1 else (CORE_FILL, 0.8)
            sq = Rectangle(width=wdt, height=0.6, color=INK, stroke_width=2, fill_color=fill, fill_opacity=op)
            cover.add(VGroup(sq, math(s, 30).move_to(sq)))
        cover.arrange(RIGHT, buff=0.1).move_to([-1.2, yc, 0], aligned_edge=LEFT)
        cover.shift((-3.9 - cover[0].get_center()[0]) * RIGHT)
        cols = VGroup(*[math(str(k + 1), 22, DIM).next_to(b, UP, buff=0.08) for k, b in enumerate(cover)])
        lc2 = self.rlabel("last cover", yc)
        grows = tex(r"colors grow $\to$", 26, DIM).next_to(cover, RIGHT, buff=0.35)
        self.play(FadeOut(VGroup(m1, m2, pr3, pr4)), ReplacementTransform(lc, lc2), run_time=self.span(cue, 0, 0.12))
        self.play(ReplacementTransform(VGroup(p3, p4), cover[1]), FadeIn(cover[0]), run_time=self.span(cue, 0.12, 0.4))
        self.play(LaggedStart(*[FadeIn(b, shift=0.1 * LEFT) for b in cover[2:]], lag_ratio=0.15), FadeIn(cols), FadeIn(grows), run_time=self.span(cue, 0.4, 0.8))
        self.play(Indicate(cover[1], color=HI, scale_factor=1.1), run_time=self.span(cue, 0.8, 1.0))

        # the rounds of the whole-region merge
        ys = [-1.35, -1.83, -2.31, -2.79]
        names = ["first closure", "first sweep", "second closure", "second sweep"]
        vals = [[-4, -2, 0, -2, 0], [-4, -2, 0, -2, -2], [-4, -2, 0, -4, -2], [-4, -2, 0, -4, -2]]
        rows = [self.row(v, y, PRICE, 32) for v, y in zip(vals, ys)]
        labs = [self.rlabel(n, y) for n, y in zip(names, ys)]

        cue = "c15.r1"
        self.at(cue)
        self.play(FadeIn(labs[0]), LaggedStart(*[FadeIn(m, shift=0.1 * DOWN) for m in rows[0]], lag_ratio=0.08), run_time=self.span(cue, 0, 0.45))
        self.play(*self.light([(2, 1), (1, 0), (4, 3)]), Indicate(rows[0][0], color=HI), Indicate(rows[0][1], color=HI), Indicate(rows[0][3], color=HI), run_time=self.span(cue, 0.45, 0.8))
        self.play(*self.unlight([(2, 1), (1, 0), (4, 3)]), run_time=self.span(cue, 0.8, 0.98))

        cue = "c15.s1"
        self.at(cue)
        self.play(FadeIn(labs[1]), *[TransformFromCopy(a, b) for a, b in zip(rows[0][:4], rows[1][:4])], *[TransformFromCopy(a, b) for a, b in zip(rows[0][5:], rows[1][5:])], run_time=self.span(cue, 0, 0.3))
        rows[1][4].set_color(HI)
        self.play(*self.light([(0, 4)]), run_time=self.span(cue, 0.3, 0.55))
        self.play(TransformFromCopy(rows[0][0], rows[1][4]), run_time=self.span(cue, 0.55, 0.85))

        cue = "c15.up"
        self.at(cue)
        a = cover[0].get_bottom() + 0.02 * DOWN
        up1 = CurvedArrow(a, cover[1].get_bottom() + 0.02 * DOWN, angle=1.2, color=HI, stroke_width=4, tip_length=0.14)
        up2 = CurvedArrow(a, cover[5].get_bottom() + 0.02 * DOWN, angle=0.7, color=HI, stroke_width=4, tip_length=0.14)
        upt = tex(r"$0 \to 4$ goes up in color", 28, HI).move_to(grows, aligned_edge=LEFT)
        self.play(Create(up1), Create(up2), FadeOut(grows), FadeIn(upt), *[b[0].animate.set_stroke(HI, 4) for b in (cover[0], cover[1], cover[5])], run_time=self.span(cue, 0, 0.55))
        self.play(*self.unlight([(0, 4)]), run_time=self.span(cue, 0.6, 0.9))

        cue = "c15.r2"
        self.at(cue)
        self.play(FadeOut(VGroup(up1, up2)), *[b[0].animate.set_stroke(INK, 2) for b in (cover[0], cover[1], cover[5])], FadeIn(labs[2]), *[TransformFromCopy(a, b) for a, b in zip(rows[1], rows[2])], run_time=self.span(cue, 0, 0.3))
        self.play(*self.light([(4, 3)]), run_time=self.span(cue, 0.3, 0.55))
        drop = math("-4", 32, HI).move_to(rows[2][3])
        self.play(Transform(rows[2][3], drop), run_time=self.span(cue, 0.55, 0.85))
        self.play(*self.unlight([(4, 3)]), run_time=self.span(cue, 0.85, 1.0))

        cue = "c15.s2"
        self.at(cue)
        self.play(FadeIn(labs[3]), *[TransformFromCopy(a, b) for a, b in zip(rows[2], rows[3])], rows[1][4].animate.set_color(PRICE), rows[2][3].animate.set_color(PRICE), run_time=self.span(cue, 0, 0.3))
        self.play(LaggedStart(*[Indicate(self.e[k], color=LEAF, scale_factor=1.0) for k in self.e], lag_ratio=0.05), run_time=self.span(cue, 0.3, 0.65))
        ok = tex(r"no edge is negative any more: the prices are certified", 30, LEAF).move_to([0.4, -3.38, 0])
        self.play(FadeIn(ok, shift=0.15 * UP), FadeOut(upt), run_time=self.span(cue, 0.65, 0.95))

        cue = "c15.script"
        self.at(cue)
        term = VGroup(tex(r"\texttt{python3 paper/byhand.py}", 26, INK), tex(r"\texttt{\% all checks passed}", 26, LEAF)).arrange(RIGHT, buff=0.5)
        frame = SurroundingRectangle(term, color=DIM, buff=0.12, corner_radius=0.08)
        VGroup(frame, term).move_to([0.4, -3.38, 0])
        self.play(FadeOut(ok), FadeIn(frame), Write(term[0]), run_time=self.span(cue, 0, 0.5))
        self.play(FadeIn(term[1]), run_time=self.span(cue, 0.5, 0.75))
        self.hold(cue)
