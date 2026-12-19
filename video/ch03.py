"""Chapter 3: scaling one bit at a time, restricted costs, short cheapest walks (Fig. 5, App. B)."""

from common import *  # noqa: F403

UNITS = [16, 8, 4, 2, 1]
ROUNDED = [-1, -2, -4, -7, -13]  # -13 rounded down in each unit
BITS = [0, 0, 1, 1]  # what each halving adds
BOX_X = [-5.5, -2.75, 0.0, 2.75, 5.5]


def mt(*parts, size: float = 36, color=INK) -> MathTex:
    return MathTex(*parts, font_size=size, color=color, tex_template=TEX)


def X(v: float) -> float:
    """The ruler of the -13 example: -16 at the left, 0 at the right."""
    return -6.0 + 0.75 * (v + 16)


def unit_box(u: int, k: int, y: float) -> VGroup:
    r = RoundedRectangle(width=1.9, height=1.25, corner_radius=0.12, color=DIM, stroke_width=3)
    a = tex(f"unit {u}", 28, DIM)
    b = math(str(k), 40, NEG)
    VGroup(a, b).arrange(DOWN, buff=0.12).move_to(r)
    return VGroup(r, a, b)


def card(text: str, n: str, width: float = 6.2, height: float = 1.5, color=HI) -> VGroup:
    r = RoundedRectangle(width=width, height=height, corner_radius=0.15, color=color, stroke_width=3)
    num = tex(n, 30, color).move_to(r.get_corner(UL) + np.array([0.3, -0.3, 0]))
    t = tex(text, 32).move_to(r).shift(0.15 * RIGHT)
    return VGroup(r, num, t)


class Ch03(NarratedScene):
    chapter = "03"

    def construct(self):
        self.intro()
        self.ruler()
        self.corrections()
        self.adjustment()
        self.residues()
        self.short_walks()
        self.finish()

    def fit(self, cue: str, share: float = 1.0, most: float = 1.0) -> float:
        return max(0.2, min(most, share * self.left(cue)))

    # -- the idea and the name ---------------------------------------------------
    def intro(self):
        self.at("c03.gradual")
        span = self.left("c03.gradual")
        a = tex("any feasible prices will do", 36, DIM).move_to([0, 2.2, 0])
        b = tex("so build them gradually, one bit at a time", 42).move_to([0, 1.3, 0])
        cells = VGroup(*[Square(0.8, color=PRICE, stroke_width=3) for _ in range(6)]).arrange(RIGHT, buff=0.2).move_to([0, -0.8, 0])
        lab = tex("the prices, bit by bit", 30, PRICE).next_to(cells, DOWN, buff=0.4)
        self.play(FadeIn(a, shift=0.1 * UP), run_time=0.15 * span)
        self.play(Write(b), Create(cells), run_time=0.3 * span)
        self.play(FadeIn(lab), LaggedStart(*[c.animate.set_fill(PRICE, 0.7) for c in cells], lag_ratio=0.5), run_time=0.45 * span)
        self.hold("c03.gradual")

        self.at("c03.name")
        span = self.left("c03.name")
        name = tex("Scaling", 72, PRICE).move_to([0, 0.5, 0])
        who = tex("Gabow (1985), Goldberg (1995)", 34, DIM).next_to(name, DOWN, buff=0.5)
        self.play(FadeOut(VGroup(a, b, cells, lab)), run_time=0.15 * span)
        self.play(Write(name), run_time=0.35 * span)
        self.play(FadeIn(who, shift=0.1 * UP), run_time=0.25 * span)
        self.hold("c03.name")
        self.clear()

    # -- the ruler of Fig. 5 -------------------------------------------------------
    def ruler(self):
        self.at("c03.coarse")
        span = self.left("c03.coarse")
        y = 1.0
        head = tex("measure in a coarse unit, and round down", 38).move_to([0, 3.1, 0])
        axis = Line([X(-16) - 0.3, y, 0], [X(0) + 0.3, y, 0], color=DIM, stroke_width=2)
        minor = VGroup(*[Line([X(v), y - 0.08, 0], [X(v), y + 0.08, 0], color=DIM, stroke_width=2) for v in range(-16, 1)])
        nums = VGroup(*[math(str(v), 28, DIM).move_to([X(v), y - 0.45, 0]) for v in range(-16, 1, 4)])
        self.play(Write(head), Create(axis), FadeIn(minor), FadeIn(nums), run_time=0.5 * span)
        self.hold("c03.coarse")

        self.at("c03.example")
        span = self.left("c03.example")
        wbar = Arrow([X(0), y + 0.75, 0], [X(-13), y + 0.75, 0], buff=0, color=NEG, stroke_width=5, tip_length=0.2)
        wlab = math("w = -13", 34, NEG).next_to(wbar, UP, buff=0.12)
        mark = Line([X(-13), y - 0.25, 0], [X(-13), y + 0.6, 0], color=NEG, stroke_width=3)
        self.play(GrowArrow(wbar), FadeIn(wlab), run_time=0.5 * span)
        self.play(Create(mark), run_time=0.3 * span)

        grid = VGroup()
        cell = None
        boxes = VGroup()
        prev = None
        for i, (u, k) in enumerate(zip(UNITS, ROUNDED)):
            cue = f"c03.u{u}"
            self.at(cue)
            span = self.left(cue)
            new = VGroup(*[Line([X(v), y - 0.3, 0], [X(v), y + 0.3, 0], color=INK, stroke_width=4) for v in range(-16, 1, u) if v not in prev_ticks(prev)])
            lo = (-13 // u) * u
            c = Rectangle(width=0.75 * u, height=0.6, color=HI, stroke_width=2, fill_color=HI, fill_opacity=0.3).move_to([(X(lo) + X(lo + u)) / 2, y, 0])
            box = unit_box(u, k, -1.4).move_to([BOX_X[i], -1.4, 0])
            anims = [LaggedStart(*[GrowFromCenter(t) for t in new], lag_ratio=0.05)] if len(new) else []
            anims.append(FadeIn(c) if cell is None else Transform(cell, c))
            self.play(*anims, run_time=0.3 * span)
            if cell is None:
                cell = c
            grid.add(*new)
            prev = u
            src = cell.copy()
            self.play(FadeIn(box[0]), FadeIn(box[1]), ReplacementTransform(src, box[2]), run_time=0.35 * span)
            boxes.add(box)
        self.boxes = boxes

        # the pattern: double, and add a bit
        self.at("c03.pattern")
        span = self.left("c03.pattern")
        arrows, twice, plus = VGroup(), VGroup(), VGroup()
        for i in range(4):
            a = Arrow(boxes[i][0].get_right(), boxes[i + 1][0].get_left(), buff=0.06, color=INK, stroke_width=3, tip_length=0.15, max_tip_length_to_length_ratio=0.4)
            arrows.add(a)
            twice.add(math(r"\times 2", 28).next_to(a, UP, buff=0.12))
            plus.add(math(f"+{BITS[i]}", 28).next_to(a, DOWN, buff=0.12))
        self.play(LaggedStart(*[AnimationGroup(GrowArrow(a), FadeIn(t), FadeIn(p)) for a, t, p in zip(arrows, twice, plus)], lag_ratio=0.35), run_time=0.75 * span)

        self.at("c03.bit")
        span = self.left("c03.bit")
        f = mt("-13", "=", r"-1\cdot 16", "+", r"0", r"\cdot 8", "+", "0", r"\cdot 4", "+", "1", r"\cdot 2", "+", "1", r"\cdot 1", size=38).move_to([0, -3.0, 0])
        f[0].set_color(NEG)
        for j in (4, 7, 10, 13):
            f[j].set_color(HI)
        self.play(plus.animate.set_color(HI), run_time=0.2 * span)
        self.play(Write(f), run_time=0.5 * span)
        self.hold("c03.bit")
        self.play(FadeOut(VGroup(head, axis, minor, nums, wbar, wlab, mark, grid, cell, f, plus)), run_time=0.4)
        self.arrows, self.twice = arrows, twice

    # -- doubled prices and corrections ---------------------------------------------
    def corrections(self):
        boxes, arrows, twice = self.boxes, self.arrows, self.twice
        self.at("c03.double")
        span = self.left("c03.double")
        row = VGroup(boxes, arrows, twice)
        self.play(row.animate.shift(2.6 * UP), run_time=0.25 * span)
        head = tex("old prices, doubled, are almost right", 38).move_to([0, 3.1, 0])
        ptw = VGroup(*[math(r"p \times 2", 26, PRICE).move_to(t) for t in twice])
        self.play(FadeIn(head), ReplacementTransform(twice, ptw), arrows.animate.set_color(PRICE), run_time=0.4 * span)
        self.twice = ptw

        self.at("c03.correction")
        span = self.left("c03.correction")
        corr = VGroup()
        for i in range(1, 5):
            r = RoundedRectangle(width=1.9, height=0.75, corner_radius=0.12, color=PRICE, stroke_width=3)
            r.move_to([BOX_X[i], -0.35, 0])
            corr.add(VGroup(r, tex("correction", 26, PRICE).move_to(r)))
        first = tex("find prices", 26, DIM).move_to([BOX_X[0], -0.35, 0])
        links = VGroup(*[Line(boxes[i][0].get_bottom(), corr[i - 1][0].get_top(), color=PRICE, stroke_width=2) for i in range(1, 5)])
        self.play(LaggedStart(*[FadeIn(c, shift=0.1 * DOWN) for c in corr], lag_ratio=0.2), Create(links), FadeIn(first), run_time=0.7 * span)

        self.at("c03.count")
        span = self.left("c03.count")
        mult = mt(r"\text{first: } w \;\to\; 2^{\sigma} w", r",\qquad 2^{\sigma} > 2n", size=38).move_to([0, -1.6, 0])
        why = tex("room for an adjustment", 28, DIM).next_to(mult, DOWN, buff=0.2)
        self.play(FadeIn(mult, shift=0.1 * UP), run_time=0.2 * span)
        self.play(FadeIn(why), run_time=0.15 * span)
        brace = Brace(VGroup(boxes, corr), DOWN, buff=0.1, color=DIM).next_to(why, DOWN, buff=0.25)
        brace.stretch_to_fit_width(VGroup(boxes, corr).width)
        brace.set_x(0)
        cnt = math(r"\approx \log(nW) \text{ scales, as many corrections}", 34, PRICE).next_to(brace, DOWN, buff=0.15)
        self.wait(0.15 * span)
        self.play(GrowFromCenter(brace), Write(cnt), run_time=0.3 * span)
        self.hold("c03.count")
        self.play(FadeOut(VGroup(mult, why, brace, cnt, head)), run_time=0.4)
        self.corr, self.first, self.links = corr, first, links

    # -- the adjustment, and restricted costs -----------------------------------------
    def adjustment(self):
        boxes = self.boxes
        self.at("c03.plus2")
        span = self.left("c03.plus2")
        head = tex(r"adjustment: add $2$ to every rounded weight", 38).move_to([0, 3.1, 0])
        self.play(FadeIn(head), run_time=0.2 * span)
        adds = []
        for b, k in zip(boxes, ROUNDED):
            new = mt(str(k), "+2", size=38).move_to(b[2])
            new[0].set_color(NEG)
            new[1].set_color(HI)
            adds.append(Transform(b[2], new))
        self.play(LaggedStart(*adds, lag_ratio=0.15), run_time=0.5 * span)

        self.at("c03.coarsest")
        span = self.left("c03.coarsest")
        l1 = tex("the first unit is coarser than every negative weight:", 32).move_to([0, -1.7, 0])
        l2 = math(r"\text{rounded} \ge -1, \qquad -1 + 2 = 1 \ge 0", 38).next_to(l1, DOWN, buff=0.3)
        ok = tex("zero prices work", 26, LEAF).move_to(self.first)
        self.play(boxes[0][0].animate.set_color(HI), FadeIn(l1, shift=0.1 * UP), run_time=0.2 * span)
        self.play(Write(l2), run_time=0.3 * span)
        self.play(ReplacementTransform(self.first, ok), Circumscribe(ok, color=LEAF), run_time=0.3 * span)
        self.hold("c03.coarsest")
        self.clear()

        self.at("c03.two")
        span = self.left("c03.two")
        head = tex("with the adjustment, a correction is easier", 40).move_to([0, 3.1, 0])
        c1 = card(r"every edge costs at least $-2$", "1")
        c2 = card(r"every closed walk costs at least\\its number of edges", "2")
        c1.move_to([-3.4, 1.6, 0])
        c2.move_to([3.4, 1.6, 0])
        self.play(Write(head), run_time=0.3 * span)
        self.play(Create(c1[0]), Create(c2[0]), FadeIn(c1[1]), FadeIn(c2[1]), run_time=0.4 * span)

        self.at("c03.p1")
        self.play(Write(c1[2]), run_time=self.fit("c03.p1", 0.6, 1.2))

        self.at("c03.p1why")
        span = self.left("c03.p1why")
        steps = [
            (["c", r"\ge 0"], "before the step"),
            (["2c"], "doubled"),
            (["2c", "-2"], r"the $+2$ is added only once"),
            (["2c", "-2", r"+\,\text{bit}"], r"the new bit: $0$ or $1$"),
        ]
        cx, fy, ny = -3.4, 0.0, -0.8
        f = mt(*steps[0][0], size=44).move_to([cx, fy, 0])
        n = tex(steps[0][1], 30, DIM).move_to([cx, ny, 0])
        self.play(FadeIn(f), FadeIn(n), run_time=0.1 * span)
        self.wait(0.12 * span)
        for parts, note in steps[1:]:
            f2 = mt(*parts, size=44).move_to([cx, fy, 0])
            if len(parts) > 1:
                f2[1].set_color(HI)
            n2 = tex(note, 30, DIM).move_to([cx, ny, 0])
            self.play(TransformMatchingTex(f, f2), FadeTransform(n, n2), run_time=0.13 * span)
            self.wait(0.12 * span)
            f, n = f2, n2

        self.at("c03.p1end")
        span = self.left("c03.p1end")
        f2 = mt("2c", "-2", r"+\,\text{bit}", r"\ge -2", size=44).move_to([cx, fy, 0])
        f2[1].set_color(HI)
        f2[3].set_color(LEAF)
        why = math(r"c \ge 0,\ \ \text{bit} \ge 0", 30, DIM).move_to([cx, ny, 0])
        self.play(TransformMatchingTex(f, f2), FadeTransform(n, why), run_time=0.35 * span)
        self.play(Indicate(c1[2], color=LEAF, scale_factor=1.05), run_time=0.35 * span)
        left = VGroup(f2, why)

        self.at("c03.p2")
        self.play(Write(c2[2]), run_time=self.fit("c03.p2", 0.4, 1.6))

        self.at("c03.p2why")
        span = self.left("c03.p2why")
        lines = VGroup(
            tex(r"its weight is $\ge 0$ (no negative cycle)", 28),
            tex(r"rounding down: loses $< 1$ per edge", 28),
            tex(r"adjustment: $+2$ per edge", 28),
        ).arrange(DOWN, buff=0.3, aligned_edge=LEFT).move_to([3.4, -0.55, 0])
        lines[2].set_color(HI)
        for ln in lines:
            self.play(FadeIn(ln, shift=0.1 * UP), run_time=0.2 * span)
        concl = math(r"\Rightarrow\ \text{cost} \ge \text{number of edges}", 32, LEAF).next_to(lines, DOWN, buff=0.35)
        self.play(FadeIn(concl), run_time=0.15 * span)
        right = VGroup(lines, concl)

        self.at("c03.restricted")
        span = self.left("c03.restricted")
        br = Brace(VGroup(c1, c2), DOWN, buff=0.15, color=HI)
        name = tex("restricted costs", 48, HI).next_to(br, DOWN, buff=0.2)
        self.play(FadeOut(left), FadeOut(right), run_time=0.2 * span)
        self.play(GrowFromCenter(br), Write(name), run_time=0.45 * span)
        self.hold("c03.restricted")
        self.clear()

        # undoing the adjustment at the end
        self.at("c03.undoadj")
        span = self.left("c03.undoadj")
        head = tex("at the very end, the adjustments are removed", 38).move_to([0, 3.1, 0])
        y = 0.4
        line = Arrow([-6.3, y, 0], [6.3, y, 0], buff=0, color=DIM, stroke_width=2, tip_length=0.18)
        lab = tex("weights of walks, after the first multiplication", 28, DIM).next_to(line, DOWN, buff=0.25).to_edge(RIGHT, buff=0.4)
        xa, xb = -3.6, 2.6
        A = VGroup(Dot([xa, y, 0], radius=0.11, color=INK), tex("one walk", 28).move_to([xa, y + 0.45, 0]))
        B = VGroup(Dot([xb, y, 0], radius=0.11, color=INK), tex("a heavier walk", 28).move_to([xb, y + 0.45, 0]))
        self.play(Write(head), Create(line), FadeIn(lab), run_time=0.15 * span)
        self.play(FadeIn(A), FadeIn(B), run_time=0.1 * span)
        gap = BraceBetweenPoints([xa, y - 0.9, 0], [xb, y - 0.9, 0], DOWN, color=INK)
        gl = math(r"> 2n", 36).next_to(gap, DOWN, buff=0.12)
        self.play(GrowFromCenter(gap), FadeIn(gl), run_time=0.15 * span)
        bar = Rectangle(width=3.6, height=0.22, color=HI, fill_color=HI, fill_opacity=0.6, stroke_width=0).move_to([xa + 1.8, y + 1.15, 0])
        bl = tex(r"adjustments along a path: $< 2n$", 28, HI).next_to(bar, UP, buff=0.15)
        self.play(GrowFromEdge(bar, LEFT), FadeIn(bl), run_time=0.2 * span)
        ok = tex("so they cannot change which walk is cheapest", 32, LEAF).move_to([0, -2.9, 0])
        self.play(FadeIn(ok, shift=0.1 * UP), run_time=0.15 * span)
        self.hold("c03.undoadj")
        self.clear()

    # -- App. B: shared low bits --------------------------------------------------------
    def residues(self):
        self.at("c03.residue")
        span = self.left("c03.residue")
        aside = tex("an aside (Appendix B)", 28, DIM).to_corner(UL, buff=0.4)
        head = tex(r"every walk from $0$ to $v$ weighs $-v$ modulo $16$", 36).move_to([0.6, 3.1, 0])
        y = 0.1
        xs = [-4.0, -2.0, 0.0, 2.0, 4.0]
        rad = 0.26
        nodes = VGroup(*[VGroup(Circle(rad, color=INK, stroke_width=3), math(str(i), 30)).move_to([x, y, 0]) for i, x in enumerate(xs)])

        def arc(i, j, ang, color):
            a, b = nodes[i].get_center(), nodes[j].get_center()
            c = CurvedArrow(a, b, angle=ang, color=color, stroke_width=3, tip_length=0.16)
            c.scale(1 - 2 * (rad + 0.06) / np.linalg.norm(b - a), about_point=(a + b) / 2)
            return c

        fwd = VGroup(*[arc(i, i + 1, -1.1, NEG) for i in range(4)])
        bwd = VGroup(*[arc(i + 1, i, -1.1, INK) for i in range(4)])
        fl = VGroup(*[math("-1", 26, NEG).next_to(a.point_from_proportion(0.5), UP, buff=0.08) for a in fwd])
        bl = VGroup(*[math("1", 26).next_to(a.point_from_proportion(0.5), DOWN, buff=0.08) for a in bwd])
        big = arc(0, 3, -1.9, INK)
        bigl = math("13", 28).next_to(big.point_from_proportion(0.5), UP, buff=0.08)
        c4 = nodes[4].get_center()
        loop = Arc(radius=0.36, start_angle=0.75 * PI, angle=-1.5 * PI, arc_center=c4 + np.array([0.52, 0, 0]), color=INK, stroke_width=3)
        loop.add_tip(tip_length=0.14)
        loopl = math("16", 28).next_to(loop, RIGHT, buff=0.1)
        edges = VGroup(fwd, bwd, big, loop)
        labels = VGroup(fl, bl, bigl, loopl)
        self.play(FadeIn(aside), Write(head), run_time=0.12 * span)
        self.play(FadeIn(nodes), Create(edges), FadeIn(labels), run_time=0.15 * span)
        # path sums along a spanning tree (the edges of weight -1)
        tree = VGroup(*[a.copy().set_color(PRICE).set_stroke(width=6) for a in fwd])
        tl = tex("sums along a spanning tree", 28, PRICE).move_to([-4.3, -1.75, 0])
        f = VGroup(*[math(str(-i), 30, PRICE).move_to([x, -1.2, 0]) for i, x in enumerate(xs)])
        self.play(Create(tree), FadeIn(tl), run_time=0.15 * span)
        self.play(LaggedStart(*[FadeIn(t, shift=0.1 * DOWN) for t in f], lag_ratio=0.3), run_time=0.13 * span)
        # one check of every edge
        chk = math(r"\text{every edge: } f(u) + w - f(v) \equiv 0 \pmod{16}", 32).move_to([0, -2.45, 0])
        others = [*bwd, big, loop]
        self.play(FadeIn(chk), LaggedStart(*[Indicate(e, color=LEAF, scale_factor=1.0) for e in others], lag_ratio=0.15), run_time=0.2 * span)
        g = math("g = 16", 40, HI).move_to([0, -3.25, 0])
        self.play(FadeIn(g, scale=0.8), run_time=0.1 * span)
        self.hold("c03.residue")

        self.at("c03.residue2")
        span = self.left("c03.residue2")
        self.play(FadeOut(VGroup(nodes, edges, labels, tree, tl, f, chk, head)), g.animate.move_to([0, 2.6, 0]), run_time=0.15 * span)
        sc = VGroup(*[Square(0.7, color=PRICE, stroke_width=3) for _ in range(10)]).arrange(RIGHT, buff=0.18).move_to([0, 0.9, 0])
        sl = tex("scales", 30, DIM).next_to(sc, LEFT, buff=0.3)
        self.play(FadeIn(sc), FadeIn(sl), run_time=0.15 * span)
        low = sc[-4:]
        skip = tex("only the shared low bits: skipped", 30, NEG).next_to(low, DOWN, buff=0.35)
        xs_ = VGroup(*[Cross(s, stroke_color=NEG, stroke_width=4, scale_factor=0.7) for s in low])
        self.play(low.animate.set_opacity(0.3), Create(xs_), FadeIn(skip), run_time=0.25 * span)
        before = math(r"\approx \log(nW)", 40, DIM)
        after = math(r"\approx \log(nW/g)", 44, PRICE)
        tail = VGroup(before, math(r"\to", 40, DIM), after).arrange(RIGHT, buff=0.4).move_to([0, -1.9, 0])
        cap = tex("scales", 30, DIM).next_to(tail, DOWN, buff=0.25)
        self.play(FadeIn(tail), FadeIn(cap), run_time=0.25 * span)
        self.hold("c03.residue2")
        self.clear()

    # -- positive length, diameter, short cheapest walks -----------------------------------
    def short_walks(self):
        self.at("c03.diam-intro")
        span = self.left("c03.diam-intro")
        r = tex("restricted costs", 48, HI)
        c = tex("one consequence drives everything that follows", 34)
        VGroup(r, c).arrange(DOWN, buff=0.4)
        self.play(Write(r), run_time=0.3 * span)
        self.play(FadeIn(c, shift=0.1 * UP), run_time=0.3 * span)
        self.hold("c03.diam-intro")
        self.clear()

        self.at("c03.poslen")
        span = self.left("c03.poslen")
        xs = [-4.5, -1.5, 1.5, 4.5]
        pts = VGroup(*[Dot([x, 1.0, 0], radius=0.12, color=INK) for x in xs])
        ws = [3, -2, 1]
        arr = VGroup(*[Arrow(pts[i].get_center(), pts[i + 1].get_center(), buff=0.16, color=NEG if w < 0 else INK, stroke_width=3, tip_length=0.18) for i, w in enumerate(ws)])
        wl = VGroup(*[math(str(w), 36, NEG if w < 0 else INK).next_to(a, UP, buff=0.15) for a, w in zip(arr, ws)])
        cost = math(r"\text{cost} = 3 - 2 + 1 = 2", 40).move_to([0, -0.5, 0])
        pos = mt(r"\text{positive length}", r"= 3 + 1 = 4", size=40).move_to([0, -1.5, 0])
        pos[0].set_color(HI)
        self.play(FadeIn(pts), LaggedStart(*[GrowArrow(a) for a in arr], lag_ratio=0.3), FadeIn(wl), run_time=0.25 * span)
        self.play(FadeIn(cost), run_time=0.15 * span)
        self.play(arr[0].animate.set_color(HI), arr[2].animate.set_color(HI), wl[0].animate.set_color(HI), wl[2].animate.set_color(HI), FadeIn(pos), run_time=0.3 * span)
        self.hold("c03.poslen")
        self.clear()

        # a region, its diameter
        self.at("c03.region")
        span = self.left("c03.region")
        cx, cy = -3.4, -0.5
        reg = RoundedRectangle(width=5.0, height=3.6, corner_radius=0.5, color=INK, stroke_width=3).move_to([cx, cy, 0])
        rl = math("S", 36).move_to(reg.get_corner(UR) + np.array([-0.35, -0.35, 0]))
        inside = [(-5.1, 0.4), (-4.2, -1.4), (-3.3, 0.6), (-2.6, -0.9), (-1.7, 0.2), (-4.6, -0.4), (-3.5, -1.8), (-2.0, -1.6)]
        outside = [(-0.3, 1.0), (-0.4, -1.2), (-0.5, 2.2), (-6.3, 1.6), (-6.3, -1.0), (-6.2, -2.6), (-0.45, -2.1)]
        vin = VGroup(*[Dot([x, y, 0], radius=0.09, color=INK) for x, y in inside])
        vout = VGroup(*[Dot([x, y, 0], radius=0.08, color=DIM) for x, y in outside])
        cap = tex("a region: a set of vertices", 30, DIM).move_to([cx, -2.85, 0])
        self.play(Create(reg), FadeIn(rl), FadeIn(vin), run_time=0.35 * span)
        self.play(FadeIn(vout), FadeIn(cap), run_time=0.25 * span)

        self.at("c03.diam")
        span = self.left("c03.diam")
        a, b = vin[0], vin[4]
        la = math("a", 32, HI).next_to(a, LEFT, buff=0.12)
        lb = math("b", 32, HI).next_to(b, DOWN, buff=0.12)
        path = VMobject(color=HI, stroke_width=4).set_points_smoothly([a.get_center(), np.array([-4.0, 1.9, 0]), np.array([-2.2, 2.4, 0]), np.array([-0.5, 2.2, 0]), np.array([-0.3, 1.0, 0]), b.get_center()])
        tip = Arrow(path.point_from_proportion(0.97), b.get_center(), buff=0.1, color=HI, stroke_width=4, tip_length=0.18, max_tip_length_to_length_ratio=1)
        pl = math(r"\text{positive length} \le \Delta", 30, HI).move_to([-2.6, 2.75, 0])
        defn = VGroup(
            tex(r"diameter $\le \Delta$:", 36, HI),
            tex("from any vertex of the region", 30),
            tex("to any other, possibly through", 30),
            tex("the rest of the graph, with", 30),
            tex(r"positive length $\le \Delta$", 30),
        ).arrange(DOWN, buff=0.18, aligned_edge=LEFT).move_to([3.6, 0.3, 0])
        self.play(a.animate.set_color(HI), b.animate.set_color(HI), FadeIn(la), FadeIn(lb), FadeOut(cap), run_time=0.12 * span)
        self.play(Create(path), FadeIn(tip), run_time=0.25 * span)
        self.play(FadeIn(pl), run_time=0.1 * span)
        self.play(LaggedStart(*[FadeIn(d, shift=0.1 * UP) for d in defn], lag_ratio=0.25), run_time=0.35 * span)
        self.hold("c03.diam")
        self.play(FadeOut(VGroup(path, tip, pl, defn, la, lb)), a.animate.set_color(INK), b.animate.set_color(INK), run_time=0.4)

        # the virtual source
        self.at("c03.virtual")
        span = self.left("c03.virtual")
        src = Circle(0.16, color=PRICE, stroke_width=3).move_to([cx, 2.55, 0])
        sl = tex("extra source", 28, PRICE).next_to(src, RIGHT, buff=0.2)
        legs = VGroup(*[Arrow(src.get_center(), d.get_center(), buff=0.16, color=PRICE, stroke_width=2, tip_length=0.12, max_tip_length_to_length_ratio=0.2).set_opacity(0.7) for d in vin])
        zl = VGroup(math("0", 26, PRICE).move_to(legs[0].point_from_proportion(0.5) + np.array([-0.25, 0.1, 0])), math("0", 26, PRICE).move_to(legs[4].point_from_proportion(0.5) + np.array([0.25, 0.1, 0])))
        txt = VGroup(
            tex("cheapest walks that may", 32),
            tex("start anywhere for free:", 32),
            tex("an extra source, joined to", 32, PRICE),
            tex("every vertex at cost $0$", 32, PRICE),
        ).arrange(DOWN, buff=0.18, aligned_edge=LEFT).move_to([3.6, 1.0, 0])
        self.play(FadeIn(txt[:2]), run_time=0.15 * span)
        self.play(Create(src), FadeIn(sl), run_time=0.1 * span)
        self.play(LaggedStart(*[Create(leg) for leg in legs], lag_ratio=0.1), FadeIn(zl), FadeIn(txt[2:]), run_time=0.35 * span)

        self.at("c03.costs")
        span = self.left("c03.costs")
        c1 = tex("their costs: feasible prices", 32, PRICE)
        c2 = tex(r"each costs $\le 0$:", 32)
        c3 = tex("the empty walk is one of them", 32, DIM)
        more = VGroup(c1, c2, c3).arrange(DOWN, buff=0.22, aligned_edge=LEFT).next_to(txt, DOWN, buff=0.55).align_to(txt, LEFT)
        self.play(FadeIn(c1, shift=0.1 * UP), run_time=0.2 * span)
        self.wait(0.15 * span)
        self.play(FadeIn(c2, shift=0.1 * UP), run_time=0.15 * span)
        self.play(FadeIn(c3, shift=0.1 * UP), Indicate(src, color=HI), run_time=0.2 * span)
        self.hold("c03.costs")
        self.play(FadeOut(VGroup(src, sl, legs, zl, txt, more)), run_time=0.4)

        # close the cheapest walk up
        self.at("c03.close")
        span = self.left("c03.close")
        a, b = vin[5], vin[4]
        la = math("a", 32).next_to(a, LEFT, buff=0.12)
        lb = math("b", 32).next_to(b, DOWN, buff=0.12)
        pi = VMobject(color=PRICE, stroke_width=5).set_points_smoothly([a.get_center(), np.array([-3.9, -1.1, 0]), np.array([-2.6, -0.9, 0]), b.get_center()])
        pi_tip = Arrow(pi.point_from_proportion(0.95), b.get_center(), buff=0.1, color=PRICE, stroke_width=5, tip_length=0.18, max_tip_length_to_length_ratio=1)
        pil = math(r"\pi", 36, PRICE).move_to([-3.2, -1.55, 0])
        bcurve = VMobject().set_points_smoothly([b.get_center(), np.array([-2.0, 1.6, 0]), np.array([-3.2, 2.4, 0]), np.array([-4.4, 1.9, 0]), a.get_center()])
        back = DashedVMobject(bcurve, num_dashes=40, color=HI)
        back_tip = Arrow(bcurve.point_from_proportion(0.93), a.get_center(), buff=0.1, color=HI, stroke_width=4, tip_length=0.18, max_tip_length_to_length_ratio=1)
        bkl = tex("back", 28, HI).move_to([-3.2, 2.8, 0])
        r1 = math(r"\text{cost}(\pi) \le 0", 36, PRICE)
        r2 = math(r"\text{back: positive length} \le \Delta", 36, HI)
        rows = VGroup(r1, r2).arrange(DOWN, buff=0.3, aligned_edge=LEFT).move_to([3.4, 2.3, 0]).align_to(np.array([0.6, 0, 0]), LEFT)
        self.play(FadeIn(la), FadeIn(lb), Create(pi), FadeIn(pi_tip), FadeIn(pil), run_time=0.25 * span)
        self.play(FadeIn(r1), run_time=0.15 * span)
        self.play(Create(back), FadeIn(back_tip), FadeIn(bkl), FadeIn(r2), run_time=0.35 * span)

        self.at("c03.closed")
        span = self.left("c03.closed")
        r3 = mt(r"\text{closed walk: cost} \le \Delta", r"\ \Rightarrow\ \le \Delta \text{ edges}", size=36).next_to(rows, DOWN, buff=0.5).align_to(rows, LEFT)
        r3n = tex("(property 2)", 26, DIM).next_to(r3[1], DOWN, buff=0.1).align_to(r3[1], RIGHT)
        self.play(FadeIn(r3[0], shift=0.1 * UP), run_time=0.3 * span)
        self.play(FadeIn(r3[1], shift=0.1 * UP), FadeIn(r3n), run_time=0.3 * span)

        self.at("c03.fewer")
        span = self.left("c03.fewer")
        r5 = mt(r"\text{back} \ge 1 \text{ edge}", r"\ \Rightarrow\ \text{edges}(\pi) < \Delta", size=36).next_to(r3n, DOWN, buff=0.2).align_to(rows, LEFT)
        r5[0].set_color(HI)
        self.play(Indicate(back, color=HI), FadeIn(r5[0], shift=0.1 * UP), run_time=0.4 * span)
        self.play(FadeIn(r5[1], shift=0.1 * UP), run_time=0.3 * span)

        self.at("c03.short")
        span = self.left("c03.short")
        r4a = tex(r"every edge costs $\ge -2$ (property 1):", 30, DIM)
        r4 = math(r"\text{pos.\ length}(\pi) \le \text{cost}(\pi) + 2 \cdot \text{edges}(\pi)", 33)
        VGroup(r4a, r4).arrange(DOWN, buff=0.15, aligned_edge=LEFT).next_to(r5, DOWN, buff=0.3).align_to(rows, LEFT)
        self.play(FadeIn(r4a), run_time=0.2 * span)
        self.play(Write(r4), run_time=0.4 * span)

        self.at("c03.punch")
        span = self.left("c03.punch")
        res = tex(r"positive length of a cheapest walk $< 2\Delta$", 38, HI).move_to([3.5, -2.85, 0])
        res.set_x(min(3.5, 6.6 - res.width / 2))
        box = SurroundingRectangle(res, color=HI, buff=0.15)
        self.play(Write(res), Create(box), run_time=self.fit("c03.punch", 0.7, 1.4))
        self.hold("c03.punch")

        self.at("c03.remember")
        span = self.left("c03.remember")
        keep = VGroup(res, box)
        self.play(FadeOut(VGroup(r1, r2, r3, r3n, r4a, r4, reg, rl, vin, vout, la, lb, pi, pi_tip, pil, back, back_tip, bkl)), keep.animate.move_to([0, 0.6, 0]), run_time=0.25 * span)
        m = tex("small diameter: cheapest walks are short,", 36)
        n = tex("counting only their positive part", 36)
        VGroup(m, n).arrange(DOWN, buff=0.2).next_to(keep, DOWN, buff=0.6)
        self.play(FadeIn(m, shift=0.1 * UP), FadeIn(n, shift=0.1 * UP), run_time=0.3 * span)
        self.hold("c03.remember")
        self.clear(0.8)


def prev_ticks(u):
    """The ticks already drawn for the unit u (none before the first unit)."""
    if u is None:
        return set()
    return set(range(-16, 1, u))
