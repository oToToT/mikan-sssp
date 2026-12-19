"""Chapter 9: one division, one chain of merges (Figs. 12, 26, 27)."""

from common import *  # noqa: F403


def node(label: str, w: float = 0.95, h: float = 0.58, fill=CORE_FILL, stroke=CORE, size: float = 30, color=INK) -> VGroup:
    r = RoundedRectangle(width=w, height=h, corner_radius=0.08, stroke_color=stroke, stroke_width=2.5, fill_color=fill, fill_opacity=0.95)
    t = tex(label, size, color).move_to(r)
    return VGroup(r, t)


def link(a: Mobject, b: Mobject, color=DIM, arrow: bool = False, width: float = 2.5) -> VMobject:
    """A line from the bottom of a to the top of b (or an arrow from b up to a)."""
    p, q = a.get_bottom(), b.get_top()
    if arrow:
        return Arrow(q, p, buff=0.06, color=color, stroke_width=width + 1, max_tip_length_to_length_ratio=0.15, tip_length=0.16)
    return Line(p, q, color=color, stroke_width=width)


class Ch09(NarratedScene):
    chapter = "09"

    def construct(self):
        self.ideal()
        self.all_cuts()
        self.division()
        self.depth()
        self.exact()
        self.telescope()
        self.searches()
        self.finish()

    # -- the idealized example (Fig. 12) ---------------------------------------------
    def ideal(self):
        self.at("c09.intro")
        act = tex("Act III", 32, DIM)
        name = tex("One division", 60)
        sub = tex("a second, independent saving", 32, PEEL)
        card = VGroup(act, name, sub).arrange(DOWN, buff=0.3)
        span = self.left("c09.intro")
        self.play(FadeIn(act), Write(name), run_time=min(1.0, span * 0.5))
        self.play(FadeIn(sub, shift=0.1 * UP), run_time=min(0.6, max(self.left("c09.intro") - 0.1, 0.2)))
        self.hold("c09.intro")
        self.play(FadeOut(card), run_time=0.35)

        self.at("c09.ideal")
        span = self.left("c09.ideal")
        cx = -3.4
        root = node("$64$").move_to([cx, 1.7, 0])
        note = tex("idealized: every cut is even and duplicates nothing", 28, DIM).to_edge(DOWN, buff=0.4)
        self.play(FadeIn(root, scale=0.8), FadeIn(note), run_time=span * 0.5)
        self.hold("c09.ideal")

        self.at("c09.split")
        span = self.left("c09.split")
        mids = [node("$32$").move_to([cx + dx, 0.45, 0]) for dx in (-1.6, 1.6)]
        leaves = [node("$16$").move_to([cx + dx, -0.8, 0]) for dx in (-2.4, -0.8, 0.8, 2.4)]
        l1 = VGroup(*[link(root, m) for m in mids])
        l2 = VGroup(*[link(mids[i // 2], leaves[i]) for i in range(4)])
        self.play(Create(l1), *[TransformFromCopy(root, m) for m in mids], run_time=span * 0.35)
        self.play(Create(l2), *[TransformFromCopy(mids[i // 2], leaves[i]) for i in range(4)], run_time=span * 0.35)
        self.hold("c09.split")

        self.at("c09.levels")
        span = self.left("c09.levels")
        t_left = tex("merge at every level", 30).move_to([cx, 2.75, 0])
        a1 = VGroup(*[link(root, m, PRICE, arrow=True) for m in mids])
        a2 = VGroup(*[link(mids[i // 2], leaves[i], PRICE, arrow=True) for i in range(4)])
        s1 = math(r"16+16+16+16 = 64", 32, COST).move_to([2.6, -0.2, 0])
        s2 = math(r"32+32 = 64", 32, COST).move_to([2.6, 1.05, 0])
        per = tex("mass scanned per round, at every level", 28, COST).move_to([2.6, 2.0, 0])
        self.play(FadeIn(t_left), ReplacementTransform(l2, a2), run_time=span * 0.25)
        self.play(FadeIn(s1), Indicate(VGroup(*leaves), color=COST), run_time=span * 0.2)
        self.play(ReplacementTransform(l1, a1), FadeIn(s2), Indicate(VGroup(*mids), color=COST), run_time=span * 0.2)
        self.play(FadeIn(per), run_time=span * 0.15)
        self.hold("c09.levels")

        self.at("c09.direct")
        span = self.left("c09.direct")
        rx = 3.4
        self.play(FadeOut(VGroup(s1, s2, per)), run_time=span * 0.1)
        t_right = tex("merge straight from the leaves", 30).move_to([rx, 2.75, 0])
        root2 = root.copy()
        leaves2 = [lf.copy() for lf in leaves]
        self.play(FadeIn(t_right), root2.animate.move_to([rx, 1.7, 0]), *[lf.animate.move_to(lf.get_center() + (rx - cx) * RIGHT) for lf in leaves2], run_time=span * 0.35)
        a3 = VGroup(*[link(root2, lf, PRICE, arrow=True) for lf in leaves2])
        self.play(Create(a3), run_time=span * 0.25)
        q = math("?", 60, HI).move_to([rx + 2.4, 1.7, 0])
        self.play(FadeIn(q), run_time=span * 0.1)
        self.hold("c09.direct")

        self.at("c09.problem")
        span = self.left("c09.problem")
        # a walk among the four leaves: steps up (to a later leaf) are red
        hop = [(0, 2), (2, 1), (1, 3), (3, 0), (0, 1), (1, 3)]
        walk = VGroup()
        for a, b in hop:
            pa = leaves2[a].get_bottom() + 0.05 * DOWN + (0.15 if a < b else -0.15) * RIGHT
            pb = leaves2[b].get_bottom() + 0.05 * DOWN + (-0.15 if a < b else 0.15) * RIGHT
            up = b > a
            walk.add(CurvedArrow(pa, pb, angle=1.5 if pa[0] < pb[0] else -1.5, color=NEG if up else INK, stroke_width=3, tip_length=0.14))
        say = tex("four pieces in a row: more ways to step against the order", 28, NEG).to_edge(DOWN, buff=0.4)
        self.play(FadeOut(note), FadeIn(say), run_time=span * 0.12)
        self.play(LaggedStart(*[Create(w) for w in walk], lag_ratio=0.6), run_time=span * 0.6)
        self.hold("c09.problem")
        self.clear()

    # -- remember all the cuts: peels of one width (Fig. 12, right) ------------------
    def all_cuts(self):
        self.at("c09.answer")
        span = self.left("c09.answer")
        xs = [-4.05, -1.35, 1.35, 4.05]
        y = -0.6
        leaves = [node("$16$", w=2.0, h=1.1, size=36).move_to([x, y, 0]) for x in xs]
        bx = [-2.7, 0.0, 2.7]
        root = Dot([0, 2.3, 0], radius=0.12, color=PEEL)
        kids = [Dot([-2.7, 1.25, 0], radius=0.12, color=PEEL), Dot([2.7, 1.25, 0], radius=0.12, color=PEEL)]
        tl = VGroup(
            Line(root.get_center(), kids[0].get_center(), color=DIM, stroke_width=2.5),
            Line(root.get_center(), kids[1].get_center(), color=DIM, stroke_width=2.5),
            *[Line(kids[i // 2].get_center(), leaves[i].get_top(), color=DIM, stroke_width=2.5) for i in range(4)],
        )
        self.play(LaggedStart(*[FadeIn(lf, shift=0.2 * UP) for lf in leaves], lag_ratio=0.15), run_time=span * 0.25)
        lab_h = tex("between the halves", 28, PEEL).next_to(root, RIGHT, buff=0.25)
        lab_q = tex("between the quarters", 28, PEEL).next_to(kids[1], RIGHT, buff=0.25)
        lab_q.shift(0.25 * UP)
        self.play(Create(tl), FadeIn(root), *[FadeIn(k) for k in kids], run_time=span * 0.3)
        self.play(FadeIn(lab_h), FadeIn(lab_q), run_time=span * 0.2)
        self.hold("c09.answer")

        self.at("c09.width")
        span = self.left("c09.width")
        pw = 0.62
        peels = VGroup(*[Rectangle(width=pw, height=1.5, stroke_width=0, fill_color=PEEL, fill_opacity=0.8).move_to([x, y, 0]) for x in bx])
        drops = VGroup(*[DashedLine(d.get_center(), [d.get_x(), y + 0.75, 0], color=PEEL, stroke_width=2.5) for d in (kids[0], root, kids[1])])
        self.bring_to_back(peels)
        self.play(FadeIn(peels), run_time=span * 0.15)
        same = VGroup(*[DoubleArrow([x - pw / 2, y - 1.0, 0], [x + pw / 2, y - 1.0, 0], buff=0, color=PEEL, stroke_width=3, tip_length=0.12, max_tip_length_to_length_ratio=0.3) for x in bx])
        st = tex("the same width for every cut", 30, PEEL).move_to([0, y - 1.55, 0])
        self.play(FadeIn(same), FadeIn(st), run_time=span * 0.2)
        self.play(Create(drops), run_time=span * 0.15)
        # the root's peel separates {1,2} from {3,4}
        g1 = SurroundingRectangle(VGroup(leaves[0], leaves[1]), color=PRICE, buff=0.1, corner_radius=0.1)
        g2 = SurroundingRectangle(VGroup(leaves[2], leaves[3]), color=MASS, buff=0.1, corner_radius=0.1)
        self.play(Create(g1), Create(g2), Indicate(peels[1], color=HI), run_time=span * 0.25)
        self.play(FadeOut(g1), FadeOut(g2), run_time=max(min(0.4, self.left("c09.width") - 0.1), 0.2))
        self.hold("c09.width")

        self.at("c09.climb")
        span = self.left("c09.climb")
        path = VMobject(color=HI, stroke_width=4).set_points_smoothly([np.array([x, y + 0.36 + dy, 0]) for x, dy in [(-4.6, -0.05), (-3.3, 0.1), (-1.8, -0.08), (-0.5, 0.1), (0.6, -0.07), (2.0, 0.1), (3.2, -0.05), (4.5, 0.08)]])
        tip = Triangle(color=HI, fill_color=HI, fill_opacity=1, stroke_width=0).scale(0.1).rotate(-PI / 2).move_to(path.get_end())
        self.play(Create(path), run_time=span * 0.35)
        self.add(tip)
        half = Rectangle(width=pw / 2, height=1.5, stroke_color=HI, stroke_width=4, fill_color=HI, fill_opacity=0.35).move_to([bx[1] + pw / 4, y, 0])
        hl = tex("climbs half a peel of some cut", 30, HI).next_to(st, DOWN, buff=0.25)
        self.play(FadeIn(half), FadeIn(hl), run_time=span * 0.25)
        self.hold("c09.climb")

        self.at("c09.depth")
        span = self.left("c09.depth")
        self.play(FadeOut(VGroup(path, tip, half, hl, st, same, lab_h, lab_q)), run_time=span * 0.1)
        ok = tex(r"rounds depend on the width of the peels", 32, LEAF).move_to([0, -2.2, 0])
        no = tex(r"not on the number of levels", 32, NEG).next_to(ok, DOWN, buff=0.3)
        self.play(FadeIn(ok), Indicate(peels, color=HI), run_time=span * 0.35)
        lv = VGroup(*[tex(f"level {i}", 26, DIM).move_to([-5.6, yy, 0]) for i, yy in ((1, 2.3), (2, 1.25))])
        self.play(FadeIn(no), FadeIn(lv), run_time=span * 0.3)
        self.hold("c09.depth")
        self.clear()

    # -- the division tree (Fig. 26) ---------------------------------------------------
    def division(self):
        self.at("c09.division")
        span = self.left("c09.division")
        par = tex(r"$M=64$, \ $\tau=3$", 30, DIM).to_corner(UL, buff=0.4)
        root = node(r"$(A,A)$, mass $64$", w=3.4, h=0.6, size=28).move_to([-0.8, 2.85, 0])
        p1 = node(r"pad $9$", w=1.4, size=28).move_to([-4.6, 1.5, 0])
        p2 = node(r"pad $10$", w=1.5, size=28).move_to([-2.6, 1.5, 0])
        re = node(r"remainder $47$", w=2.6, size=28).move_to([1.2, 1.5, 0])
        light = tex("light outcome", 26, DIM).move_to([4.5, 2.3, 0])
        h1 = node(r"$19$", w=1.0, size=28).move_to([-0.8, 0.15, 0])
        h2 = node(r"middle $17$", w=1.75, fill=LEAF, stroke=LEAF, size=28).move_to([1.3, -1.2, 0])
        h2[0].set_fill(opacity=0.35)
        h3 = node(r"$12$", w=1.0, size=28).move_to([3.3, 0.15, 0])
        heavy = tex("heavy outcome", 26, DIM).move_to([5.3, 0.85, 0])
        lx = [(-5.2, 4, p1), (-4.4, 5, p1), (-3.15, 5, p2), (-2.35, 6, p2), (-1.6, 7, h1), (-0.85, 7, h1), (-0.1, 6, h1), (2.9, 6, h3), (3.7, 7, h3)]
        leaves = [node(f"${m}$", w=0.62, fill=CORE, stroke=CORE, size=28).move_to([x, -1.2, 0]) for x, m, _ in lx]
        for lf in leaves:
            lf[0].set_fill(CORE_FILL, opacity=0.95).set_stroke(SKIN)
        e1 = VGroup(*[link(root, c) for c in (p1, p2, re)])
        e2 = VGroup(*[link(re, c) for c in (h1, h2, h3)])
        e3 = VGroup(*[link(par_, lf) for (_, _, par_), lf in zip(lx, leaves)])
        self.play(FadeIn(par), FadeIn(root, shift=0.2 * DOWN), run_time=span * 0.15)
        self.play(Create(e1), *[TransformFromCopy(root, c) for c in (p1, p2, re)], FadeIn(light), run_time=span * 0.22)
        self.play(Create(e2), *[TransformFromCopy(re, c) for c in (h1, h2, h3)], FadeIn(heavy), run_time=span * 0.22)
        self.play(Create(e3), *[TransformFromCopy(par_, lf) for (_, _, par_), lf in zip(lx, leaves)], run_time=span * 0.22)
        cap = math(r"\le M/2^\tau = 8", 30, INK).move_to([-4.9, -2.0, 0])
        self.play(FadeIn(cap), run_time=max(min(0.6, self.left("c09.division") - 0.1), 0.2))
        self.hold("c09.division")

        self.at("c09.names")
        span = self.left("c09.names")
        dv = tex("a division", 36, HI).next_to(par, DOWN, buff=0.2, aligned_edge=LEFT)
        br = BraceBetweenPoints([-5.6, -1.6, 0], [4.1, -1.6, 0], DOWN, color=DIM)
        bt = tex(r"its leaves: small ones (gray, mass $\le 8$) and one compact leaf (green)", 28).next_to(br, DOWN, buff=0.12)
        self.play(FadeOut(cap), Write(dv), run_time=span * 0.3)
        self.play(FadeIn(br), FadeIn(bt), run_time=span * 0.4)
        self.hold("c09.names")

        self.at("c09.once")
        span = self.left("c09.once")
        allv = leaves[:7] + [h2] + leaves[7:]
        allv.sort(key=lambda m: m.get_x())
        self.play(*[m[0].animate.set_stroke(PRICE, width=4) for m in allv], FadeOut(VGroup(br, bt)), run_time=span * 0.25)
        solved = tex("solve the leaves", 30, PRICE).move_to([-3.4, -2.3, 0])
        self.play(FadeIn(solved), run_time=span * 0.08)
        gaps = VGroup()
        for a, b in zip(allv[:-1], allv[1:]):
            mid = (a.get_right()[0] + b.get_left()[0]) / 2
            gaps.add(Rectangle(width=0.14, height=0.8, stroke_width=0, fill_color=PEEL, fill_opacity=0.95).move_to([mid, -1.2, 0]))
        st1 = tex("1. merge on the union of all the peels", 30, PEEL).move_to([0, -2.9, 0])
        st2 = tex("2. merge on the whole set", 30, PRICE).move_to([0, -3.45, 0])
        self.play(FadeIn(gaps), FadeIn(st1), run_time=span * 0.2)
        whole = SurroundingRectangle(VGroup(*allv), color=PRICE, buff=0.15, corner_radius=0.15)
        self.play(Create(whole), FadeIn(st2), run_time=span * 0.22)
        self.hold("c09.once")

        self.at("c09.buy")
        span = self.left("c09.buy")
        buy = math(r"\text{one merge buys } \tau = 3 \text{ halvings: } 64 \to 32 \to 16 \to 8", 34, HI).move_to([0, -3.15, 0])
        self.play(FadeOut(VGroup(st1, st2, solved)), run_time=span * 0.12)
        self.play(Write(buy), run_time=span * 0.5)
        self.hold("c09.buy")
        self.clear()

    # -- how deep a division can go -----------------------------------------------------
    def depth(self):
        def tower(n: int, x: float, color) -> VGroup:
            g = VGroup()
            for i in range(n):
                k = 2**i if i < 4 else 16
                w = 3.2 / k
                row = VGroup(*[RoundedRectangle(width=w * 0.84, height=0.3, corner_radius=0.05, stroke_width=1.5, stroke_color=color, fill_color=CORE_FILL, fill_opacity=0.9).move_to([x - 1.6 + w * (j + 0.5), 1.9 - 0.42 * i, 0]) for j in range(k)])
                g.add(row)
            return g

        self.at("c09.credit-duong")
        span = self.left("c09.credit-duong")
        dl = tex("Duong", 36).move_to([-3.3, 2.9, 0])
        ds = tex("padded cuts", 28, DIM).next_to(dl, DOWN, buff=0.15)
        dt = tower(3, -3.3, SKIN)
        dd = math(r"\approx \log\log n \text{ levels}", 34, SKIN).move_to([-3.3, -2.2, 0])
        self.play(FadeIn(dl), FadeIn(ds), run_time=span * 0.2)
        self.play(LaggedStart(*[FadeIn(r, shift=0.15 * DOWN) for r in dt], lag_ratio=0.4), run_time=span * 0.35)
        self.play(FadeIn(dd), run_time=span * 0.2)
        self.hold("c09.credit-duong")

        self.at("c09.deeper")
        span = self.left("c09.deeper")
        ml = VGroup(mikan(0.2, face=False), tex("Mikan", 36, PEEL)).arrange(RIGHT, buff=0.15).move_to([3.3, 2.9, 0])
        ms = tex("peels: the merge stays cheap", 28, DIM).next_to(ml, DOWN, buff=0.15)
        mt = tower(9, 3.3, PEEL)
        md = math(r"\approx \sqrt{\log n / \log\log n} \text{ levels}", 34, PEEL).move_to([3.3, -2.2, 0]).shift(0.0 * DOWN)
        self.play(FadeIn(ml), FadeIn(ms), run_time=span * 0.15)
        self.play(LaggedStart(*[FadeIn(r, shift=0.15 * DOWN) for r in mt], lag_ratio=0.35), run_time=span * 0.45)
        md.move_to([3.3, -2.35, 0])
        self.play(FadeIn(md), run_time=span * 0.2)
        self.hold("c09.deeper")
        self.clear()

    # -- exact parts --------------------------------------------------------------------
    def exact(self):
        self.at("c09.exact")
        span = self.left("c09.exact")
        cols = [PRICE, MASS, COST, HI]
        xs = [-4.65 + 3.1 * i for i in range(4)]
        y0 = 1.0
        boxes, owners, copies = VGroup(), [], VGroup()
        for i, x in enumerate(xs):
            boxes.add(RoundedRectangle(width=2.9, height=1.5, corner_radius=0.15, stroke_color=DIM, stroke_width=2.5).move_to([x, y0, 0]))
            g = VGroup(*[Dot([x - 0.6 + 0.55 * c, y0 + 0.3 - 0.6 * r, 0], radius=0.09, color=cols[i]) for c in range(4) for r in range(2)])
            owners.append(g)
            if i > 0:
                for r in range(2):
                    copies.add(Dot([x - 1.15, y0 + 0.3 - 0.6 * r, 0], radius=0.09, color=cols[i - 1]).set_opacity(0.35))
        head = tex("the leaves overlap in skins", 32).move_to([0, 2.6, 0])
        self.play(FadeIn(boxes), *[FadeIn(g) for g in owners], FadeIn(head), run_time=span * 0.35)
        self.play(FadeIn(copies), run_time=span * 0.25)
        cp = tex("faint: a copy in a skin", 26, DIM).move_to([0, -0.15, 0])
        self.play(FadeIn(cp), run_time=max(min(0.5, self.left("c09.exact") - 0.1), 0.2))
        self.hold("c09.exact")

        self.at("c09.exact2")
        span = self.left("c09.exact2")
        own = tex("every vertex is owned by exactly one leaf", 30).move_to([0, -0.8, 0])
        self.play(FadeIn(own), Indicate(VGroup(*owners), scale_factor=1.15), run_time=span * 0.25)
        lows = []
        for i, g in enumerate(owners):
            lows.append(g.copy())
        self.play(*[lw.animate.shift(3.1 * DOWN) for lw in lows], copies.animate.set_opacity(0.15), run_time=span * 0.3)
        parts = VGroup(*[SurroundingRectangle(lw, color=cols[i], buff=0.18, corner_radius=0.12) for i, lw in enumerate(lows)])
        pt = tex("exact parts: a partition of the set", 30, LEAF).move_to([0, -3.35, 0])
        self.play(Create(parts), FadeIn(pt), run_time=span * 0.25)
        self.hold("c09.exact2")
        self.clear()

    # -- skins and peels telescope (Fig. 27) -----------------------------------------
    def telescope(self):
        self.at("c09.cost-q")
        span = self.left("c09.cost-q")
        bits = [(0.0, 2.58, "1", r"64\to40", "0.68"), (2.58, 5.85, "2", r"40\to22", "0.86"), (5.85, 11.4, "3", r"22\to8", "1.46")]
        x0, yb = -6.3, -0.1
        # first a stack of levels, each with its own orange slice
        stack = VGroup()
        for k, (a, b, lv, _, _) in enumerate(bits):
            row = VGroup(
                Rectangle(width=3.0, height=0.6, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.95),
                tex(f"level {lv}", 26),
            )
            row[1].move_to(row[0])
            sl = Rectangle(width=0.75, height=0.3, stroke_color=PEEL, stroke_width=2, fill_color=PEEL, fill_opacity=0.6)
            sl.next_to(row[0], RIGHT, buff=0.3)
            stack.add(VGroup(row, sl).move_to([-1.5, 1.6 - 1.0 * k, 0]))
        head = tex("a division has many levels: do the skins and peels pile up?", 32).to_edge(UP, buff=0.4)
        self.play(FadeIn(head), LaggedStart(*[FadeIn(s, shift=0.2 * DOWN) for s in stack], lag_ratio=0.3), run_time=span * 0.45)
        pile = VGroup(*[s[1].copy() for s in stack])
        tgt = VGroup(*[Rectangle(width=0.75, height=0.3, stroke_color=PEEL, stroke_width=2, fill_color=PEEL, fill_opacity=0.6).move_to([3.6, -1.3 + 0.32 * k, 0]) for k in range(3)])
        q = math("?", 56, HI).move_to([4.5, -0.95, 0])
        self.play(*[Transform(p, t) for p, t in zip(pile, tgt)], FadeIn(q), run_time=span * 0.35)
        self.hold("c09.cost-q")

        self.at("c09.telescope")
        span = self.left("c09.telescope")
        grays, oranges, lbls = VGroup(), VGroup(), VGroup()
        for a, b, lv, mm, bb in bits:
            g = Rectangle(width=b - a, height=1.2, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.95).move_to([x0 + (a + b) / 2, yb, 0])
            t = VGroup(tex(f"level {lv}", 24), math(mm, 26), tex(f"${bb}$ bits", 24)).arrange(DOWN, buff=0.06).move_to(g)
            o = Rectangle(width=0.25 * (b - a), height=0.3, stroke_color=PEEL, stroke_width=2, fill_color=PEEL, fill_opacity=0.6).move_to([x0 + a + 0.125 * (b - a), yb + 0.85, 0])
            grays.add(g)
            lbls.add(t)
            oranges.add(o)
        leg = VGroup(
            VGroup(Square(0.28, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1), tex("local credit: the bits a level's children lose", 26)).arrange(RIGHT, buff=0.15),
            VGroup(Square(0.28, stroke_width=0, fill_color=PEEL, fill_opacity=0.6), tex("its skins and peels, paid from those bits", 26, PEEL)).arrange(RIGHT, buff=0.15),
        ).arrange(DOWN, buff=0.18, aligned_edge=LEFT).move_to([0, 2.35, 0])
        self.play(FadeOut(head), FadeOut(q), FadeOut(pile), ReplacementTransform(VGroup(*[s[0][0] for s in stack]), grays),
                  ReplacementTransform(VGroup(*[s[0][1] for s in stack]), lbls), ReplacementTransform(VGroup(*[s[1] for s in stack]), oranges), run_time=span * 0.4)
        self.play(FadeIn(leg), run_time=span * 0.3)
        self.hold("c09.telescope")

        self.at("c09.telescope2")
        span = self.left("c09.telescope2")
        br = BraceBetweenPoints([x0, yb - 0.7, 0], [x0 + 11.4, yb - 0.7, 0], DOWN, color=INK)
        bt = tex(r"$\lg(64/8) = 3$ bits: the credit of the leaf, per unit of mass", 30).next_to(br, DOWN, buff=0.12)
        self.play(FadeIn(br), FadeIn(bt), run_time=span * 0.4)
        self.hold("c09.telescope2")

        self.at("c09.telescope3")
        span = self.left("c09.telescope3")
        one = Rectangle(width=0.25 * 11.4, height=0.3, stroke_color=PEEL, stroke_width=2, fill_color=PEEL, fill_opacity=0.6)
        one.move_to([x0 + 0.125 * 11.4, -2.35, 0])
        parts = oranges.copy()
        tgt, acc = VGroup(), 0.0
        for o in oranges:
            w = o.width
            tgt.add(o.copy().move_to([x0 + acc + w / 2, -2.35, 0]))
            acc += w
        self.play(*[Transform(p, t) for p, t in zip(parts, tgt)], run_time=span * 0.35)
        same = tex("= the skins and peels of one cut with the same credit", 28, PEEL).next_to(one, RIGHT, buff=0.3)
        self.play(FadeIn(one), FadeOut(parts), FadeIn(same), run_time=span * 0.3)
        self.hold("c09.telescope3")
        self.clear()

    # -- searches at every level, and the queue -----------------------------------
    def searches(self):
        self.at("c09.searches")
        span = self.left("c09.searches")
        n = 5
        rows = VGroup(*[Rectangle(width=8.4, height=0.42, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.6).move_to([-0.6, 2.1 - 0.62 * i, 0]) for i in range(n)])
        lv = VGroup(*[tex(f"level {i + 1}", 26, DIM).next_to(rows[i], LEFT, buff=0.25) for i in range(n)])
        head = tex("searches at every level, over about the whole mass", 30, PRICE).to_edge(UP, buff=0.35)
        self.play(FadeIn(rows), FadeIn(lv), FadeIn(head), run_time=span * 0.25)
        sweeps = VGroup(*[Rectangle(width=8.4, height=0.42, stroke_width=0, fill_color=PRICE, fill_opacity=0.55).move_to(r) for r in rows])
        self.play(LaggedStart(*[GrowFromEdge(s, LEFT) for s in sweeps], lag_ratio=0.25), run_time=max(self.left("c09.searches") - 0.1, 0.3))

        self.at("c09.searches2")
        span = self.left("c09.searches2")
        br = BraceBetweenPoints(rows[0].get_corner(UR) + 0.15 * RIGHT, rows[-1].get_corner(DR) + 0.15 * RIGHT, RIGHT, color=INK)
        bt = math(r"\tau", 40).next_to(br, RIGHT, buff=0.15)
        cost = tex(r"$\approx \tau$ searches per unit of mass", 34, COST).move_to([0, -1.15, 0])
        self.play(FadeIn(br), FadeIn(bt), run_time=span * 0.3)
        self.play(Write(cost), run_time=span * 0.45)
        self.hold("c09.searches2")

        self.at("c09.queue")
        span = self.left("c09.queue")
        keys = [3, 5, 8, 12, 14]
        q = VGroup(*[VGroup(Square(0.6, stroke_color=PRICE, stroke_width=2.5, fill_color=BG, fill_opacity=1), math(str(k), 30)) for k in keys]).arrange(RIGHT, buff=0.12)
        for b in q:
            b[1].move_to(b[0])
        q.move_to([-1.2, -2.5, 0])
        ql = tex("priority queue", 28, PRICE).next_to(q, LEFT, buff=0.3)
        self.play(FadeIn(q), FadeIn(ql), run_time=span * 0.15)
        for k in range(3):
            self.play(q[k].animate.shift(0.8 * UP).set_opacity(0), *[b.animate.shift(0.72 * LEFT) for b in q[k + 1 :]], run_time=span * 0.1)
        mk = mikan(0.45).move_to([4.8, -2.5, 0])
        trick = tex("a neat little trick", 30, PEEL).next_to(mk, UP, buff=0.2)
        self.play(FadeIn(mk, shift=0.3 * UP), FadeIn(trick), run_time=span * 0.2)
        self.hold("c09.queue")
        self.clear(0.8)
