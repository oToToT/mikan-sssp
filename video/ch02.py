"""Chapter 2: walks, distances, prices and feasible potentials (Fig. 4)."""

from common import *  # noqa: F403

# The toy graph of Fig. 4, drawn on the left half so that sums fit on the right.
POS = {"s": [-5.8, -0.5], "v1": [-3.3, 0.8], "v2": [-3.3, -1.8], "v3": [-0.8, 0.8]}
EDGES = [("s", "v1", 2), ("s", "v2", 5), ("v2", "v1", -4), ("v1", "v3", 1)]
# where each weight sits relative to the middle of its edge (as in Fig. 4)
WOFF = {("s", "v1"): [-0.2, 0.3], ("s", "v2"): [-0.25, -0.3], ("v2", "v1"): [0.32, 0], ("v1", "v3"): [0, 0.28]}


def mt(*parts, size: float = 36, color=INK) -> MathTex:
    """Math in several parts, so that the parts can be colored and matched."""
    return MathTex(*parts, font_size=size, color=color, tex_template=TEX)


def toy(pos=POS, edges=EDGES, size: float = 34, scale: float = 1.0) -> WGraph:
    g = WGraph(pos, edges, label_dir={"s": LEFT, "v2": DOWN}, size=size)
    for k, off in WOFF.items():
        if k in g.w:
            g.w[k].move_to(g.e[k].point_from_proportion(0.5) + scale * np.array([*off, 0]))
    return g


def price_tag(g: WGraph, k: str, s: str, size: float = 30) -> MathTex:
    """A blue price tag in the place Fig. 4 gives it: above, but below v2."""
    t = math(s, size, PRICE)
    if k == "s":
        t.next_to(g.v[k], UP, buff=0.18)
    elif k == "v2":
        t.next_to(g.name[k], DOWN, buff=0.1)
    else:
        t.next_to(g.name[k], UP, buff=0.1)
    return t


def strike(m: Mobject, color=HI) -> Line:
    return Line(m.get_corner(DL) + 0.04 * (DL), m.get_corner(UR) + 0.04 * UR, color=color, stroke_width=4)


class Ch02(NarratedScene):
    chapter = "02"

    def construct(self):
        self.walks()
        self.johnson()
        self.telescope()
        self.good_prices()
        self.where()
        self.feasible()
        self.finish()

    def fit(self, cue: str, share: float = 1.0, most: float = 1.0) -> float:
        """A run time that takes at most this share of what is left of the line."""
        return max(0.2, min(most, share * self.left(cue)))

    def hl(self, g: WGraph, keys, color=HI) -> VGroup:
        return VGroup(*[g.e[k].copy().set_color(color).set_stroke(width=6) for k in keys])

    # -- walks and distances ----------------------------------------------------
    def walks(self):
        self.at("c02.walk")
        act = VGroup(tex("Act I", 34, DIM), tex("The framework", 66)).arrange(DOWN, buff=0.3)
        self.play(FadeIn(act, shift=0.2 * UP), run_time=self.fit("c02.walk", 0.5, 0.8))
        self.hold("c02.walk")

        self.at("c02.walkdef")
        span = self.left("c02.walkdef")
        g = toy()
        self.g = g
        self.play(FadeOut(act, shift=0.3 * UP), run_time=0.08 * span)
        self.play(Create(g), run_time=0.27 * span)
        token = Dot(g.v["s"].get_center(), radius=0.15, color=HI)
        phrase = tex("a walk: edge after edge, vertices may repeat", 30, DIM).to_edge(DOWN, buff=0.45)
        self.play(FadeIn(token, scale=0.5), FadeIn(phrase, shift=0.1 * UP), run_time=0.12 * span)
        path = self.hl(g, [("s", "v2"), ("v2", "v1"), ("v1", "v3")])
        for e, k in zip(path, ["v2", "v1", "v3"]):
            self.play(Create(e), token.animate.move_to(g.v[k]), run_time=0.14 * span)
        self.hold("c02.walkdef")

        self.at("c02.dist")
        span = self.left("c02.dist")
        d = math(r"\mathrm{dist}(v) = \min_{\text{walks } s \to v} \text{weight}", 38).move_to([3.5, 1.6, 0])
        d[0][0:7].set_color(PRICE)
        w1 = mt(r"s\,v_1\,v_3:", r"\;\; 2+1=3", size=34).move_to([3.5, 0.4, 0])
        w2 = mt(r"s\,v_2\,v_1\,v_3:", r"\;\; 5-4+1=2", size=34).next_to(w1, DOWN, buff=0.35)
        for w in (w1, w2):
            w[0].set_color(DIM)
        w2.align_to(w1, RIGHT)
        res = math(r"\mathrm{dist}(v_3) = 2", 40, PRICE).next_to(w2, DOWN, buff=0.55).set_x(3.5)
        self.play(Write(d), run_time=0.25 * span)
        self.play(FadeIn(w1, shift=0.1 * UP), run_time=0.15 * span)
        self.play(FadeIn(w2, shift=0.1 * UP), run_time=0.15 * span)
        self.play(FadeIn(res, scale=0.8), FadeOut(token), run_time=0.15 * span)
        self.hold("c02.dist")
        self.play(FadeOut(VGroup(d, w1, w2, res, path, phrase)), run_time=0.4)

    # -- Johnson's prices -------------------------------------------------------
    def johnson(self):
        g = self.g
        self.at("c02.idea")
        span = self.left("c02.idea")
        head = tex("Johnson's trick", 44).move_to([3.4, 2.9, 0])
        sub = VGroup(tex("change the weights,", 32, DIM), tex("keep the cheapest walks", 32, DIM)).arrange(DOWN, buff=0.15).next_to(head, DOWN, buff=0.35)
        self.play(Write(head), run_time=0.3 * span)
        self.play(FadeIn(sub, shift=0.1 * UP), run_time=0.2 * span)
        self.hold("c02.idea")

        self.at("c02.price")
        span = self.left("c02.price")
        names = {"s": "s", "v1": "v_1", "v2": "v_2", "v3": "v_3"}
        tags = {k: price_tag(g, k, f"p({n})") for k, n in names.items()}
        self.tags = tags
        self.play(FadeOut(sub), LaggedStart(*[FadeIn(t, shift=0.15 * DOWN) for t in tags.values()], lag_ratio=0.25), run_time=0.55 * span)
        self.hold("c02.price")

        self.at("c02.newcost")
        span = self.left("c02.newcost")
        u, v = Dot([1.0, 0.0, 0], radius=0.12, color=INK), Dot([5.8, 0.0, 0], radius=0.12, color=INK)
        arr = Arrow(u.get_center(), v.get_center(), buff=0.16, color=INK, stroke_width=3, tip_length=0.18)
        nu, nv = math("u", 34).next_to(u, LEFT, buff=0.15), math("v", 34).next_to(v, RIGHT, buff=0.15)
        pu, pv = math("p(u)", 32, PRICE).next_to(u, DOWN, buff=0.25), math("p(v)", 32, PRICE).next_to(v, DOWN, buff=0.25)
        w0 = math("w(u,v)", 36).next_to(arr, UP, buff=0.2)
        self.play(FadeIn(VGroup(u, v, nu, nv)), GrowArrow(arr), FadeIn(w0), run_time=0.2 * span)
        self.play(FadeIn(pu), FadeIn(pv), run_time=0.15 * span)
        w1 = mt("w(u,v)", r"+\,p(u)", r"-\,p(v)", size=36).next_to(arr, UP, buff=0.2)
        w1[1:].set_color(PRICE)
        self.play(TransformMatchingTex(w0, w1), run_time=0.25 * span)
        self.play(Indicate(w1[1], color=PRICE), Indicate(pu, color=PRICE), run_time=0.15 * span)
        self.play(Indicate(w1[2], color=PRICE), Indicate(pv, color=PRICE), run_time=0.15 * span)
        self.hold("c02.newcost")
        self.play(FadeOut(VGroup(u, v, arr, nu, nv, pu, pv, w1, head)), run_time=0.4)

    # -- along a walk the prices telescope ---------------------------------------
    def telescope(self):
        g, tags = self.g, self.tags
        self.at("c02.walkthrough")
        path = self.hl(g, [("s", "v2"), ("v2", "v1"), ("v1", "v3")])
        head = tex("along a walk", 40).move_to([3.4, 2.9, 0])
        self.play(Write(head), LaggedStart(*[Create(e) for e in path], lag_ratio=0.4), run_time=self.fit("c02.walkthrough", 0.85, 1.6))

        # three rows, one per edge, in columns: weight, +p(u), -p(v)
        rows = [("5", "+\\,p(s)", "-\\,p(v_2)"), ("-4", "+\\,p(v_2)", "-\\,p(v_1)"), ("1", "+\\,p(v_1)", "-\\,p(v_3)")]
        ys = [1.6, 0.75, -0.1]
        cells = []
        for (w, a, b), y in zip(rows, ys):
            cw = math(w, 38, NEG if w.startswith("-") else INK)
            cw.move_to([1.9, y, 0], aligned_edge=RIGHT)
            ca = math(a, 38, PRICE).move_to([2.25, y, 0], aligned_edge=LEFT)
            cb = math(b, 38, PRICE).move_to([4.1, y, 0], aligned_edge=LEFT)
            cells.append(VGroup(cw, ca, cb))
        plus = VGroup(*[math("+", 34, DIM).move_to([0.75, y, 0]) for y in ys[1:]])
        edges = [("s", "v2"), ("v2", "v1"), ("v1", "v3")]

        self.at("c02.terms")
        span = self.left("c02.terms")
        self.play(Indicate(path[0], color=HI, scale_factor=1.05), run_time=0.2 * span)
        self.play(FadeIn(cells[0][0], shift=0.1 * DOWN), run_time=0.15 * span)
        self.play(TransformFromCopy(tags["s"], cells[0][1]), run_time=0.22 * span)
        self.play(TransformFromCopy(tags["v2"], cells[0][2]), run_time=0.22 * span)

        self.at("c02.cancel")
        span = self.left("c02.cancel")
        for i in (1, 2):
            self.play(Indicate(path[i], color=HI, scale_factor=1.05), FadeIn(plus[i - 1]), FadeIn(cells[i], shift=0.1 * DOWN), run_time=0.4 * span)

        self.at("c02.telescope")
        span = self.left("c02.telescope")
        pairs = [(cells[0][2], cells[1][1]), (cells[1][2], cells[2][1])]
        marks = VGroup()
        for a, b in pairs:
            sa, sb = strike(a), strike(b)
            marks.add(sa, sb)
            self.play(Create(sa), Create(sb), a.animate.set_opacity(0.35), b.animate.set_opacity(0.35), run_time=0.4 * span)

        self.at("c02.result")
        span = self.left("c02.result")
        rule = Line([0.6, -0.6, 0], [6.6, -0.6, 0], color=DIM, stroke_width=2)
        r_w = math("2", 40).move_to([1.9, -1.2, 0], aligned_edge=RIGHT)
        r_a = math("+\\,p(s)", 40, PRICE).move_to([2.25, -1.2, 0], aligned_edge=LEFT)
        r_b = math("-\\,p(v_3)", 40, PRICE).move_to([4.1, -1.2, 0], aligned_edge=LEFT)
        eq = math("=", 36, DIM).move_to([0.75, -1.2, 0])
        self.play(Create(rule), FadeIn(eq), run_time=0.12 * span)
        self.play(ReplacementTransform(VGroup(*[c[0].copy() for c in cells]), r_w), run_time=0.3 * span)
        self.play(TransformFromCopy(cells[0][1], r_a), TransformFromCopy(cells[2][2], r_b), run_time=0.3 * span)
        self.hold("c02.result")

        # every walk from s to v3 shifts by the same amount
        self.at("c02.same")
        span = self.left("c02.same")
        top = VGroup(*cells, plus, marks, rule, eq)
        l1 = mt(r"s\,v_2\,v_1\,v_3:", r"\;2\;\,", r"+\,p(s)-p(v_3)", size=38).move_to([3.3, 1.0, 0])
        l2 = mt(r"s\,v_1\,v_3:", r"\;3\;\,", r"+\,p(s)-p(v_3)", size=38).next_to(l1, DOWN, buff=0.6)
        l2.align_to(l1, RIGHT)
        for line in (l1, l2):
            line[0].set_color(DIM)
            line[2].set_color(PRICE)
        self.play(FadeOut(top), ReplacementTransform(VGroup(r_w, r_a, r_b), VGroup(l1[1], l1[2])), FadeIn(l1[0]), run_time=0.25 * span)
        other = self.hl(g, [("s", "v1"), ("v1", "v3")], PRICE)
        self.play(FadeOut(path), LaggedStart(*[Create(e) for e in other], lag_ratio=0.4), FadeIn(l2, shift=0.1 * UP), run_time=0.25 * span)
        boxes = VGroup(SurroundingRectangle(l1[2], color=PRICE, buff=0.06), SurroundingRectangle(l2[2], color=PRICE, buff=0.06))
        same = tex("the same shift", 32, PRICE).next_to(boxes[1], DOWN, buff=0.3)
        verdict = tex("the cheapest walk stays the cheapest", 32, LEAF).next_to(same, DOWN, buff=0.45).set_x(3.4)
        self.play(Create(boxes), FadeIn(same), run_time=0.2 * span)
        self.play(FadeIn(verdict, shift=0.1 * UP), run_time=0.15 * span)
        self.hold("c02.same")
        self.play(FadeOut(VGroup(head, l1, l2, boxes, same, verdict, other)), run_time=0.4)

    # -- good prices: the distances ----------------------------------------------
    def good_prices(self):
        g, tags = self.g, self.tags
        self.at("c02.good")
        span = self.left("c02.good")
        vals = {"s": 0, "v1": 1, "v2": 5, "v3": 2}
        new = {k: price_tag(g, k, f"p={vals[k]}") for k in vals}
        for k in ["s", "v1", "v2", "v3"]:
            self.play(Transform(tags[k], new[k]), run_time=0.11 * span)
        rows = [
            (("s", "v1"), r"s\to v_1:", r"2+0-1", "1"),
            (("s", "v2"), r"s\to v_2:", r"5+0-5", "0"),
            (("v2", "v1"), r"v_2\to v_1:", r"-4+5-1", "0"),
            (("v1", "v3"), r"v_1\to v_3:", r"1+1-2", "0"),
        ]
        table = VGroup()
        for _, name, calc, res in rows:
            r = mt(name, calc, "=", res, size=36)
            r[0].set_color(DIM)
            table.add(r)
        table.arrange(DOWN, buff=0.32, aligned_edge=LEFT).move_to([3.5, 0.6, 0])
        for r in table:  # align the equals signs
            r.shift((table[0][2].get_x() - r[2].get_x()) * RIGHT)
        self.play(LaggedStart(*[FadeIn(r, shift=0.1 * UP) for r in table], lag_ratio=0.3), run_time=0.45 * span)
        self.hold("c02.good")

        self.at("c02.nonneg")
        span = self.left("c02.nonneg")
        anims, labs = [], []
        for (k, _, _, res), r in zip(rows, table):
            old = g.w[k]
            lab = math(res, old.font_size, INK).move_to(old)
            g.w[k] = lab
            g.remove(old)
            labs.append(lab)
            anims += [FadeOut(old), TransformFromCopy(r[3], lab)]
        ok = tex(r"every edge $\ge 0$", 34, LEAF).next_to(table, DOWN, buff=0.45)
        self.play(*anims, g.e["v2", "v1"].animate.set_color(INK), run_time=0.55 * span)
        self.remove(*labs)
        g.add(*labs)
        self.play(FadeIn(ok), run_time=0.25 * span)
        self.hold("c02.nonneg")

        self.at("c02.dijkstra")
        span = self.left("c02.dijkstra")
        lab = tex("Dijkstra", 40, LEAF).to_corner(UL)
        self.play(FadeOut(table), FadeOut(ok), FadeIn(lab), run_time=0.25 * span)
        self.play(LaggedStart(*[g.v[k].animate.set_color(LEAF) for k in ["s", "v2", "v1", "v3"]], lag_ratio=0.4), run_time=0.6 * span)

        self.at("c02.undo")
        span = self.left("c02.undo")
        z = tag("0", g.v["v3"], RIGHT, LEAF, 34)
        l1 = mt(r"\text{new cost of } v_3:", r"\;0", size=36).move_to([3.5, 1.5, 0])
        l1[1].set_color(LEAF)
        l2 = mt(r"\text{shift: }", r"p(s)-p(v_3)", r"=0-2=-2", size=36).next_to(l1, DOWN, buff=0.45)
        l2[1].set_color(PRICE)
        l3 = mt(r"\text{distance: }", r"0-(-2)=", r"2", size=36).next_to(l2, DOWN, buff=0.45)
        l3[2].set_color(PRICE)
        VGroup(l1, l2, l3).set_x(3.5)
        self.play(FadeIn(z, scale=0.6), FadeIn(l1, shift=0.1 * UP), run_time=0.2 * span)
        self.play(FadeIn(l2, shift=0.1 * UP), run_time=0.25 * span)
        self.play(FadeIn(l3, shift=0.1 * UP), run_time=0.2 * span)
        self.play(Circumscribe(l3[2], color=PRICE), run_time=0.2 * span)
        self.hold("c02.undo")
        self.play(FadeOut(VGroup(l1, l2, l3, z, lab)), *[g.v[k].animate.set_color(INK) for k in g.v], run_time=0.4)

    # -- where the prices come from ------------------------------------------------
    def where(self):
        g, tags = self.g, self.tags
        self.at("c02.where")
        q = math("?", 72, HI).move_to([3.4, 0.4, 0])
        self.play(FadeIn(q, scale=0.6), *[Indicate(t, color=HI) for t in tags.values()], run_time=self.fit("c02.where", 0.8, 1.2))

        self.at("c02.dists")
        eq = math(r"p(v) = \mathrm{dist}(v)", 48, PRICE).move_to([3.4, 0.4, 0])
        self.play(ReplacementTransform(q, eq), run_time=self.fit("c02.dists", 0.6, 1.0))
        self.hold("c02.dists")

        # why distances always work
        self.at("c02.why")
        span = self.left("c02.why")
        self.play(FadeOut(g), *[FadeOut(t) for t in tags.values()], FadeOut(eq), run_time=0.06 * span)
        s, u, v = Dot([-5.0, 1.5, 0], color=INK), Dot([-0.4, 1.5, 0], color=INK), Dot([3.8, 1.5, 0], color=INK)
        ns, nu, nv = math("s", 36).next_to(s, LEFT, buff=0.15), math("u", 36).next_to(u, DOWN, buff=0.15), math("v", 36).next_to(v, RIGHT, buff=0.15)
        walk = DashedVMobject(ArcBetweenPoints(s.get_center(), u.get_center(), angle=-0.7), num_dashes=24, color=PRICE)
        du = math(r"\mathrm{dist}(u)", 34, PRICE).next_to(walk, UP, buff=0.1)
        edge = Arrow(u.get_center(), v.get_center(), buff=0.14, color=INK, stroke_width=3, tip_length=0.18)
        wl = math("w(u,v)", 34).next_to(edge, UP, buff=0.15)
        self.play(FadeIn(VGroup(s, u, v, ns, nu, nv)), Create(walk), FadeIn(du), run_time=0.12 * span)
        self.play(GrowArrow(edge), FadeIn(wl), run_time=0.08 * span)
        ineq = mt(r"\mathrm{dist}(v)", r"\le", r"\mathrm{dist}(u)", "+", "w(u,v)", size=48).move_to([0, -0.6, 0])
        ineq[0].set_color(PRICE)
        ineq[2].set_color(PRICE)
        self.play(Write(ineq), run_time=0.15 * span)
        dv = math(r"\mathrm{dist}(v)", 34, PRICE).next_to(v, DOWN, buff=0.3)
        self.play(FadeIn(dv), Indicate(walk, color=HI), Indicate(edge, color=HI), run_time=0.12 * span)
        self.wait(0.1 * span)
        ineq2 = mt("w(u,v)", "+", r"\mathrm{dist}(u)", "-", r"\mathrm{dist}(v)", r"\ge", "0", size=48).move_to([0, -0.6, 0])
        ineq2[2].set_color(PRICE)
        ineq2[4].set_color(PRICE)
        self.play(TransformMatchingTex(ineq, ineq2), run_time=0.17 * span)
        note = tex(r"the new cost of the edge, with prices $=$ distances", 32, LEAF).next_to(ineq2, DOWN, buff=0.5)
        self.play(FadeIn(note, shift=0.1 * UP), run_time=0.1 * span)
        self.hold("c02.why")
        pic = VGroup(s, u, v, ns, nu, nv, walk, du, edge, wl, dv)

        self.at("c02.circular")
        span = self.left("c02.circular")
        loop = VGroup(
            tex("prices", 36, PRICE).move_to([-2.2, -2.6, 0]),
            tex("distances", 36, PRICE).move_to([2.2, -2.6, 0]),
        )
        a1 = CurvedArrow(loop[0].get_top() + 0.1 * UP, loop[1].get_top() + 0.1 * UP, angle=-1.0, color=DIM, tip_length=0.18)
        a2 = CurvedArrow(loop[1].get_bottom() + 0.1 * DOWN, loop[0].get_bottom() + 0.1 * DOWN, angle=-1.0, color=DIM, tip_length=0.18)
        self.play(FadeOut(pic), FadeOut(note), ineq2.animate.move_to([0, 1.2, 0]), run_time=0.25 * span)
        loop.shift(1.6 * UP)
        a1.shift(1.6 * UP)
        a2.shift(1.6 * UP)
        self.play(FadeIn(loop), Create(a1), Create(a2), run_time=0.4 * span)
        self.hold("c02.circular")

        self.at("c02.target")
        span = self.left("c02.target")
        box = SurroundingRectangle(VGroup(ineq2[5], ineq2[6]), color=HI, buff=0.12)
        aim = tex(r"aim: every new cost $\ge 0$", 38, HI).move_to([0, -1.2, 0])
        self.play(FadeOut(VGroup(loop, a1, a2)), Create(box), FadeIn(aim, shift=0.1 * UP), run_time=self.fit("c02.target", 0.8, 1.2))
        self.hold("c02.target")
        self.play(FadeOut(VGroup(ineq2, box, aim)), run_time=0.4)

    # -- feasible potentials and negative cycles ------------------------------------
    def feasible(self):
        self.at("c02.feasible")
        span = self.left("c02.feasible")
        name = tex("feasible potential", 52, PRICE)
        what = tex("prices under which no edge is negative", 36)
        card_t = VGroup(name, what).arrange(DOWN, buff=0.35)
        card = VGroup(RoundedRectangle(width=card_t.width + 0.9, height=card_t.height + 0.7, corner_radius=0.2, color=PRICE, stroke_width=3), card_t)
        self.play(Create(card[0]), Write(name), run_time=0.35 * span)
        self.play(FadeIn(what, shift=0.1 * UP), run_time=0.25 * span)
        self.hold("c02.feasible")

        self.at("c02.any")
        span = self.left("c02.any")
        self.play(card.animate.scale(0.75).to_edge(UP, buff=0.35), run_time=0.2 * span)
        rel = {"s": [0, 0], "v1": [2.3, 1.0], "v2": [2.3, -1.0], "v3": [4.6, 1.0]}
        pics = VGroup()
        for cx, ps, ws, cap in [(-3.5, (0, 1, 5, 2), (1, 0, 0, 0), "the distances"), (3.3, (0, 0, 4, 1), (2, 1, 0, 0), "other prices")]:
            pos = {k: [cx - 2.3 + x, -0.7 + y] for k, (x, y) in rel.items()}
            h = toy(pos, [(u, v, w) for (u, v, _), w in zip(EDGES, ws)], size=28, scale=0.8)
            pt = VGroup(*[price_tag(h, k, f"p={p}", 26) for k, p in zip(["s", "v1", "v2", "v3"], ps)])
            c = tex(cap, 30, DIM).move_to([cx, -3.25, 0])
            pics.add(VGroup(h, pt, c))
        self.play(LaggedStart(*[FadeIn(p) for p in pics], lag_ratio=0.3), run_time=0.45 * span)
        self.hold("c02.any")
        self.play(FadeOut(VGroup(card, pics)), run_time=0.4)

        self.at("c02.cycle")
        span = self.left("c02.cycle")
        claim = mt(r"\text{feasible prices exist}", r"\iff", r"\text{no negative cycle}", size=40).to_edge(UP, buff=0.6)
        claim[0].set_color(PRICE)
        claim[2].set_color(NEG)
        cyc = WGraph({"x": [-1.8, -1.6], "y": [1.8, -1.6], "z": [0, 1.3]}, [("x", "y", 2), ("y", "z", -5), ("z", "x", 1)], label_dir={"x": LEFT, "y": RIGHT})
        cyc.shift(2.9 * LEFT + 0.2 * DOWN)
        self.play(Write(claim), run_time=0.4 * span)
        self.play(Create(cyc), run_time=0.4 * span)
        self.hold("c02.cycle")

        self.at("c02.cyclewhy")
        span = self.left("c02.cyclewhy")
        before = math("2-5+1=-2", 38, NEG).move_to([3.6, 0.6, 0])
        bcap = tex("weight around the cycle", 28, DIM).next_to(before, UP, buff=0.2)
        self.play(FadeIn(bcap), Write(before), run_time=0.15 * span)
        pv = {"x": "0", "y": "2", "z": "-3"}
        ptags = VGroup(
            math("p=0", 30, PRICE).next_to(cyc.v["x"], DOWN, buff=0.25),
            math("p=2", 30, PRICE).next_to(cyc.v["y"], DOWN, buff=0.25),
            math("p=-3", 30, PRICE).next_to(cyc.name["z"], UP, buff=0.12),
        )
        assert pv  # the tags above spell out these prices
        self.play(LaggedStart(*[FadeIn(t, shift=0.1 * DOWN) for t in ptags], lag_ratio=0.3), run_time=0.15 * span)
        self.play(cyc.relabel("x", "y", 0), cyc.relabel("y", "z", 0, INK), cyc.relabel("z", "x", -2, NEG),
                  cyc.e["y", "z"].animate.set_color(INK), cyc.e["z", "x"].animate.set_color(NEG), run_time=0.15 * span)
        after = math("0+0+(-2)=-2", 38, NEG).next_to(before, DOWN, buff=0.9)
        acap = tex("with the prices", 28, DIM).next_to(after, UP, buff=0.2)
        self.play(FadeIn(acap), Write(after), run_time=0.13 * span)
        stays = cyc.e["z", "x"].copy().set_stroke(width=8).set_color(NEG)
        self.play(Create(stays), Indicate(cyc.w["z", "x"], color=NEG, scale_factor=1.4), run_time=0.15 * span)
        self.hold("c02.cyclewhy")
        self.play(FadeOut(VGroup(cyc, ptags, before, bcap, after, acap, stays, claim)), run_time=0.4)

        self.at("c02.reduce")
        span = self.left("c02.reduce")
        head = tex("the problem becomes", 34, DIM)
        a = tex("find a feasible potential,", 46, PRICE)
        b = tex("or show that none exists (a negative cycle)", 36, NEG)
        prob = VGroup(head, a, b).arrange(DOWN, buff=0.4).shift(0.3 * UP)
        self.play(FadeIn(head), run_time=0.15 * span)
        self.play(Write(a), run_time=0.3 * span)
        self.play(FadeIn(b, shift=0.1 * UP), run_time=0.2 * span)
        self.hold("c02.reduce")

        self.at("c02.freedom")
        span = self.left("c02.freedom")
        free = tex(r"\emph{any} feasible prices will do, not only the distances", 34, HI).next_to(prob, DOWN, buff=0.7)
        m = mikan(0.45).next_to(free, DOWN, buff=0.4)
        self.play(Indicate(a, color=HI, scale_factor=1.05), run_time=0.2 * span)
        self.play(FadeIn(free, shift=0.1 * UP), FadeIn(m, shift=0.2 * UP), run_time=0.3 * span)
        self.hold("c02.freedom")
        self.clear(0.8)
