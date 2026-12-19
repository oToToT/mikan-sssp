"""Chapter 1: negative weights, Dijkstra failing, the race of the bounds (Figs. 1, 4)."""

from common import *  # noqa: F403


class Ch01(NarratedScene):
    chapter = "01"

    def construct(self):
        self.opening()
        self.negatives()
        self.problem()
        self.toy()
        self.bellman_ford()
        self.race()
        self.name_and_acts()
        self.finish()

    # -- title, roads, Dijkstra ------------------------------------------------
    def opening(self):
        logo = mikan(0.55)
        name = tex("Mikan", 96)
        sub = tex("deterministic shortest paths with negative weights", 34, DIM)
        head = VGroup(logo, name).arrange(RIGHT, buff=0.4)
        card = VGroup(head, sub).arrange(DOWN, buff=0.45)
        self.at("c01.roads")
        self.play(FadeIn(logo, scale=0.6), Write(name), run_time=0.9)
        self.play(FadeIn(sub, shift=0.2 * UP), run_time=0.5)
        self.wait(0.3)
        self.play(FadeOut(card, shift=0.3 * UP), run_time=0.5)

        # a little road map that turns into a graph
        pos = {"a": [-4.5, -0.5], "b": [-2.2, 1.6], "c": [-1.6, -1.8], "d": [0.8, 0.3], "e": [2.6, 2.0], "f": [3.2, -1.5], "g": [5.0, 0.4]}
        ed = [("a", "b", 4), ("a", "c", 3), ("b", "d", 5), ("c", "d", 2), ("b", "e", 6), ("d", "e", 3), ("d", "f", 4), ("c", "f", 7), ("e", "g", 2), ("f", "g", 3)]
        roads = VGroup(*[Line(np.array([*pos[u], 0]), np.array([*pos[v], 0]), color="#5a5145", stroke_width=14) for u, v, _ in ed])
        towns = VGroup(*[Dot(np.array([*p, 0]), radius=0.16, color="#c9b48a") for p in pos.values()])
        self.play(LaggedStart(*[Create(r) for r in roads], lag_ratio=0.08), FadeIn(towns), run_time=1.1)
        g = WGraph(pos, ed, labels=False)
        self.at("c01.dijkstra")
        self.play(ReplacementTransform(roads, VGroup(*g.e.values())), ReplacementTransform(towns, VGroup(*g.v.values())), FadeIn(VGroup(*g.w.values())), run_time=1.5)
        # Dijkstra grows a settled region from a
        order = ["a", "c", "b", "d", "e", "f", "g"]
        dist = {"a": 0, "c": 3, "b": 4, "d": 5, "e": 8, "f": 9, "g": 10}
        tags = {}
        label = tex("Dijkstra", 40, LEAF).to_corner(UL)
        self.play(FadeIn(label), run_time=0.5)
        for k in order:
            t = tag(str(dist[k]), g.v[k], DOWN, LEAF, 28)
            tags[k] = t
            self.play(g.v[k].animate.set_color(LEAF), FadeIn(t, scale=0.5), run_time=0.35)
        rule = math(r"\text{every length} \ge 0", 44, HI).to_edge(DOWN, buff=0.6)
        self.play(Write(rule), run_time=1.0)
        self.hold("c01.dijkstra")
        self.clear()

    # -- why negative weights --------------------------------------------------
    def negatives(self):
        self.at("c01.neg")
        q = tex("but many graphs have negative weights", 44).to_edge(UP, buff=0.8)
        self.play(Write(q), run_time=1.0)
        self.at("c01.examples")

        def vignette(left: str, right: str, w: str, words: str) -> VGroup:
            a, b = Dot(LEFT * 1.1, color=INK), Dot(RIGHT * 1.1, color=INK)
            arr = Arrow(a.get_center(), b.get_center(), buff=0.15, color=NEG, stroke_width=4)
            wl = math(w, 40, NEG).next_to(arr, UP, buff=0.1)
            la, lb = tex(left, 28, DIM).next_to(a, DOWN), tex(right, 28, DIM).next_to(b, DOWN)
            cap = tex(words, 30, INK).next_to(VGroup(la, lb), DOWN, buff=0.5)
            return VGroup(a, b, arr, wl, la, lb, cap)

        vs = VGroup(
            vignette(r"\$100", r"\$103", "-3", "a trade that earns money"),
            vignette("fuel", "ash", "-5", "a reaction releasing energy"),
            vignette("$y$", "$x$", "-3", r"$x$ is at least 3 below $y$"),
        ).arrange(RIGHT, buff=0.9).shift(0.2 * DOWN)
        third = self.left("c01.examples") / 3
        for v in vs:
            self.play(FadeIn(v, shift=0.2 * UP), run_time=0.8)
            self.wait(max(third - 0.8, 0.1))
        self.hold("c01.examples")
        self.clear()

    # -- the problem, and the negative cycle -----------------------------------
    def problem(self):
        self.at("c01.problem")
        head = tex("The problem", 48).to_edge(UP, buff=0.5)
        self.play(Write(head), run_time=0.8)
        self.at("c01.def")
        pos = {"s": [-4.5, -0.3], "a": [-2.2, 1.5], "b": [-2.0, -1.9], "c": [0.4, 0.1], "d": [2.6, 1.8], "e": [2.9, -1.7], "f": [4.9, 0.2]}
        ed = [("s", "a", 3), ("s", "b", 2), ("a", "c", -2), ("b", "c", 4), ("b", "e", 6), ("c", "d", 1), ("c", "e", -3), ("d", "f", 2), ("e", "f", 1), ("e", "d", 4)]
        g = WGraph(pos, ed, label_dir={"b": DOWN, "e": DOWN})
        self.play(Create(g), run_time=2.0)
        glow = Circle(radius=0.32, color=HI, stroke_width=5).move_to(g.v["s"])
        self.play(g.v["s"].animate.set_color(HI), Create(glow), run_time=0.8)
        self.at("c01.ask")
        walk = [("s", "a"), ("a", "c"), ("c", "e"), ("e", "f")]
        total = math(r"3 + (-2) + (-3) + 1 = -1", 40, PRICE).to_edge(DOWN, buff=0.6)
        self.play(*[g.e[k].animate.set_color(PRICE).set_stroke(width=6) for k in walk], run_time=1.2)
        self.play(Write(total), run_time=1.2)
        self.play(FadeIn(tag("-1", g.v["f"], RIGHT, PRICE, 34)), run_time=0.6)
        self.hold("c01.ask")
        self.clear()

        # a negative cycle
        self.at("c01.cycle-intro")
        cyc = WGraph({"x": [-1.6, -1.0], "y": [1.6, -1.0], "z": [0, 1.6]}, [("x", "y", 2), ("y", "z", -5), ("z", "x", 1)], labels=False)
        cyc.shift(LEFT * 1.5)
        self.play(Create(cyc), run_time=1.2)
        self.at("c01.cycle")
        token = Dot(cyc.v["x"].get_center(), radius=0.16, color=HI)
        cost = ValueTracker(0)
        meter = always_redraw(lambda: math(rf"\text{{cost}} = {int(round(cost.get_value()))}", 44, NEG if cost.get_value() < 0 else INK).move_to(RIGHT * 4 + UP * 0.3))
        self.add(token, meter)
        steps = [("x", "y", 2), ("y", "z", -5), ("z", "x", 1)] * 3
        each = min(0.55, (self.left("c01.cycle") - 0.8) / len(steps))
        for u, v, w in steps:
            self.play(token.animate.move_to(cyc.v[v]), cost.animate.increment_value(w), run_time=each, rate_func=smooth)
        down = math(r"\to -\infty", 44, NEG).next_to(meter, DOWN)
        self.play(FadeIn(down, shift=DOWN * 0.3), run_time=0.5)
        self.at("c01.report")
        ring = VGroup(*[cyc.e[k].copy().set_color(NEG).set_stroke(width=8) for k in cyc.e])
        say = tex("report it: here is the cycle", 34, NEG).next_to(cyc, DOWN, buff=0.6)
        self.play(Create(ring), Write(say), run_time=1.2)
        self.hold("c01.report")
        meter.clear_updaters()
        self.clear()

    # -- Dijkstra fails on the toy graph (Fig. 4) --------------------------------
    def toy(self):
        pos = {"s": [-4, -0.6], "v1": [0, 1.4], "v2": [0, -2.2], "v3": [4, 1.4]}
        g = WGraph(pos, [("s", "v1", 2), ("s", "v2", 5), ("v2", "v1", -4), ("v1", "v3", 1)], label_dir={"v2": DOWN, "s": LEFT}, size=34)
        g.shift(0.3 * UP)
        self.at("c01.toy")
        self.play(Create(g), run_time=1.6)
        lab = tex("Dijkstra", 40, LEAF).to_corner(UL)
        self.play(FadeIn(lab), g.v["s"].animate.set_color(LEAF), run_time=0.6)
        d = {"s": tag("0", g.v["s"], DOWN, LEAF, 34)}
        self.play(FadeIn(d["s"]), run_time=0.4)
        self.at("c01.toy-run")
        d["v1"] = tag("2", g.name["v1"], UP, PRICE, 34, buff=0.1)
        d["v2"] = tag("5", g.name["v2"], DOWN, PRICE, 34, buff=0.1)
        self.play(Indicate(g.e["s", "v1"], color=PRICE), FadeIn(d["v1"]), run_time=0.9)
        self.play(Indicate(g.e["s", "v2"], color=PRICE), FadeIn(d["v2"]), run_time=0.9)
        self.at("c01.toy-settle")
        box = SurroundingRectangle(d["v1"], color=LEAF, buff=0.08)
        sealed = tex("settled: 2", 30, LEAF).next_to(g.v["v1"], LEFT, buff=0.9)
        self.play(g.v["v1"].animate.set_color(LEAF), d["v1"].animate.set_color(LEAF), Create(box), FadeIn(sealed), run_time=1.0)
        d["v3"] = tag("3", g.name["v3"], UP, PRICE, 34, buff=0.1)
        self.play(Indicate(g.e["v1", "v3"], color=PRICE), FadeIn(d["v3"]), run_time=1.0)
        self.at("c01.toy-detour")
        self.play(g.e["s", "v2"].animate.set_color(HI).set_stroke(width=6), g.e["v2", "v1"].animate.set_stroke(width=6), run_time=0.8)
        sum_ = math(r"5 + (-4) = 1", 40, HI).next_to(g.v["v2"], RIGHT, buff=1.2).shift(1.3 * UP)
        self.play(Write(sum_), run_time=0.9)
        new1 = tag("1", g.name["v1"], UP, NEG, 34, buff=0.1).move_to(d["v1"])
        cross = Cross(sealed, stroke_color=NEG, stroke_width=4)
        self.play(Transform(d["v1"], new1), Create(cross), box.animate.set_color(NEG), g.v["v1"].animate.set_color(NEG), run_time=1.0)
        self.at("c01.toy-v3")
        new3 = tag("2", g.name["v3"], UP, NEG, 34, buff=0.1).move_to(d["v3"])
        self.play(Transform(d["v3"], new3), g.v["v3"].animate.set_color(NEG), run_time=0.9)
        self.at("c01.toy-moral")
        moral = tex("a negative edge can overturn an old decision", 38, HI).to_edge(DOWN, buff=0.4)
        self.play(Write(moral), run_time=1.2)
        self.hold("c01.toy-moral")
        self.clear()

    # -- Bellman-Ford -------------------------------------------------------------
    def bellman_ford(self):
        self.at("c01.bf")
        title = tex("Bellman, Ford, Moore (1950s)", 40).to_edge(UP, buff=0.6)
        n = 7
        pos = {f"u{i}": [-5.4 + 1.8 * i, 0] for i in range(n)}
        g = WGraph(pos, [(f"u{i}", f"u{i + 1}", w) for i, w in enumerate([3, -2, 4, -1, 2, -3])], labels=False)
        self.play(Write(title), Create(g), run_time=1.2)
        g.v["u0"].set_color(LEAF)
        passes = tex("pass 0", 34, DIM).next_to(g, DOWN, buff=1.0)
        self.add(passes)
        each = (self.left("c01.bf") - 2.2) / (n - 1)
        for p in range(1, n):
            new = tex(f"pass {p}", 34, DIM).move_to(passes)
            flash = [Indicate(e, color=HI, scale_factor=1.05) for e in g.e.values()]
            self.play(Transform(passes, new), LaggedStart(*flash, lag_ratio=0.05), run_time=each * 0.7)
            self.play(g.v[f"u{p}"].animate.set_color(LEAF), g.e[f"u{p - 1}", f"u{p}"].animate.set_color(LEAF), run_time=each * 0.3)
        cost = math(r"\approx n \cdot m \text{ steps}", 44, COST).next_to(passes, DOWN, buff=0.4)
        self.play(Write(cost), run_time=1.0)
        self.hold("c01.bf")
        self.clear()

    # -- the race of the bounds (Fig. 1) ----------------------------------------
    def race(self):
        self.at("c01.gabow")
        rows = [
            ("1950s", r"n\,m", "Bellman, Ford, Moore"),
            ("1995", r"m\sqrt{n}\,\log W", "Gabow, Tarjan; Goldberg"),
            ("2022", r"m\,\log^{O(1)} n\,\log W", "Bernstein, Nanongkai, Wulff-Nilsen"),
        ]
        table = VGroup()
        for y, b, who in rows:
            table.add(VGroup(tex(y, 34, DIM), math(b, 40), tex(who, 30, DIM)))
        for r in table:
            r[0].set_x(-5.2)
            r[1].set_x(-1.4)
            r[2].set_x(3.6)
        table.arrange_in_grid(rows=3, cols=1, buff=0.7, cell_alignment=LEFT).move_to(ORIGIN)
        for r in table:
            r[0].set_x(-5.3)
            r[1].move_to([-1.6, r[1].get_y(), 0])
            r[2].move_to([3.7, r[2].get_y(), 0])
        self.add(table[0])
        self.play(FadeIn(table[1], shift=0.2 * UP), run_time=1.0)
        self.play(Circumscribe(table[1][0], color=HI), run_time=1.2)
        self.at("c01.bnw")
        rnd = tex("randomized", 28, NEG).next_to(table[2][2], DOWN, buff=0.15)
        self.play(FadeIn(table[2], shift=0.2 * UP), run_time=1.0)
        self.play(FadeIn(rnd), run_time=0.6)
        self.hold("c01.bnw")
        self.clear()

        # the axis of Fig. 1
        self.at("c01.race")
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
        faster = VGroup(Arrow([1.0, -3.1, 0], [-4.0, -3.1, 0], color=DIM, stroke_width=3, buff=0), tex("fewer logarithms, faster", 28, DIM).move_to([3.4, -3.1, 0]))
        self.play(Create(axis), Create(brk), FadeIn(ticks), FadeIn(r_lab), FadeIn(d_lab), Create(lanes), FadeIn(faster), run_time=1.5)

        def bound(e, y, who, color=CORE, r=0.13, nudge=0.0):
            d = Dot([sx(e), y, 0], radius=r, color=color)
            t = tex(who, 22, DIM).next_to(d, UP, buff=0.12).shift(nudge * RIGHT)
            return VGroup(d, t)

        rand = [bound(8, yr, r"Bernstein, Nanongkai,\\Wulff-Nilsen 2022"), bound(2, yr, r"Bringmann, Cassis,\\Fischer 2023"), bound(1, yr, r"Li, Mowry, Rao 2026")]
        lmr_tag = math(r"\times \log\log n", 24, DIM).next_to(rand[2][0], DOWN + RIGHT, buff=0.08)
        det = [bound(8, yd, r"Haeupler, Jiang,\\Saranurak 2026", PRICE), bound(3, yd, "Li 2026", PRICE), bound(2, yd, "Duong 2026", PRICE, nudge=0.3)]
        each = (self.left("c01.race") - 0.3) / 6
        for b in [rand[0], rand[1], det[0], det[1], det[2]]:
            self.play(FadeIn(b, scale=0.5), run_time=each)
        self.play(FadeIn(rand[2], scale=0.5), FadeIn(lmr_tag), run_time=each)
        self.at("c01.questions")
        q1 = math("?", 60, HI).move_to([-4.6, -1.0, 0])
        self.play(Indicate(faster, color=HI), FadeIn(q1), run_time=1.4)
        q2 = math("?", 60, HI).next_to(d_lab, DOWN, buff=0.2)
        self.play(Indicate(r_lab, color=HI), Indicate(d_lab, color=HI), FadeIn(q2), run_time=1.4)

        self.at("c01.mikan")
        self.play(FadeOut(q1), FadeOut(q2), run_time=0.4)
        m = mikan(0.17, face=False).move_to([sx(1.5), yd + 2.5, 0])
        self.play(FadeIn(m), run_time=0.3)
        self.play(m.animate.move_to([sx(1.5), yd, 0]), rate_func=rate_functions.ease_out_bounce, run_time=1.0)
        mlab = tex(r"\textbf{Mikan}", 26, PEEL).next_to(m, UP, buff=0.12).shift(0.25 * LEFT)
        div = math(r"\div \sqrt{\log\log n}", 24, PEEL).next_to(m, DOWN, buff=0.12)
        self.play(FadeIn(mlab), FadeIn(div), run_time=0.7)
        keep = VGroup(axis, brk, ticks, d_lab, lanes[1], *det, m, mlab, div)
        self.at("c01.bound")
        self.play(FadeOut(VGroup(r_lab, lanes[0], faster, *rand, lmr_tag)), keep.animate.shift(0.9 * DOWN), run_time=0.8)
        formula = math(r"m \,\log^{3/2} n \,\log(nW) \over \sqrt{\log\log n}", 58, PEEL).to_edge(UP, buff=0.5)
        self.play(Write(formula), run_time=2.2)
        self.at("c01.duong")
        cond = math(r"m \ge n \log\log n", 34, DIM).next_to(formula, DOWN, buff=0.3)
        self.play(FadeIn(cond), run_time=0.6)
        arr = Arrow(det[2][0].get_left(), m.get_right(), buff=0.06, color=HI, stroke_width=5, max_tip_length_to_length_ratio=0.35)
        gain = math(r"\text{saves } \sqrt{\log n \cdot \log\log n}", 34, HI).next_to(cond, DOWN, buff=0.35)
        self.play(Create(arr), Write(gain), run_time=1.6)
        self.hold("c01.duong")
        self.clear()

    # -- the name, the proof, the five acts ---------------------------------------
    def name_and_acts(self):
        self.at("c01.name")
        c = LEFT * 3
        flesh = VGroup(*[Sector(radius=1.55, angle=TAU / 10 - 0.03, start_angle=i * TAU / 10, fill_color="#f7b35a", fill_opacity=1, stroke_width=0) for i in range(10)]).move_to(c)
        flesh.move_to(c)
        skin = Annulus(inner_radius=1.55, outer_radius=1.66, fill_color=SKIN, fill_opacity=1, stroke_width=0).move_to(c)
        peel = Annulus(inner_radius=1.88, outer_radius=2.4, fill_color=PEEL, fill_opacity=1, stroke_width=0).move_to(c)
        fruit = VGroup(peel, skin, flesh)
        self.play(FadeIn(peel, scale=1.1), run_time=0.8)
        self.play(FadeIn(skin), FadeIn(flesh), run_time=0.8)
        jp = tex(r"mikan = mandarin orange", 40).move_to(RIGHT * 3 + UP * 1.8)
        self.play(Write(jp), run_time=1.0)
        a_skin = VGroup(Arrow(RIGHT * 1.6 + UP * 0.2, c + RIGHT * 1.62 + UP * 0.2, color=SKIN, buff=0.05, stroke_width=3), tex("thin skin", 32, SKIN).move_to(RIGHT * 2.6 + UP * 0.2))
        a_peel = VGroup(Arrow(RIGHT * 1.6 + DOWN * 1.0, c + RIGHT * 2.15 + DOWN * 0.95, color=PEEL, buff=0.05, stroke_width=3), tex("thick, loose peel", 32, PEEL).move_to(RIGHT * 3.0 + DOWN * 1.0))
        self.wait(1.5)
        self.play(FadeIn(a_skin), Indicate(skin, color=WHITE), run_time=1.0)
        self.play(FadeIn(a_peel), Indicate(peel, color=HI, scale_factor=1.05), run_time=1.0)
        self.hold("c01.name")
        self.clear()

        self.at("c01.verified")
        chk = VMobject(color=LEAF, stroke_width=14).set_points_as_corners([LEFT * 0.7 + UP * 0.0, LEFT * 0.15 + DOWN * 0.6, RIGHT * 0.9 + UP * 0.8]).move_to(UP * 0.6)
        txt = tex(r"checked in Isabelle/HOL,\\down to a program whose instructions are counted", 34, INK).next_to(chk, DOWN, buff=0.5)
        self.play(Create(chk), run_time=0.8)
        self.play(FadeIn(txt, shift=0.2 * UP), run_time=0.9)
        self.hold("c01.verified")
        self.clear()

        self.at("c01.roadmap")
        names = ["The framework", "One cut", "One division", "One call", "Why it works"]
        boxes = VGroup()
        for i, s in enumerate(names):
            r = RoundedRectangle(width=2.35, height=1.3, corner_radius=0.15, color=DIM, stroke_width=3)
            t = tex(s, 28).move_to(r)
            n = tex(["I", "II", "III", "IV", "V"][i], 26, DIM).next_to(r, UP, buff=0.15)
            boxes.add(VGroup(r, t, n))
        boxes.arrange(RIGHT, buff=0.25)
        self.play(LaggedStart(*[FadeIn(b, shift=0.2 * UP) for b in boxes], lag_ratio=0.15), run_time=1.6)
        self.at("c01.acts")
        span = self.left("c01.acts")
        hl = [0, 1, 2, 3, 4]
        weights = [0.22, 0.24, 0.16, 0.16, 0.22]
        for i, w in zip(hl, weights):
            self.play(boxes[i][0].animate.set_color(PEEL if 1 <= i <= 3 else HI), run_time=0.4)
            self.wait(max(span * w - 0.4, 0.1))
        self.at("c01.ready")
        m = mikan(0.5).next_to(boxes[0], DOWN, buff=0.6)
        price = tex("prices", 40, PRICE).next_to(m, RIGHT, buff=0.3)
        self.play(boxes[0].animate.scale(1.1), FadeIn(m, shift=0.3 * UP), run_time=0.8)
        self.play(Write(price), run_time=0.8)
        self.hold("c01.ready")
        self.clear(0.8)
