"""Chapter 10: a coarse clock, aligned labels and the low-bit queue (Figs. 13, 28, 29, App. A.2)."""

from common import *  # noqa: F403


def tx(t: float, x0: float = -6.2, unit: float = 0.5) -> float:
    """The x coordinate of time t on the time axes of this chapter."""
    return x0 + unit * t


def time_axis(y: float, hi: int = 24, word: str = "time", numbers=range(0, 25, 4), above: bool = False) -> VGroup:
    line = Arrow([tx(-0.6), y, 0], [tx(hi + 0.9), y, 0], buff=0, color=DIM, stroke_width=2.5, max_tip_length_to_length_ratio=0.02, tip_length=0.18)
    ticks = VGroup(*[Line([tx(i), y - 0.06, 0], [tx(i), y + 0.06, 0], color=DIM, stroke_width=2) for i in range(hi + 1)])
    nums = VGroup(*[math(str(i), 26, DIM).move_to([tx(i), y + (0.33 if above else -0.33), 0]) for i in numbers])
    lab = tex(word, 26, DIM).next_to(line.get_end(), UP if not above else DOWN, buff=0.2).align_to(line, RIGHT)
    return VGroup(line, ticks, nums, lab)


def grain(w: int) -> int:
    g = 1
    while 2 * g <= w / 2:
        g *= 2
    return g


class Ch10(NarratedScene):
    chapter = "10"

    def construct(self):
        self.queue_cost()
        self.clock()
        self.properties()
        self.example()
        self.fifo()
        self.lowbits()
        self.finish()

    # -- the cost of a queue, multiplied by the depth --------------------------------
    def queue_cost(self):
        self.at("c10.veb")
        span = self.left("c10.veb")
        head = tex("A priority queue for integer keys", 40).to_edge(UP, buff=0.45)
        top = VGroup(*[Square(0.34, stroke_color=PRICE, stroke_width=2, fill_color=PRICE, fill_opacity=0.25 if i in (0, 2) else 0) for i in range(4)]).arrange(RIGHT, buff=0.06).move_to([-3.2, 1.5, 0])
        clusters = VGroup()
        for c in range(4):
            g = VGroup(*[Square(0.26, stroke_color=PRICE, stroke_width=2, fill_color=PRICE, fill_opacity=0.25 if (c, i) in ((0, 1), (0, 3), (2, 0)) else 0) for i in range(4)]).arrange(RIGHT, buff=0.04)
            clusters.add(g)
        clusters.arrange(RIGHT, buff=0.3).move_to([-3.2, -0.1, 0])
        links = VGroup(*[Line(top[i].get_bottom(), clusters[i].get_top(), color=DIM, stroke_width=2) for i in range(4)])
        veb = tex("van Emde Boas tree", 30, PRICE).move_to([-3.2, -1.0, 0])
        cost = math(r"\approx \log\log n", 46, COST).move_to([2.9, 0.9, 0])
        per = tex("time per operation", 28, COST).next_to(cost, DOWN, buff=0.2)
        self.play(Write(head), run_time=span * 0.15)
        self.play(FadeIn(top), Create(links), FadeIn(clusters), FadeIn(veb), run_time=span * 0.3)
        self.play(Write(cost), FadeIn(per), run_time=span * 0.3)
        self.hold("c10.veb")

        self.at("c10.mult")
        span = self.left("c10.mult")
        lv = VGroup(*[Rectangle(width=2.6, height=0.26, stroke_width=0, fill_color=PRICE, fill_opacity=0.5).move_to([2.9, -1.2 - 0.36 * i, 0]) for i in range(5)])
        lvl = tex("the same vertices, level after level", 26, DIM).next_to(lv, DOWN, buff=0.2)
        tot = math(r"\tau \cdot \log\log n", 46, COST).move_to(cost)
        self.play(LaggedStart(*[FadeIn(r, shift=0.15 * DOWN) for r in lv], lag_ratio=0.25), FadeIn(lvl), run_time=span * 0.45)
        self.play(Transform(cost, tot), Transform(per, tex("per unit of mass: times the depth", 28, COST).next_to(tot, DOWN, buff=0.2)), run_time=span * 0.35)
        self.hold("c10.mult")

        self.at("c10.trick")
        span = self.left("c10.trick")
        self.play(FadeOut(VGroup(top, links, clusters, veb, lv, lvl)), run_time=span * 0.2)
        idea = tex("do not measure distances exactly", 36, HI).move_to([-3.0, -0.4, 0])
        mk = mikan(0.4).next_to(idea, DOWN, buff=0.35)
        self.play(FadeIn(idea, shift=0.2 * UP), FadeIn(mk, shift=0.2 * UP), run_time=span * 0.5)
        self.hold("c10.trick")
        self.clear()

    # -- the coarse clock (Fig. 13) and the grain (Fig. 28) -----------------------------
    def clock(self):
        self.at("c10.clock")
        span = self.left("c10.clock")
        ya = 0.9
        ax = time_axis(ya)
        say = tex("a vertex is visited at the time equal to its distance", 32).to_edge(UP, buff=0.4)
        self.play(FadeIn(ax), FadeIn(say), run_time=span * 0.2)
        vs = VGroup(*[Dot([tx(t), ya, 0], radius=0.1, color=INK) for t in (0, 3, 7)])
        hand = Line([tx(0), ya - 0.25, 0], [tx(0), ya + 0.35, 0], color=NEG, stroke_width=5)
        hl = tex("clock", 26, NEG).next_to(hand, UP, buff=0.08)
        self.play(FadeIn(vs), FadeIn(hand), FadeIn(hl), run_time=span * 0.12)
        clk = ValueTracker(0)
        hand.add_updater(lambda m: m.move_to([tx(clk.get_value()), ya + 0.05, 0]))
        hl.add_updater(lambda m: m.next_to(hand, UP, buff=0.08))

        def light(_, a):
            t = 7.0 * a
            for d, tt in zip(vs, (0, 3, 7)):
                if tt <= t + 1e-6:
                    d.set_color(LEAF)

        self.play(clk.animate.set_value(7), UpdateFromAlphaFunc(vs, light), run_time=span * 0.5, rate_func=linear)
        hand.clear_updaters()
        hl.clear_updaters()
        self.hold("c10.clock")

        self.at("c10.eleven")
        span = self.left("c10.eleven")
        ex = DashedVMobject(ArcBetweenPoints([tx(7), ya, 0], [tx(18), ya, 0], angle=-1.6), num_dashes=30).set_stroke(DIM, 3)
        exl = math(r"7 + 11 = 18", 32, DIM).move_to([tx(12.5), ya + 1.45, 0])
        e18 = Dot([tx(18), ya, 0], radius=0.08, color=DIM)
        self.play(FadeOut(hl), FadeOut(hand), Create(ex), run_time=span * 0.4)
        self.play(FadeIn(exl), FadeIn(e18), run_time=span * 0.25)
        self.hold("c10.eleven")

        self.at("c10.round")
        span = self.left("c10.round")
        mult = VGroup(*[Line([tx(i), ya - 0.17, 0], [tx(i), ya + 0.17, 0], color=PEEL, stroke_width=6) for i in range(0, 25, 4)])
        self.play(FadeIn(mult), run_time=span * 0.2)
        ar = ArcBetweenPoints([tx(7), ya, 0], [tx(16), ya, 0], angle=-0.95, color=PEEL, stroke_width=5)
        ar.add_tip(tip_length=0.18)
        arl = tex("arrives at $16$", 28, PEEL).move_to([tx(13.2), ya - 0.75, 0])
        self.play(Create(ar), run_time=span * 0.35)
        self.play(FadeIn(arl), run_time=span * 0.15)
        self.hold("c10.round")

        self.at("c10.grain")
        span = self.left("c10.grain")
        xs = [-4.2, -1.9, 0.2, 2.3, 4.4]
        rows = [["length $\\omega$", "$0$ to $3$", "$4$ to $7$", "$8$ to $15$", "$16$ to $31$"], ["grain", "$1$", "$2$", "$4$", "$8$"], ["exact?", "yes", "no", "no", "no"]]
        ys = [-0.75, -1.35, -1.95]
        cells = VGroup()
        for r, (row, y) in enumerate(zip(rows, ys)):
            line = VGroup()
            for c, (s, x) in enumerate(zip(row, xs)):
                col = DIM if c == 0 else (LEAF if (r == 2 and c == 1) else (NEG if r == 2 else INK))
                line.add(tex(s, 28, col).move_to([x, y, 0]))
            cells.add(line)
        rule = Line([-5.4, -1.05, 0], [5.4, -1.05, 0], color=FAINT, stroke_width=2)
        df = tex(r"grain: the largest power of two $\le \omega/2$, but at least $1$", 30).move_to([0, -2.75, 0])
        self.play(FadeIn(cells[0]), FadeIn(cells[1]), Create(rule), run_time=span * 0.3)
        hi = SurroundingRectangle(VGroup(cells[0][3], cells[1][3]), color=HI, buff=0.1)
        w11 = math(r"\omega = 11", 28, HI).next_to(hi, UP, buff=0.08)
        self.play(Create(hi), FadeIn(w11), run_time=span * 0.15)
        self.play(Write(df), run_time=span * 0.35)
        self.hold("c10.grain")

        self.at("c10.longshort")
        span = self.left("c10.longshort")
        fine = tex("fine", 26, PRICE).move_to([xs[1], -3.4, 0])
        coarse = tex("coarse", 26, PRICE).move_to([xs[4], -3.4, 0])
        fc = Arrow(fine.get_right(), coarse.get_left(), buff=0.2, color=PRICE, stroke_width=3)
        self.play(FadeOut(hi), FadeOut(w11), FadeIn(fine), GrowArrow(fc), FadeIn(coarse), run_time=span * 0.35)
        self.play(FadeIn(cells[2]), run_time=span * 0.2)
        self.play(Indicate(cells[2][1], color=LEAF, scale_factor=1.4), run_time=span * 0.25)
        self.hold("c10.longshort")

        self.at("c10.aligned")
        span = self.left("c10.aligned")
        name = tex("aligned labels", 40, HI).to_edge(UP, buff=0.4)
        self.play(ReplacementTransform(say, name), run_time=min(0.9, span * 0.5))
        self.hold("c10.aligned")
        self.clear()

        self.at("c10.check")
        span = self.left("c10.check")
        q1 = tex("1. Are the balls still good enough?", 38)
        q2 = tex("2. Why is the queue now cheap?", 38)
        qs = VGroup(q1, q2).arrange(DOWN, buff=0.6, aligned_edge=LEFT)
        self.play(FadeIn(q1, shift=0.2 * UP), run_time=span * 0.3)
        self.play(FadeIn(q2, shift=0.2 * UP), run_time=span * 0.3)
        self.hold("c10.check")
        self.play(qs.animate.scale(0.7).to_corner(UL, buff=0.35).set_opacity(0.0), run_time=0.35)
        self.remove(qs)

    # -- the three properties of labels ------------------------------------------------
    def properties(self):
        self.at("c10.props")
        span = self.left("c10.props")
        head = tex("a cut uses three properties of the labels", 32).to_edge(UP, buff=0.4)
        xs = [-4.4, 0.0, 4.4]
        cards = VGroup()
        for x, name in zip(xs, ["Order", "Edges", "Stretch"]):
            r = RoundedRectangle(width=4.0, height=2.5, corner_radius=0.18, stroke_color=PRICE, stroke_width=3, fill_color=BG, fill_opacity=1).move_to([x, 1.15, 0])
            t = tex(name, 36, PRICE).next_to(r.get_top(), DOWN, buff=0.22)
            cards.add(VGroup(r, t))
        self.play(FadeIn(head), LaggedStart(*[FadeIn(c, shift=0.2 * UP) for c in cards], lag_ratio=0.2), run_time=min(span * 0.9, 1.6))

        bodies = [
            tex(r"vertices are settled\\in the order of their labels", 28),
            VGroup(math(r"d(v) \le d(u) + \omega", 34), tex(r"for an edge $(u,v)$ of length $\omega$", 24, DIM)).arrange(DOWN, buff=0.2),
            VGroup(math(r"d(v) \le \operatorname{dist}(v) \le 2\,d(v)", 32), tex(r"label $d$, true distance dist", 24, DIM)).arrange(DOWN, buff=0.2),
        ]
        for b, x in zip(bodies, xs):
            b.move_to([x, 0.9, 0])
        for cue, i in (("c10.order", 0), ("c10.edges", 1), ("c10.stretch", 2)):
            self.at(cue)
            span = self.left(cue)
            self.play(Indicate(cards[i][1], color=HI), FadeIn(bodies[i], shift=0.1 * UP), run_time=min(span * 0.6, 1.5))
            self.hold(cue)

        self.at("c10.hold")
        span = self.left("c10.hold")
        f1 = math(r"r + \omega/2 \;\le\; r \oplus \omega \;\le\; r + \omega", 38).move_to([-1.6, -1.0, 0])
        t1 = tex("early by less than half the edge", 26, DIM).next_to(f1, RIGHT, buff=0.4)
        f2 = math(r"r \le r' \;\Rightarrow\; r \oplus \omega \le r' \oplus \omega", 38).move_to([-1.6, -2.0, 0])
        t2 = tex("a later departure never arrives earlier", 26, DIM).next_to(f2, RIGHT, buff=0.4)
        VGroup(f1, f2).align_to(np.array([-6.3, 0, 0]), LEFT)
        t1.next_to(f1, RIGHT, buff=0.4)
        t2.next_to(f2, RIGHT, buff=0.4)

        def check(c):
            return VMobject(color=LEAF, stroke_width=7).set_points_as_corners([LEFT * 0.22 + UP * 0.02, LEFT * 0.05 + DOWN * 0.16, RIGHT * 0.25 + UP * 0.22]).move_to(c[0].get_corner(UR) + np.array([-0.4, -0.35, 0]))

        self.play(Write(f1), FadeIn(t1), run_time=span * 0.22)
        self.play(Create(check(cards[1])), Create(check(cards[2])), Indicate(cards[1][0], color=LEAF), Indicate(cards[2][0], color=LEAF), run_time=span * 0.18)
        self.play(Write(f2), FadeIn(t2), run_time=span * 0.22)
        self.play(Create(check(cards[0])), Indicate(cards[0][0], color=LEAF), run_time=span * 0.15)
        self.hold("c10.hold")

        self.at("c10.fine")
        span = self.left("c10.fine")
        s1 = tex("skins and peels are still hard to cross", 30, LEAF).move_to([0, -2.9, 0])
        s2 = tex("pieces at most twice as wide as intended, which is allowed for", 30, LEAF).move_to([0, -3.4, 0])
        self.play(FadeIn(s1, shift=0.1 * UP), run_time=span * 0.25)
        self.play(FadeIn(s2, shift=0.1 * UP), run_time=span * 0.25)
        self.hold("c10.fine")
        self.clear()

    # -- an aligned search by hand (App. A.2) ------------------------------------------
    def example(self):
        P = lambda x, y: [-5.4 + 1.45 * x, 1.75 + 1.05 * y]
        pos = {"s": P(0, 0), "v1": P(2, 1), "v2": P(2, -1), "v3": P(4.5, 1), "v4": P(4.5, -1), "v5": P(7, 0)}
        ed = [("s", "v1", 3), ("s", "v2", 9), ("v1", "v2", 5), ("v1", "v3", 11), ("v2", "v3", 6), ("v2", "v4", 2), ("v4", "v3", 3), ("v3", "v5", 7), ("v4", "v5", 13)]
        g = WGraph(pos, ed, size=30, label_dir={"s": LEFT, "v1": UP, "v2": DOWN, "v3": UP, "v4": DOWN, "v5": UP})
        side = {"s": LEFT, "v1": UP, "v2": DOWN, "v3": UP, "v4": DOWN, "v5": RIGHT}
        anchor = {"s": g.name["s"], "v1": g.name["v1"], "v2": g.name["v2"], "v3": g.name["v3"], "v4": g.name["v4"], "v5": g.v["v5"]}

        def key(k, val, col=PRICE):
            return math(str(val), 32, col).next_to(anchor[k], side[k], buff=0.12)

        self.at("c10.example")
        span = self.left("c10.example")
        self.play(Create(g), run_time=max(span * 0.9, 0.5))
        hdr = VGroup(tex("settled", 24, DIM).move_to([-5.9, -0.45, 0]), tex("label", 24, DIM).move_to([-4.85, -0.45, 0]),
                     tex(r"proposals: $r+\omega$, rounded down to a multiple of the grain", 24, DIM).move_to([-4.3, -0.45, 0], aligned_edge=LEFT))
        rule = Line([-6.5, -0.68, 0], [6.6, -0.68, 0], color=FAINT, stroke_width=2)

        tags = {}
        steps = [
            ("c10.s", "s", 0, [("v1", r"$v_1$: $0+3=3$, grain $1$ $\to$ $3$.", 3, True), ("v2", r"$v_2$: $0+9=9$, grain $4$ $\to$ $8$.", 8, True)]),
            ("c10.v1", "v1", 3, [("v2", r"$v_2$: $3+5=8$, grain $2$ $\to$ $8$.", 8, False), ("v3", r"$v_3$: $3+11=14$, grain $4$ $\to$ $12$.", 12, True)]),
            ("c10.v2", "v2", 8, [("v3", r"$v_3$: $8+6=14$, grain $2$ $\to$ $14$, not better.", 14, False), ("v4", r"$v_4$: $8+2=10$, grain $1$ $\to$ $10$.", 10, True)]),
            ("c10.v4", "v4", 10, [("v3", r"$v_3$: $10+3=13$, grain $1$ $\to$ $13$, not better.", 13, False), ("v5", r"$v_5$: $10+13=23$, grain $4$ $\to$ $20$.", 20, True)]),
            ("c10.v3", "v3", 12, [("v5", r"$v_5$: $12+7=19$, grain $2$ $\to$ $18$.", 18, True)]),
            ("c10.v5", "v5", 18, []),
        ]
        first = True
        for r, (cue, u, lab, props) in enumerate(steps):
            self.at(cue)
            span = self.left(cue)
            y = -0.98 - 0.46 * r
            c1 = math(g._tex(u), 28).move_to([-5.9, y, 0])
            c2 = math(str(lab), 28, LEAF).move_to([-4.85, y, 0])
            anims = [FadeIn(c1), FadeIn(c2), g.v[u].animate.set_color(LEAF).scale(1.3)]
            if u in tags:
                anims.append(tags[u].animate.set_color(LEAF))
            else:
                tags[u] = key(u, lab, LEAF)
                anims.append(FadeIn(tags[u]))
            if first:
                anims += [FadeIn(hdr), Create(rule)]
                first = False
            self.play(*anims, run_time=min(span * 0.18, 1.0))
            x = -4.3
            for v, words, val, better in props:
                t = tex(words, 26, INK if better else DIM).move_to([x, y, 0], aligned_edge=LEFT)
                x = t.get_right()[0] + 0.3
                e = g.e[u, v]
                part = [Indicate(e, color=HI, scale_factor=1.0), FadeIn(t, shift=0.1 * RIGHT)]
                if better:
                    nt = key(v, val)
                    if v in tags:
                        part.append(Transform(tags[v], nt))
                    else:
                        tags[v] = nt
                        part.append(FadeIn(nt, scale=0.6))
                else:
                    part.append(Indicate(tags[v], color=NEG if val > 12 else HI))
                self.play(*part, run_time=span * 0.72 / max(len(props), 1) * 0.85)
            if not props:
                t = tex(r"---", 26, DIM).move_to([x, y, 0], aligned_edge=LEFT)
                self.play(FadeIn(t), run_time=min(0.4, span * 0.3))
            self.hold(cue)

        self.at("c10.compare")
        span = self.left("c10.compare")
        d3 = math(r"13\,/\,12", 32).next_to(anchor["v3"], UP, buff=0.12)
        d5 = math(r"20\,/\,18", 32).next_to(anchor["v5"], RIGHT, buff=0.12)
        for d in (d3, d5):
            d[0][:2].set_color(DIM)
            d[0][3:].set_color(LEAF)
        leg = tex(r"true distance\,/\,aligned label", 26).move_to([3.6, 3.35, 0])
        leg[0][:12].set_color(DIM)
        leg[0][13:].set_color(LEAF)
        self.play(Transform(tags["v3"], d3), Transform(tags["v5"], d5), FadeIn(leg), run_time=span * 0.35)
        early = tex("a little early, as promised", 30, HI).move_to([3.3, -3.45, 0])
        self.play(Indicate(tags["v3"], color=HI), Indicate(tags["v5"], color=HI), FadeIn(early), run_time=span * 0.35)
        self.hold("c10.compare")
        self.clear()

    # -- why Dijkstra still works: FIFO connections ----------------------------------
    def fifo(self):
        self.at("c10.fifo")
        span = self.left("c10.fifo")
        head = tex(r"an edge of length $11$ as a connection: enter at $r$, arrive at $r \oplus 11$", 32).to_edge(UP, buff=0.4)
        yt, yb = 1.7, -0.6
        top = time_axis(yt, word="enter", above=True)
        bot = time_axis(yb, word="arrive")
        self.play(FadeIn(head), FadeIn(top), FadeIn(bot), run_time=span * 0.15)
        deps = list(range(4, 13))
        arr = [4 * ((d + 11) // 4) for d in deps]
        lines = VGroup(*[Line([tx(d), yt - 0.08, 0], [tx(a), yb + 0.08, 0], color=PEEL, stroke_width=3) for d, a in zip(deps, arr)])
        ddots = VGroup(*[Dot([tx(d), yt, 0], radius=0.07, color=PEEL) for d in deps])
        adots = VGroup(*[Dot([tx(a), yb, 0], radius=0.09, color=PEEL) for a in sorted(set(arr))])
        self.play(LaggedStart(*[AnimationGroup(FadeIn(dd), Create(ln)) for dd, ln in zip(ddots, lines)], lag_ratio=0.3), FadeIn(adots), run_time=span * 0.35)
        nv = tex("a later departure never arrives earlier: the lines never cross", 30, LEAF).move_to([0, -2.1, 0])
        self.play(FadeIn(nv, shift=0.1 * UP), run_time=span * 0.15)
        ok = tex("the condition under which earliest-arrival searches stay correct", 30, HI).move_to([0, -2.85, 0])
        self.play(FadeIn(ok, shift=0.1 * UP), run_time=span * 0.15)
        self.hold("c10.fifo")
        self.clear()

    # -- the queue (Fig. 29) -------------------------------------------------------------
    def lowbits(self):
        self.at("c10.queue")
        span = self.left("c10.queue")
        ya = 0.5
        head = tex("The queue", 40).to_edge(UP, buff=0.4)
        ax = time_axis(ya, word="key")
        ax[3].move_to([tx(-0.2), ya + 0.4, 0], aligned_edge=LEFT)
        clock = Line([tx(9), ya - 0.25, 0], [tx(9), ya + 0.3, 0], color=NEG, stroke_width=5)
        cl = tex("clock at $9$", 26, NEG).move_to([tx(9), ya - 0.75, 0])
        self.play(FadeIn(head), FadeIn(ax), FadeIn(clock), FadeIn(cl), run_time=max(span * 0.9, 0.4))

        self.at("c10.low")
        span = self.left("c10.low")
        recs = [(12, 4, 0), (16, 16, 0), (20, 4, 0), (20, 4, 1), (24, 8, 0)]
        boxes = VGroup()
        for k, lowb, lvl in recs:
            sq = Square(0.44, stroke_color=PEEL, stroke_width=2.5, fill_color=PEEL, fill_opacity=0.35).move_to([tx(k), ya + 0.5 + 0.5 * lvl, 0])
            boxes.add(VGroup(sq, math(str(lowb), 24).move_to(sq)))
        self.play(LaggedStart(*[FadeIn(b, shift=0.2 * DOWN) for b in boxes], lag_ratio=0.2), run_time=span * 0.3)
        bins = [("12", "01", "1", "00", "4"), ("16", "", "1", "0000", "16"), ("20", "10", "1", "00", "4"), ("24", "1", "1", "000", "8")]
        table = VGroup()
        for i, (n, a, b, c, lb) in enumerate(bins):
            parts = [p for p in (f"{n} = ", a, b, c, r"_2") if p]
            m = MathTex(*parts, font_size=30, color=INK, tex_template=TEX)
            m[2 if a else 1].set_color(HI)
            y = -1.15 - 0.45 * i
            m.move_to([-5.9, y, 0], aligned_edge=LEFT)
            w = tex(f"lowest set bit ${lb}$", 28, DIM).move_to([-3.4, y, 0], aligned_edge=LEFT)
            table.add(VGroup(m, w))
        self.play(LaggedStart(*[FadeIn(t) for t in table], lag_ratio=0.3), run_time=span * 0.35)
        f1 = math(r"\operatorname{low}(r') \;\ge\; \operatorname{gr}(\omega)", 38, HI).move_to([3.4, -1.3, 0])
        f1t = tex("a multiple of the grain", 26, DIM).next_to(f1, DOWN, buff=0.15)
        self.play(Write(f1), FadeIn(f1t), run_time=span * 0.2)
        self.hold("c10.low")

        self.at("c10.ahead")
        span = self.left("c10.ahead")
        win = DoubleArrow([tx(9), ya + 1.75, 0], [tx(25), ya + 1.75, 0], buff=0, color=HI, stroke_width=3, tip_length=0.16, max_tip_length_to_length_ratio=0.05)
        wl = tex(r"less than $4$ grains ahead of the clock", 26, HI).next_to(win, UP, buff=0.1)
        f2 = math(r"0 \;\le\; r' - r \;<\; 4\operatorname{low}(r')", 38, HI).move_to([3.4, -2.6, 0])
        f2t = tex(r"since the grain is more than a quarter of $\omega$", 26, DIM).next_to(f2, DOWN, buff=0.15)
        self.play(GrowFromCenter(win), FadeIn(wl), run_time=span * 0.3)
        self.play(Write(f2), FadeIn(f2t), run_time=span * 0.35)
        self.hold("c10.ahead")

        self.at("c10.word")
        span = self.left("c10.word")
        bits_hdr = VGroup(tex("lowest bit", 28, DIM), *[math(str(b), 30) for b in (1, 2, 4, 8, 16)])
        bits_row = VGroup(tex("in the word", 28, DIM), *[math(str(b), 32, HI if b else DIM) for b in (0, 0, 1, 1, 1)])
        for i, (h, w) in enumerate(zip(bits_hdr, bits_row)):
            x = -5.3 if i == 0 else -3.9 + 0.85 * i
            h.move_to([x, -1.55, 0])
            w.move_to([x, -2.3, 0])
        wrule = Line([-6.4, -1.92, 0], [0.4, -1.92, 0], color=FAINT, stroke_width=2)
        wordbox = SurroundingRectangle(VGroup(*bits_row[1:]), color=PRICE, buff=0.15, corner_radius=0.08)
        wl2 = tex("one machine word", 26, PRICE).next_to(wordbox, DOWN, buff=0.15)
        self.play(FadeOut(table), FadeOut(VGroup(f1, f1t, f2, f2t)), run_time=span * 0.15)
        self.play(FadeIn(bits_hdr), FadeIn(bits_row), Create(wrule), Create(wordbox), FadeIn(wl2), run_time=span * 0.5)
        self.hold("c10.word")

        self.at("c10.next")
        span = self.left("c10.next")
        self.play(Indicate(bits_row[3], color=HI, scale_factor=1.6), Indicate(bits_hdr[3], color=HI, scale_factor=1.4), run_time=span * 0.2)
        cands = VGroup(*[Line([tx(k), ya - 0.2, 0], [tx(k), ya + 0.2, 0], color=HI, stroke_width=7) for k in (12, 16, 20, 24)])
        xs = VGroup(*[math(r"\times", 26, DIM).move_to([tx(k), ya + 0.35, 0]) for k in (10, 11)])
        nx = tex(r"the next key is $12$, $16$, $20$ or $24$;\\$10$ and $11$ are never looked at", 28).move_to([3.5, -2.0, 0])
        self.play(FadeIn(cands), FadeIn(xs), FadeIn(nx), FadeOut(win), FadeOut(wl), run_time=span * 0.3)
        jump = CurvedArrow([tx(9), ya + 0.45, 0], [tx(12) - 0.3, ya + 0.5, 0], angle=-0.9, color=NEG, stroke_width=4, tip_length=0.15)
        jl = tex("one jump", 26, NEG).next_to(jump, UP, buff=0.1)
        self.play(Create(jump), FadeIn(jl), clock.animate.move_to([tx(12), ya + 0.025, 0]), cl.animate.become(tex("clock at $12$", 26, NEG).move_to([tx(12), ya - 0.75, 0])), run_time=span * 0.3)
        self.hold("c10.next")

        self.at("c10.constant")
        span = self.left("c10.constant")
        self.play(FadeOut(VGroup(bits_hdr, bits_row, wrule, wordbox, wl2, nx)), run_time=span * 0.08)
        c1 = tex(r"a constant number of steps per edge", 36, COST).move_to([0, -1.25, 0])
        c2 = tex(r"no clever data structure, not even an instruction that finds a bit:", 28, DIM).move_to([0, -2.1, 0])
        c3 = math(r"\text{lowest bit of } x \;=\; x - \bigl(x \mathbin{\&} (x-1)\bigr)", 34).move_to([0, -2.8, 0])
        self.play(Write(c1), run_time=span * 0.25)
        self.play(FadeIn(c2), run_time=span * 0.2)
        self.play(FadeIn(c3), run_time=span * 0.2)
        self.hold("c10.constant")

        self.at("c10.checked")
        span = self.left("c10.checked")
        chk = VMobject(color=LEAF, stroke_width=10).set_points_as_corners([LEFT * 0.4, LEFT * 0.1 + DOWN * 0.32, RIGHT * 0.5 + UP * 0.42])
        ct = tex("checked in the formal proof:\\\\a constant bound on instructions per operation", 30, LEAF)
        grp = VGroup(chk, ct).arrange(RIGHT, buff=0.4).move_to([0, -2.3, 0])
        self.play(FadeOut(VGroup(c2, c3)), run_time=span * 0.12)
        self.play(Create(chk), FadeIn(ct), run_time=span * 0.4)
        self.hold("c10.checked")
        self.clear(0.8)
