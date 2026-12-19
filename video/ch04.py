"""Chapter 4: balls, cores and skins, the ordered merge and its rounds (Figs. 6, 7, 18)."""

from common import *  # noqa: F403

# The region S of Fig. 6 in its own coordinates: a rounded box with the ball's center at C.
SW, SH = 8.6, 5.0
C = np.array([-1.0, 0.0, 0])
R1, R2 = 1.6, 2.3  # the radii r < r'
PTS = [
    (-1.6, 0.6), (-0.3, 0.5), (-1.2, -0.9), (-0.4, -0.6), (-1.9, -0.3), (-1.0, 1.15), (-2.3, 0.5),  # core
    (0.9, 0.3), (-1.0, -1.95), (-2.9, 0.6), (0.3, 1.4), (-2.4, -1.3), (0.6, -1.2), (-1.6, 2.0),  # skin
    (2.0, 1.2), (3.2, 0.2), (2.5, -1.5), (1.6, -0.4), (-3.7, -1.6), (-3.6, 1.6), (1.2, 1.9), (1.6, -2.0), (3.6, -0.8),  # outside
]


def mt(*parts, size: float = 36, color=INK) -> MathTex:
    return MathTex(*parts, font_size=size, color=color, tex_template=TEX)


def dist(p) -> float:
    return float(np.linalg.norm(np.array([*p, 0]) - C))


def ball_picture(kind: str, scale: float = 1.0, at=ORIGIN, dot: float = 0.09) -> VGroup:
    """Fig. 6: the region S with core and skin ("S"), or one of its two pieces ("pad", "rest")."""
    g = VGroup()
    box = RoundedRectangle(width=SW, height=SH, corner_radius=0.5, color=INK, stroke_width=3)
    core = Circle(R1, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1).move_to(C)
    skin = Annulus(inner_radius=R1, outer_radius=R2, stroke_width=0, fill_color=SKIN, fill_opacity=0.3).move_to(C)
    inner = Circle(R1, color=CORE, stroke_width=2).move_to(C)
    outer = Circle(R2, color=SKIN, stroke_width=2).move_to(C)
    keep = [p for p in PTS if kind == "S" or (kind == "pad" and dist(p) <= R2) or (kind == "rest" and dist(p) > R1)]
    dots = VGroup(*[Dot([*p, 0], radius=dot / scale, color=INK) for p in keep]).set_z_index(3)
    if kind == "S":
        g.add(box, skin, core, inner, outer)
    elif kind == "pad":
        g.add(skin, core, Circle(R2, color=INK, stroke_width=4).move_to(C), DashedVMobject(Circle(R1, color=CORE, stroke_width=2).move_to(C), num_dashes=30))
    else:
        hole = Circle(R1, stroke_width=0, fill_color=BG, fill_opacity=1).move_to(C)
        fill = RoundedRectangle(width=SW, height=SH, corner_radius=0.5, stroke_width=0, fill_color=DIM, fill_opacity=0.18)
        g.add(fill, skin, hole, box, DashedVMobject(Circle(R2, color=SKIN, stroke_width=2).move_to(C), num_dashes=40), Circle(R1, color=INK, stroke_width=4).move_to(C))
    g.add(dots)
    g.dots = dots
    g.keep = keep
    g.scale(scale, about_point=ORIGIN).shift(at)
    return g


class Ch04(NarratedScene):
    chapter = "04"

    def construct(self):
        self.plan()
        self.balls()
        self.pieces()
        self.danger()
        self.copies()
        self.descents()
        self.crossings()
        self.tension()
        self.finish()

    def fit(self, cue: str, share: float = 1.0, most: float = 1.0) -> float:
        return max(0.2, min(most, share * self.left(cue)))

    # -- the recursion in one picture ------------------------------------------------
    def plan(self):
        self.at("c04.plan")
        span = self.left("c04.plan")
        S = VGroup(RoundedRectangle(width=2.4, height=1.8, corner_radius=0.3, color=INK, stroke_width=3), math("S", 40)).move_to([-5.0, 0, 0])
        p1 = VGroup(RoundedRectangle(width=1.7, height=1.1, corner_radius=0.25, color=CORE, stroke_width=3), tex("piece", 28)).move_to([-0.6, 1.1, 0])
        p2 = VGroup(RoundedRectangle(width=1.7, height=1.1, corner_radius=0.25, color=CORE, stroke_width=3), tex("piece", 28)).move_to([-0.6, -1.1, 0])
        a1 = VGroup(Arrow([-3.6, 0.3, 0], [-1.6, 1.0, 0], color=DIM, stroke_width=3), Arrow([-3.6, -0.3, 0], [-1.6, -1.0, 0], color=DIM, stroke_width=3))
        l1 = tex("split", 30, DIM).move_to([-2.7, 1.2, 0])
        loops = VGroup()
        for p in (p1, p2):
            arc = Arc(radius=0.4, start_angle=-0.6 * PI, angle=1.5 * PI, arc_center=p.get_right() + 0.55 * RIGHT, color=PRICE, stroke_width=3)
            arc.add_tip(tip_length=0.14)
            loops.add(arc)
        l2 = tex("calls itself", 28, PRICE).move_to([1.2, 0, 0])
        a2 = VGroup(Arrow([2.0, 1.0, 0], [3.6, 0.3, 0], color=DIM, stroke_width=3), Arrow([2.0, -1.0, 0], [3.6, -0.3, 0], color=DIM, stroke_width=3))
        l3 = tex("merge", 30, DIM).move_to([2.9, 1.2, 0])
        T = VGroup(RoundedRectangle(width=2.4, height=1.8, corner_radius=0.3, color=PRICE, stroke_width=3), math("S", 40)).move_to([5.0, 0, 0])
        tp = tex("prices", 30, PRICE).next_to(T, DOWN, buff=0.2)
        head = tex("a correction is a recursion", 40).move_to([0, 3.0, 0])
        self.play(FadeIn(head), FadeIn(S), run_time=0.12 * span)
        self.play(GrowArrow(a1[0]), GrowArrow(a1[1]), FadeIn(l1), FadeIn(p1), FadeIn(p2), run_time=0.2 * span)
        self.play(Create(loops), FadeIn(l2), p1[0].animate.set_color(PRICE), p2[0].animate.set_color(PRICE), run_time=0.25 * span)
        self.play(GrowArrow(a2[0]), GrowArrow(a2[1]), FadeIn(l3), FadeIn(T), FadeIn(tp), run_time=0.22 * span)
        self.hold("c04.plan")
        self.clear()

    # -- balls -----------------------------------------------------------------------
    def balls(self):
        self.at("c04.ball")
        span = self.left("c04.ball")
        at = np.array([0, -0.55, 0])
        S = ball_picture("S", 1.0, at)
        box, dots = S[0], S.dots
        sl = math("S", 36).move_to(at + np.array([SW / 2 - 0.4, SH / 2 - 0.4, 0]))
        center = Dot(C + at, radius=0.12, color=HI).set_z_index(4)
        dots.set_z_index(3)
        head = tex("a split grows a ball around a center", 38).move_to([0, 3.1, 0])
        self.play(Create(box), FadeIn(dots), FadeIn(sl), FadeIn(head), run_time=0.3 * span)
        self.play(FadeIn(center, scale=2), run_time=0.15 * span)
        r = ValueTracker(0.01)
        ring = always_redraw(lambda: Circle(radius=max(r.get_value(), 0.01), color=HI, stroke_width=3).move_to(C + at).set_z_index(2))
        pts = [np.array([*p, 0]) + at for p in PTS]

        def light(m):
            for d, p in zip(m, pts):
                d.set_color(HI if np.linalg.norm(p - C - at) <= r.get_value() else INK)

        dots.add_updater(light)
        self.add(ring)
        self.play(r.animate.set_value(R1), run_time=0.45 * span, rate_func=linear)

        self.at("c04.outball")
        span = self.left("c04.outball")
        ra = Arrow(C + at, C + at + R1 * np.array([np.cos(1.05), np.sin(1.05), 0]), buff=0, color=HI, stroke_width=3, tip_length=0.15).set_z_index(4)
        rl = math("r", 32, HI).move_to(ra.get_center() + np.array([-0.22, 0.13, 0]))
        h2 = tex(r"out-ball of radius $r$: every vertex the center reaches", 34).move_to([0, 3.15, 0])
        h3 = tex(r"with positive length at most $r$", 34).move_to([0, 2.55, 0])
        self.play(GrowArrow(ra), FadeIn(rl), FadeOut(head), FadeIn(h2), run_time=0.3 * span)
        self.play(FadeIn(h3), run_time=0.2 * span)
        self.hold("c04.outball")

        self.at("c04.dijkstra")
        span = self.left("c04.dijkstra")
        d2 = tex(r"found by Dijkstra, on lengths $\max(c, 0)$", 34, LEAF).move_to([0, 2.55, 0])
        self.play(FadeOut(h3), FadeIn(d2), run_time=0.15 * span)
        self.play(r.animate.set_value(0.01), run_time=0.2 * span)
        self.play(r.animate.set_value(R1), run_time=0.5 * span, rate_func=linear)

        self.at("c04.inball")
        span = self.left("c04.inball")
        i1 = tex(r"in-ball: the same with every edge reversed", 34).move_to([0, 3.15, 0])
        i2 = tex("Mikan grows both; the pictures show one", 30, DIM).move_to([0, 2.55, 0])
        u, v = np.array([5.1, 1.2, 0]), np.array([6.3, 1.2, 0])
        ends = VGroup(Dot(u, radius=0.08, color=INK), Dot(v, radius=0.08, color=INK))
        flip = Arrow(u, v, buff=0.12, color=INK, stroke_width=3, tip_length=0.16)
        self.play(FadeOut(h2), FadeOut(d2), FadeIn(i1), run_time=0.15 * span)
        self.play(FadeIn(ends), GrowArrow(flip), run_time=0.1 * span)
        self.play(Rotate(flip, PI), run_time=0.2 * span)
        self.play(FadeIn(i2), run_time=0.15 * span)
        self.hold("c04.inball")
        self.play(FadeOut(VGroup(i1, i2, flip, ends)), run_time=0.4)

        # two radii: core and skin
        self.at("c04.radii")
        span = self.left("c04.radii")
        r2 = ValueTracker(R1)
        ring2 = always_redraw(lambda: Circle(radius=r2.get_value(), color=SKIN, stroke_width=3).move_to(C + at).set_z_index(2))
        self.add(ring2)
        ra2 = Arrow(C + at, C + at + R2 * np.array([np.cos(-0.26), np.sin(-0.26), 0]), buff=0, color=SKIN, stroke_width=3, tip_length=0.15).set_z_index(4)
        rl2 = math("r'", 32, SKIN).move_to(ra2.get_end() + np.array([0.1, -0.35, 0]))
        hr = tex(r"two radii, close together: $r < r'$", 36).move_to([0, 3.1, 0])
        dots.remove_updater(light)
        self.play(FadeIn(hr), r2.animate.set_value(R2), run_time=0.4 * span)
        self.play(GrowArrow(ra2), FadeIn(rl2), run_time=0.3 * span)

        self.at("c04.core")
        span = self.left("c04.core")
        core = Circle(R1, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1).move_to(C + at)
        skin = Annulus(inner_radius=R1, outer_radius=R2, stroke_width=0, fill_color=SKIN, fill_opacity=0.3).move_to(C + at)
        cl = tex("core", 30).move_to(C + at + np.array([0.0, -0.45, 0])).set_z_index(4)
        kl = tex("skin", 30, SKIN).move_to(C + at + np.array([0, (R1 + R2) / 2, 0]))
        ring.clear_updaters()
        ring2.clear_updaters()
        self.play(FadeOut(hr), FadeIn(core), center.animate.set_color(INK), dots.animate.set_color(INK), ring.animate.set_color(CORE), run_time=0.25 * span)
        self.bring_to_back(core)
        self.play(FadeIn(cl), run_time=0.15 * span)
        self.play(FadeIn(skin), FadeIn(kl), run_time=0.25 * span)
        self.bring_to_back(skin)
        self.hold("c04.core")
        self.big = VGroup(skin, core, box, ring, ring2, dots, center, sl)
        self.marks = VGroup(ra, rl, ra2, rl2, cl, kl)

    # -- the two pieces (Fig. 6) --------------------------------------------------------
    def pieces(self):
        self.at("c04.pieces")
        span = self.left("c04.pieces")
        sc, y = 0.4, 0.5
        pad = ball_picture("pad", sc, np.array([0.2, y, 0]), dot=0.06)
        rest = ball_picture("rest", sc, np.array([4.6, y, 0]), dot=0.06)
        arrow = math(r"\Rightarrow", 48, DIM).move_to([-2.0, y, 0])
        n1 = tex("piece 1: the pad", 30).move_to([0.2, -1.1, 0])
        n2 = tex("piece 2: the rest", 30).move_to([4.6, -1.1, 0])
        d1 = tex("core $+$ skin", 30, DIM).next_to(n1, DOWN, buff=0.2)
        d2 = tex("$S$ without the core", 30, DIM).next_to(n2, DOWN, buff=0.2)
        sl = self.big[-1]
        self.big.remove(sl)
        s2 = math("S", 32).move_to([-4.6 + sc * (SW / 2 - 0.45), y + sc * (SH / 2) + 0.3, 0])
        self.play(FadeOut(self.marks), FadeOut(sl), self.big.animate.scale(sc).move_to([-4.6, y, 0]), run_time=0.2 * span)
        self.play(FadeIn(s2), FadeIn(arrow), FadeIn(pad, shift=0.5 * RIGHT), run_time=0.2 * span)
        self.play(FadeIn(n1), FadeIn(d1), run_time=0.12 * span)
        self.play(FadeIn(rest, shift=0.5 * RIGHT), run_time=0.2 * span)
        self.play(FadeIn(n2), FadeIn(d2), run_time=0.12 * span)
        self.hold("c04.pieces")

        self.at("c04.twice")
        span = self.left("c04.twice")
        skin_dots = VGroup()
        for pic in (pad, rest):
            for d, p in zip(pic.dots, pic.keep):
                if R1 < dist(p) <= R2:
                    skin_dots.add(d)
        tw = tex(r"both pieces are solved recursively: the skin is solved twice", 32, HI).move_to([0, -2.9, 0])
        self.play(*[d.animate.set_color(HI).scale(1.6) for d in skin_dots], run_time=0.3 * span)
        self.play(FadeIn(tw, shift=0.1 * UP), run_time=0.25 * span)
        self.hold("c04.twice")
        self.clear()

    # -- overlap compounds ----------------------------------------------------------------
    def danger(self):
        self.at("c04.danger")
        head = tex("overlap is dangerous", 44, NEG).move_to([0, 3.0, 0])
        self.play(Write(head), run_time=self.fit("c04.danger", 0.7, 1.0))

        self.at("c04.compound")
        span = self.left("c04.compound")
        ax = Axes(x_range=[0, 50, 10], y_range=[0, 120, 20], x_length=7.5, y_length=4.2,
                  axis_config={"color": DIM, "include_numbers": True, "font_size": 26, "include_tip": False, "decimal_number_config": {"num_decimal_places": 0, "color": DIM}}).move_to([-1.6, -0.5, 0])
        xl = tex("level", 28, DIM).next_to(ax.x_axis, DOWN, buff=0.45)
        yl = tex("work", 28, DIM).next_to(ax.y_axis, UP, buff=0.15)
        k = ValueTracker(0)
        curve = always_redraw(lambda: ax.plot(lambda x: 1.1 ** x, x_range=[0, max(k.get_value(), 0.01)], color=NEG, stroke_width=4))
        rule = tex(r"each level duplicates a tenth: $\times 1.1$", 30).move_to([0, 2.2, 0])
        lv = Integer(0, font_size=40, color=INK)
        wk = Integer(1, font_size=40, color=NEG)
        lt = tex("level", 30, DIM)
        wt = tex(r"work $\times$", 30, DIM)
        read = VGroup(VGroup(lt, lv).arrange(RIGHT, buff=0.25), VGroup(wt, wk).arrange(RIGHT, buff=0.2)).arrange(DOWN, buff=0.4, aligned_edge=LEFT).move_to([4.9, 0.2, 0])
        lv.add_updater(lambda m: m.set_value(int(round(k.get_value()))))
        wk.add_updater(lambda m: m.set_value(int(1.1 ** k.get_value())))
        self.play(FadeIn(rule), Create(ax), FadeIn(xl), FadeIn(yl), FadeIn(read), run_time=0.2 * span)
        self.add(curve)
        self.play(k.animate.set_value(50), run_time=0.6 * span, rate_func=linear)
        lv.clear_updaters()
        wk.clear_updaters()
        end = math(r"1.1^{50} \approx 117", 40, NEG).next_to(read, DOWN, buff=0.5)
        self.play(FadeIn(end, shift=0.1 * UP), run_time=0.12 * span)
        self.hold("c04.compound")
        curve.clear_updaters()
        self.clear()

        self.at("c04.why")
        q = tex("so why overlap at all?", 44, HI).move_to([0, 0.5, 0])
        self.play(Write(q), run_time=self.fit("c04.why", 0.7, 1.0))
        self.at("c04.merge")
        a = tex("because of how the pieces are put back together", 36).next_to(q, DOWN, buff=0.5)
        self.play(FadeIn(a, shift=0.1 * UP), run_time=self.fit("c04.merge", 0.5, 1.0))
        self.hold("c04.merge")
        self.clear()

    # -- the merge: two lanes of copies ------------------------------------------------------
    def copies(self):
        y1, y2 = -0.9, 0.9
        core_x, skin_x, out_x = [-4.4, -3.5, -2.6, -1.8], [-0.9, -0.3, 0.3], [1.3, 2.2, 3.1, 4.0, 4.9, 5.8]
        jit = [0.25, -0.2, 0.15, -0.25, 0.2, -0.15, 0.25, -0.2, 0.2, -0.25, 0.15, -0.2, 0.25]
        xs = core_x + skin_x + out_x
        J = dict(zip(xs, jit))
        lane1 = Rectangle(width=5.6, height=1.4, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.45).move_to([-2.2, y1, 0])
        lane2 = Rectangle(width=7.7, height=1.4, stroke_color=DIM, stroke_width=2, fill_color=DIM, fill_opacity=0.15).move_to([2.65, y2, 0])
        band = Rectangle(width=1.8, height=3.2, stroke_width=0, fill_color=SKIN, fill_opacity=0.16).move_to([-0.3, 0, 0])
        kl = tex("skin", 28, SKIN).move_to([-0.3, 1.95, 0])
        n1 = tex("pad", 30).next_to(lane1, LEFT, buff=0.15)
        n2 = tex("rest", 30).next_to(lane2, LEFT, buff=0.15)
        P1 = {x: Dot([x, y1 + J[x], 0], radius=0.1, color=INK) for x in core_x + skin_x}
        P2 = {x: Dot([x, y2 + J[x], 0], radius=0.1, color=INK) for x in skin_x + out_x}
        p1 = math("p_1", 34, PRICE).move_to([-2.2, -2.0, 0])
        p2 = math("p_2", 34, PRICE).move_to([2.65, 1.95, 0])
        head = tex("prices on the pad, and separately on the rest", 36).move_to([0, 3.1, 0])

        self.at("c04.copies")
        span = self.left("c04.copies")
        self.play(FadeIn(head), FadeIn(lane1), FadeIn(lane2), FadeIn(band), FadeIn(kl), FadeIn(n1), FadeIn(n2), run_time=0.25 * span)
        self.play(LaggedStart(*[FadeIn(d, scale=0.5) for d in [*P1.values(), *P2.values()]], lag_ratio=0.04), run_time=0.3 * span)
        self.play(FadeIn(p1), FadeIn(p2), run_time=0.2 * span)

        self.at("c04.disagree")
        span = self.left("c04.disagree")
        h2 = mt(r"\text{on the skin: }", r"p_1(v) \ne p_2(v)", size=38).move_to([0, 3.1, 0])
        h2[1].set_color(PRICE)
        h3 = tex("keep two copies of every skin vertex, one in each piece", 36).move_to([0, 3.1, 0])
        links = VGroup(*[DashedLine(P1[x].get_center(), P2[x].get_center(), color=HI, stroke_width=3, dash_length=0.08, buff=0.12) for x in skin_x])
        self.play(FadeOut(head), FadeIn(h2), run_time=0.2 * span)
        self.play(*[Indicate(P1[x], color=HI) for x in skin_x], *[Indicate(P2[x], color=HI) for x in skin_x], run_time=0.25 * span)
        self.play(FadeOut(h2), FadeIn(h3), Create(links), *[P1[x].animate.set_color(HI) for x in skin_x], *[P2[x].animate.set_color(HI) for x in skin_x], run_time=0.3 * span)

        self.at("c04.order")
        span = self.left("c04.order")
        m1 = tex("1", 40, HI).next_to(n1, UP, buff=0.12)
        m2 = tex("2", 40, HI).next_to(n2, UP, buff=0.12)
        h4 = tex("an order: the pad first, the rest second", 36).move_to([0, 3.1, 0])
        self.play(FadeOut(h3), FadeIn(h4), FadeIn(m1, scale=0.6), run_time=0.35 * span)
        self.play(FadeIn(m2, scale=0.6), run_time=0.3 * span)

        self.at("c04.within")
        span = self.left("c04.within")
        h5 = tex("inside one piece, every edge is non-negative under its prices", 34).move_to([0, 3.1, 0])

        def edge(a, b, color, w=3):
            return Arrow(a.get_center(), b.get_center(), buff=0.13, color=color, stroke_width=w, tip_length=0.14, max_tip_length_to_length_ratio=0.3)

        inner = VGroup(
            edge(P1[-4.4], P1[-3.5], LEAF), edge(P1[-2.6], P1[-3.5], LEAF), edge(P1[-1.8], P1[-0.9], LEAF),
            edge(P2[3.1], P2[4.0], LEAF), edge(P2[4.9], P2[4.0], LEAF), edge(P2[4.9], P2[5.8], LEAF),
        )
        ge = VGroup(math(r"\ge 0", 30, LEAF).move_to([-3.95, y1 - 0.5, 0]), math(r"\ge 0", 30, LEAF).move_to([4.45, y2 + 0.48, 0]))
        self.play(FadeOut(h4), FadeIn(h5), run_time=0.15 * span)
        self.play(LaggedStart(*[GrowArrow(e) for e in inner], lag_ratio=0.1), run_time=0.35 * span)
        self.play(FadeIn(ge), run_time=0.2 * span)

        self.at("c04.down")
        span = self.left("c04.down")
        h6 = tex("a step down, from the rest to the pad", 36).move_to([0, 3.1, 0])
        down = VGroup(edge(P2[-0.9], P1[-1.8], INK, 4))
        q = VGroup(*[math("?", 32, DIM).next_to(d.get_center(), RIGHT, buff=0.1) for d in down])
        self.play(FadeOut(h5), FadeIn(h6), LaggedStart(*[GrowArrow(d) for d in down], lag_ratio=0.3), FadeIn(q), run_time=0.25 * span)
        k2 = math(r"p_2 + K", 34, PRICE).move_to(p2)
        kk = tex(r"one large constant $K$ on all prices of the rest", 30, PRICE).move_to([2.9, 2.45, 0])
        self.play(Transform(p2, k2), FadeIn(kk), run_time=0.3 * span)
        self.play(FadeOut(q), down.animate.set_color(LEAF), run_time=0.2 * span)

        self.at("c04.up")
        span = self.left("c04.up")
        h7 = tex("only a step up, from the pad to the rest, can be negative", 34, NEG).move_to([0, 3.1, 0])
        up = VGroup(edge(P1[0.3], P2[2.2], NEG, 5))
        self.play(FadeOut(h6), FadeIn(h7), FadeOut(kk), run_time=0.2 * span)
        self.play(LaggedStart(*[GrowArrow(u) for u in up], lag_ratio=0.3), run_time=0.4 * span)
        self.hold("c04.up")
        self.lanes = (lane1, lane2, n1, n2, m1, m2)
        self.junk = VGroup(band, kl, *P1.values(), *P2.values(), p1, p2, links, inner, ge, down, up, h7)

    # -- descents and rounds (Fig. 18) ----------------------------------------------------
    def descents(self):
        lane1, lane2, n1, n2, m1, m2 = self.lanes
        y1, y2 = -0.9, 0.9
        self.at("c04.descent")
        span = self.left("c04.descent")
        L1 = Rectangle(width=11.0, height=1.4, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.45).move_to([0.6, y1, 0])
        L2 = Rectangle(width=11.0, height=1.4, stroke_color=DIM, stroke_width=2, fill_color=DIM, fill_opacity=0.15).move_to([0.6, y2, 0])
        N1 = VGroup(tex("1", 36, HI), tex("pad", 30)).arrange(DOWN, buff=0.1).next_to(L1, LEFT, buff=0.15)
        N2 = VGroup(tex("2", 36, HI), tex("rest", 30)).arrange(DOWN, buff=0.1).next_to(L2, LEFT, buff=0.15)
        self.play(FadeOut(self.junk), ReplacementTransform(lane1, L1), ReplacementTransform(lane2, L2),
                  ReplacementTransform(VGroup(m1, n1), N1), ReplacementTransform(VGroup(m2, n2), N2), run_time=0.2 * span)

        def P(x, lane):
            return np.array([-4.6 + (x - 0.5) * 10.0 / 10.4, y2 if lane == 2 else y1, 0])

        d1 = [(0.5, 2), (1.8, 2), (2.5, 1), (3.7, 1), (4.4, 1), (5.4, 1)]
        d2 = [(6.1, 2), (7.2, 2), (7.9, 1), (8.8, 1)]
        d3 = [(9.5, 2), (10.9, 2)]
        segs = []
        for d in (d1, d2, d3):
            pts = [P(*q) for q in d]
            path = VMobject(color=INK, stroke_width=4).set_points_as_corners(pts)
            segs.append(VGroup(path, *[Dot(p, radius=0.08, color=INK) for p in pts]))
        ups = [Arrow(P(*d1[-1]), P(*d2[0]), buff=0.08, color=NEG, stroke_width=6, tip_length=0.2), Arrow(P(*d2[-1]), P(*d3[0]), buff=0.08, color=NEG, stroke_width=6, tip_length=0.2)]
        cap = tex(r"a walk, step by step $\rightarrow$", 30, DIM).move_to([0, 3.1, 0])
        self.play(FadeIn(cap), Create(segs[0]), run_time=0.25 * span)
        self.play(GrowArrow(ups[0]), run_time=0.1 * span)
        self.play(Create(segs[1]), run_time=0.15 * span)
        self.play(GrowArrow(ups[1]), run_time=0.1 * span)
        self.play(Create(segs[2]), run_time=0.1 * span)

        self.at("c04.descent-name")
        span = self.left("c04.descent-name")
        braces = VGroup()
        for i, d in enumerate((d1, d2, d3)):
            b = BraceBetweenPoints(np.array([P(*d[0])[0], -1.75, 0]), np.array([P(*d[-1])[0], -1.75, 0]), DOWN, color=INK)
            braces.add(VGroup(b, tex(f"descent {i + 1}", 28).next_to(b, DOWN, buff=0.1)))
        self.play(LaggedStart(*[FadeIn(b, shift=0.1 * UP) for b in braces], lag_ratio=0.25), run_time=self.fit("c04.descent-name", 0.8, 1.5))

        self.at("c04.round")
        span = self.left("c04.round")
        h = tex("each step up ends a descent and costs one more round", 34).move_to([0, 3.1, 0])
        bf = tex("Bellman--Ford pass", 28, NEG)
        bfs = VGroup(*[bf.copy().next_to(u.get_center(), UP, buff=0.0).set_y(2.05) for u in ups])
        pointers = VGroup(*[Line(b.get_bottom() + 0.05 * DOWN, u.get_center() + 0.25 * UP, color=NEG, stroke_width=2) for b, u in zip(bfs, ups)])
        dj = VGroup(*[tex("Dijkstra", 28, LEAF).next_to(b, DOWN, buff=0.08) for b in braces])
        note = tex("(a bucket queue: linear time)", 26, LEAF).move_to([0, -3.45, 0])
        self.play(FadeOut(cap), FadeIn(h), run_time=0.12 * span)
        self.play(FadeIn(bfs), Create(pointers), run_time=0.25 * span)
        self.play(LaggedStart(*[FadeIn(d) for d in dj], lag_ratio=0.3), run_time=0.25 * span)
        self.play(FadeIn(note), run_time=0.12 * span)
        self.hold("c04.round")
        self.clear()

    # -- how many steps up: the skin crossings (Fig. 7) ----------------------------------------
    def crossings(self):
        self.at("c04.count")
        span = self.left("c04.count")
        q = tex("how many steps up can a cheapest walk be forced to make?", 36, HI).move_to([0, 3.1, 0])
        self.play(Write(q), run_time=0.5 * span)

        ox, oy = -6.3, -0.9  # Fig. 7 drawn at scale 1 from this corner

        def F(x, y):
            return np.array([ox + x, oy + y, 0])

        core = Polygon(F(0, 0), F(3.2, 0), F(3.2, 2.7), F(0, 2.7), stroke_width=0, fill_color=CORE_FILL, fill_opacity=1)
        skin = Polygon(F(3.2, 0), F(4.5, 0), F(4.5, 2.7), F(3.2, 2.7), stroke_width=0, fill_color=SKIN, fill_opacity=0.3)
        frame = VGroup(Rectangle(width=9.2, height=2.7, color=INK, stroke_width=3).move_to(F(4.6, 1.35)), Line(F(3.2, 0), F(3.2, 2.7), color=INK, stroke_width=2), Line(F(4.5, 0), F(4.5, 2.7), color=INK, stroke_width=2))
        labels = VGroup(tex("core", 28).move_to(F(1.6, 3.0)), tex("skin", 28, SKIN).move_to(F(3.85, 3.0)), tex("outside the pad", 28).move_to(F(6.85, 3.0)))
        axis = VGroup(Arrow(F(5.4, -0.85), F(8.4, -0.85), buff=0, color=DIM, stroke_width=2, tip_length=0.15), tex("distance from the center", 26, DIM).move_to(F(6.9, -1.2)))
        pts = [(8.6, 2.35), (1.3, 2.05), (6.9, 1.65), (1.9, 1.25), (7.6, 0.85), (2.4, 0.4)]
        legs = [Arrow(F(*pts[i]), F(*pts[i + 1]), buff=0, color=NEG if i % 2 else INK, stroke_width=6 if i % 2 else 4, tip_length=0.18) for i in range(5)]
        start = Dot(F(*pts[0]), radius=0.09, color=INK)
        q.generate_target()
        q.target.scale(0.85).move_to([0, 3.45, 0])

        self.at("c04.stay")
        span = self.left("c04.stay")
        self.play(MoveToTarget(q), FadeIn(core), FadeIn(skin), Create(frame), FadeIn(labels), FadeIn(axis), run_time=0.25 * span)
        padb = BraceBetweenPoints(F(0, 2.7) + 0.55 * UP, F(4.5, 2.7) + 0.55 * UP, UP, color=CORE)
        padl = tex("the pad's copy", 26, CORE).next_to(padb, UP, buff=0.05)
        self.play(FadeIn(start), GrowArrow(legs[0]), run_time=0.3 * span)
        self.play(FadeIn(padb), FadeIn(padl), FadeOut(q), run_time=0.25 * span)

        self.at("c04.must")
        span = self.left("c04.must")
        self.play(GrowArrow(legs[1]), run_time=0.3 * span)
        cross = Dot(F(4.5, 2.05 + (1.65 - 2.05) * (4.5 - 1.3) / (6.9 - 1.3)), radius=0.1, color=HI)
        cross2 = Dot(F(4.5, 1.25 + (0.85 - 1.25) * (4.5 - 1.9) / (7.6 - 1.9)), radius=0.1, color=HI)
        stepup = VGroup(Dot(radius=0.1, color=HI), tex("leaving the pad:", 28, HI), tex("a step up", 28, HI))
        stepup[1].next_to(stepup[0], RIGHT, buff=0.2)
        stepup[2].next_to(stepup[1], DOWN, buff=0.1, aligned_edge=LEFT)
        stepup.move_to([4.95, 1.4, 0])
        self.play(FadeIn(cross, scale=2), FadeIn(stepup), run_time=0.2 * span)
        self.play(GrowArrow(legs[2]), run_time=0.3 * span)

        self.at("c04.trip")
        span = self.left("c04.trip")
        self.play(GrowArrow(legs[3]), run_time=0.3 * span)
        self.play(FadeIn(cross2, scale=2), run_time=0.1 * span)
        self.play(GrowArrow(legs[4]), run_time=0.25 * span)

        self.at("c04.skin")
        span = self.left("c04.skin")
        th = BraceBetweenPoints(F(3.2, -0.1), F(4.5, -0.1), DOWN, color=INK)
        thl = math("r' - r", 28).next_to(th, DOWN, buff=0.08)
        side = VGroup(tex("an outward trip", 28, NEG), tex("has positive length", 28, NEG), tex(r"more than $r' - r$", 28, NEG)).arrange(DOWN, buff=0.12, aligned_edge=LEFT).move_to([4.95, 0.45, 0])
        self.play(GrowFromCenter(th), FadeIn(thl), run_time=0.3 * span)
        self.play(FadeIn(side, shift=0.1 * LEFT), run_time=0.35 * span)
        self.hold("c04.skin")

        self.at("c04.example")
        span = self.left("c04.example")
        thl3 = math("r' - r = 3", 28).next_to(th, DOWN, buff=0.08)
        e1 = math(r"\text{each trip} \ge 4", 32)
        e2 = math(r"\text{pos.\ length} < 2\Delta = 40", 32)
        e3 = math(r"\text{trips} < 40/4 = 10", 32)
        e4 = math(r"\le 9 \text{ trips} \ \Rightarrow\ 10 \text{ rounds}", 32, HI)
        ex = VGroup(e1, e2, e3, e4).arrange(DOWN, buff=0.28, aligned_edge=LEFT).move_to([5.0, 0.55, 0])
        self.play(Transform(thl, thl3), FadeOut(side), FadeOut(stepup), run_time=0.12 * span)
        self.play(FadeIn(e1, shift=0.1 * UP), run_time=0.13 * span)
        self.play(FadeIn(e2, shift=0.1 * UP), run_time=0.13 * span)
        self.play(FadeIn(e3, shift=0.1 * UP), run_time=0.13 * span)
        self.play(FadeIn(e4, shift=0.1 * UP), run_time=0.13 * span)
        self.play(Circumscribe(e4, color=HI), run_time=0.15 * span)
        self.hold("c04.example")

        self.at("c04.general")
        span = self.left("c04.general")
        g1 = tex(r"\emph{crossing cost} of the cover: the positive length needed to leave a descent", 30, PRICE).move_to([0, -2.9, 0])
        self.play(FadeOut(axis), FadeIn(g1, shift=0.1 * UP), run_time=0.35 * span)

        self.at("c04.rule")
        span = self.left("c04.rule")
        rule = math(r"\text{rounds} \approx \frac{2\Delta}{\text{crossing cost}}", 44, HI).move_to([0, -2.75, 0])
        self.play(FadeOut(g1), FadeIn(rule), run_time=0.3 * span)
        box = SurroundingRectangle(rule, color=HI, buff=0.15)
        self.play(Create(box), run_time=0.3 * span)
        self.hold("c04.rule")

        # the work of a merge: a rectangle
        self.at("c04.cost")
        span = self.left("c04.cost")
        fig = VGroup(core, skin, frame, labels, start, *legs, padb, padl, cross, cross2, th, thl, ex)
        self.play(FadeOut(fig), VGroup(rule, box).animate.move_to([0, 2.6, 0]), run_time=0.15 * span)
        o = np.array([-3.2, -2.4, 0])
        rect = Rectangle(width=5.6, height=2.9, stroke_color=COST, stroke_width=3, fill_color=COST, fill_opacity=0.25).move_to(o + np.array([2.8, 1.45, 0]))
        xa = Arrow(o, o + np.array([6.4, 0, 0]), buff=0, color=DIM, stroke_width=2, tip_length=0.15)
        ya = Arrow(o, o + np.array([0, 3.5, 0]), buff=0, color=DIM, stroke_width=2, tip_length=0.15)
        xl = tex("rounds", 30, DIM).next_to(xa, DOWN, buff=0.15)
        yl = VGroup(tex("mass scanned", 28, DIM), tex("per round", 28, DIM)).arrange(DOWN, buff=0.08).next_to(ya, LEFT, buff=0.2)
        wl = tex("work", 40, COST).move_to(rect)
        mass = tex("mass: each vertex counted with its edges", 28, DIM).move_to([3.9, -3.3, 0])
        self.play(Create(xa), Create(ya), FadeIn(xl), FadeIn(yl), run_time=0.2 * span)
        self.play(GrowFromEdge(rect, LEFT), FadeIn(wl), run_time=0.3 * span)
        self.play(FadeIn(mass), run_time=0.15 * span)
        self.hold("c04.cost")
        self.clear()

    # -- the tension ------------------------------------------------------------------------
    def tension(self):
        self.at("c04.tension")
        span = self.left("c04.tension")
        c = np.array([0, -0.2, 0])
        core = Circle(1.3, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1).move_to(c)
        outer = ValueTracker(1.75)
        skin = always_redraw(lambda: Annulus(inner_radius=1.3, outer_radius=outer.get_value(), stroke_width=0, fill_color=SKIN, fill_opacity=0.35).move_to(c))
        head = tex("the tension", 44).move_to([0, 3.0, 0])
        radii = [0.5, 0.9, 1.1, 1.38, 1.45, 1.6, 1.7, 1.85, 2.0, 2.15, 2.3, 2.42, 1.52, 1.95, 2.2, 0.8, 1.42, 1.66]
        spots = [c + r * np.array([np.cos(2.4 * i + 1.6), np.sin(2.4 * i + 1.6), 0]) for i, r in enumerate(radii)]
        dots = VGroup(*[Dot(q, radius=0.07, color=INK) for q in spots]).set_z_index(3)

        def shade(m):
            for d, r in zip(m, radii):
                d.set_color(INK if r <= 1.3 else HI if r <= outer.get_value() else DIM)

        dots.add_updater(shade)
        self.play(FadeIn(core), FadeIn(skin), FadeIn(dots), FadeIn(head), run_time=self.fit("c04.tension", 0.7, 1.0))

        self.at("c04.thick")
        span = self.left("c04.thick")
        lt = VGroup(tex("the merge wants", 30, DIM), tex("a thick skin:", 34, LEAF), tex("crossing it is expensive,", 28), tex("so rounds are few", 28)).arrange(DOWN, buff=0.15).move_to([-4.7, -0.2, 0])
        al = Arrow([-3.0, -0.2, 0], [-2.0, -0.2, 0], color=LEAF, stroke_width=4, buff=0)
        self.play(FadeIn(lt, shift=0.1 * RIGHT), GrowArrow(al), run_time=0.3 * span)
        self.play(outer.animate.set_value(2.5), run_time=0.45 * span)

        self.at("c04.thin")
        span = self.left("c04.thin")
        rt = VGroup(tex("the recursion wants", 30, DIM), tex("few skin vertices:", 34, NEG), tex("each one of them", 28), tex("is solved twice", 28)).arrange(DOWN, buff=0.15).move_to([4.7, -0.2, 0])
        ar = Arrow([3.0, -0.2, 0], [2.0, -0.2, 0], color=NEG, stroke_width=4, buff=0)
        self.play(FadeIn(rt, shift=0.1 * LEFT), GrowArrow(ar), run_time=0.3 * span)
        self.play(outer.animate.set_value(1.45), run_time=0.45 * span)

        self.at("c04.next")
        span = self.left("c04.next")
        q = tex("how bad is this tension?", 36, HI).move_to([0, -3.0, 0])
        self.play(outer.animate.set_value(2.0), FadeIn(q, shift=0.1 * UP), run_time=0.5 * span)
        self.hold("c04.next")
        skin.clear_updaters()
        dots.clear_updaters()
        self.clear(0.8)
