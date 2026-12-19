"""Chapter 14: the heavy ending (Figs. 25b, 36), one whole call (Figs. 16, 37), small calls."""

from common import *  # noqa: F403

LEAF_FILL = interpolate_color(ManimColor(BG), ManimColor(LEAF), 0.55)  # a solid pale green, for leaves drawn over peels


def band(center, r_in: float, r_out: float, color=PEEL, opacity: float = 0.3) -> Annulus:
    """A ring of the given radii, for a peel drawn around a round cut."""
    return Annulus(inner_radius=r_in, outer_radius=r_out, fill_color=color, fill_opacity=opacity, stroke_width=0).move_to(center)


def box(w: float, h: float, fill=CORE_FILL, opacity: float = 1.0, label: str | None = None, size: float = 30, stroke=INK) -> VGroup:
    r = Rectangle(width=w, height=h, fill_color=fill, fill_opacity=opacity, stroke_color=stroke, stroke_width=2)
    g = VGroup(r)
    if label:
        g.add(math(label, size).move_to(r))
    return g


class Ch14(NarratedScene):
    chapter = "14"

    def construct(self):
        self.heavy_ending()
        self.middle_piece()
        self.storyboard()
        self.last_pieces()
        self.small_calls()
        self.finish()

    # -- timing within a line -------------------------------------------------------
    def beat(self, cue: str, frac: float) -> None:
        """Wait until that fraction of the line has been spoken."""
        c = self.cues[cue]
        dt = c["start"] + frac * c["secs"] - self.time
        if dt > 1e-3:
            self.wait(dt)

    def span(self, cue: str, a: float, b: float) -> float:
        """Most of the time between two fractions of a line, for one animation."""
        return max(0.88 * (b - a) * self.cues[cue]["secs"], 0.2)

    # -- the heavy ending (Fig. 25b with two peels on each thin cut) -------------------------
    def heavy_ending(self):
        c = np.array([-2.2, -0.35, 0])
        rad, off = 1.7, 0.75
        oc, ic = c + off * LEFT, c + off * RIGHT
        region = RoundedRectangle(width=8.6, height=5.0, corner_radius=0.3, color=INK, stroke_width=3).move_to(c + 0.15 * UP)
        r_lab = math("R", 40).move_to(region.get_corner(UR) + np.array([-0.4, -0.4, 0]))
        seeds = Ellipse(width=0.95, height=0.55, fill_color=LEAF, fill_opacity=0.55, stroke_color=LEAF, stroke_width=2).move_to(c)
        t_lab = math("T", 30, INK).move_to(c)
        balls = VGroup(
            Circle(radius=rad, color=MASS, stroke_width=4, fill_color=MASS, fill_opacity=0.12).move_to(oc),
            Circle(radius=rad, color=MASS, stroke_width=4, fill_color=MASS, fill_opacity=0.12).move_to(ic),
        )
        for b in balls:
            b.save_state()
            b.scale(0.28, about_point=c)
        names = VGroup(tex("out-ball", 28).move_to(oc + np.array([-1.3, rad + 0.32, 0])), tex("in-ball", 28).move_to(ic + np.array([1.3, rad + 0.32, 0])))
        heavy = VGroup(tex("heavy", 28, MASS).move_to(oc + np.array([-1.05, 0.0, 0])), tex("heavy", 28, MASS).move_to(ic + np.array([1.05, 0.0, 0])))

        cue = "c14.heavy"
        self.at(cue)
        self.play(Create(region), FadeIn(r_lab), FadeIn(seeds), FadeIn(t_lab), run_time=self.span(cue, 0, 0.25))
        self.play(*[Restore(b) for b in balls], run_time=self.span(cue, 0.25, 0.65))
        self.play(FadeIn(names), FadeIn(heavy, scale=0.8), run_time=self.span(cue, 0.65, 1.0))

        cue = "c14.ending"
        self.at(cue)
        title = tex("A heavy ending", 46).to_edge(UP, buff=0.35)
        self.play(Write(title), run_time=self.span(cue, 0, 0.8))

        # two thin cuts around T, two peels each, on the ending grid
        cue = "c14.how"
        self.at(cue)
        cuts = VGroup(*[Circle(radius=rad, color=INK, stroke_width=5).move_to(p) for p in (oc, ic)])
        self.play(*[ReplacementTransform(b, k) for b, k in zip(balls, cuts)], FadeOut(heavy), run_time=self.span(cue, 0, 0.12))
        like = tex(r"as in the heavy outcome\\of a local split", 28, DIM).move_to([4.75, 2.2, 0])
        self.play(FadeIn(like, shift=0.2 * UP), run_time=self.span(cue, 0.12, 0.3))
        self.beat(cue, 0.42)
        outer = VGroup(*[band(p, rad - 0.3, rad + 0.3, PEEL, 0.28) for p in (oc, ic)])
        inner = VGroup(*[band(p, rad - 0.09, rad + 0.09, PEEL, 0.9) for p in (oc, ic)])
        key_in = VGroup(Rectangle(width=0.45, height=0.28, fill_color=PEEL, fill_opacity=0.9, stroke_width=0), tex("inner peel", 26)).arrange(RIGHT, buff=0.2)
        key_out = VGroup(Rectangle(width=0.45, height=0.28, fill_color=PEEL, fill_opacity=0.28, stroke_width=0), tex("outer peel", 26)).arrange(RIGHT, buff=0.2)
        keys = VGroup(tex("two peels each", 30, PEEL), key_in, key_out).arrange(DOWN, aligned_edge=LEFT, buff=0.22).move_to([4.6, 0.55, 0])
        self.add(outer, inner)
        self.bring_to_front(cuts, seeds, t_lab)
        outer.set_opacity(0)
        inner.set_opacity(0)
        self.play(outer.animate.set_fill(opacity=0.28), inner.animate.set_fill(opacity=0.9), FadeIn(keys), run_time=self.span(cue, 0.42, 0.62))
        self.beat(cue, 0.66)
        x0, x1, x2, yr = 2.95, 4.65, 6.35, -1.75
        axis = Line([x0, yr, 0], [x2 + 0.2, yr, 0], color=DIM, stroke_width=3)
        ticks = VGroup(*[Line([x, yr - 0.1, 0], [x, yr + 0.1, 0], color=INK, stroke_width=3) for x in (x0, x1, x2)])
        tl = VGroup(math("0", 30).move_to([x0, yr - 0.4, 0]), math("D", 30).move_to([x1, yr - 0.4, 0]), math("2D", 30).move_to([x2, yr - 0.4, 0]))
        seg = Line([x1, yr, 0], [x2, yr, 0], color=HI, stroke_width=8)
        g_lab = tex("ending grid", 28, HI).move_to([(x1 + x2) / 2, yr + 0.85, 0])
        r_cap = tex("radius", 26, DIM).move_to([x0 + 0.55, yr + 0.45, 0])
        xc = 5.6
        mark = VGroup(
            Rectangle(width=0.7, height=0.3, fill_color=PEEL, fill_opacity=0.28, stroke_width=0).move_to([xc, yr, 0]),
            Rectangle(width=0.2, height=0.3, fill_color=PEEL, fill_opacity=0.9, stroke_width=0).move_to([xc, yr, 0]),
            Line([xc, yr - 0.22, 0], [xc, yr + 0.22, 0], color=INK, stroke_width=4),
        )
        self.play(Create(axis), FadeIn(ticks), FadeIn(tl), FadeIn(r_cap), run_time=self.span(cue, 0.66, 0.8))
        self.play(Create(seg), FadeIn(g_lab), FadeIn(mark), run_time=self.span(cue, 0.8, 1.0))

        # the three pieces become children
        cue = "c14.three"
        self.at(cue)
        out_c, in_c = Circle(radius=rad).move_to(oc), Circle(radius=rad).move_to(ic)
        mid = Intersection(out_c, in_c, fill_color=LEAF, fill_opacity=0.45, stroke_width=0)
        first = Difference(out_c, in_c, fill_color=CORE_FILL, fill_opacity=0.9, stroke_width=0)
        last = Difference(region.copy(), out_c, fill_color=CORE_FILL, fill_opacity=0.35, stroke_width=0)
        f_lab = tex("first", 28).move_to(oc + np.array([-0.95, -0.15, 0]))
        l_lab = tex("last", 28).move_to([1.15, -0.35, 0])
        m_lab = tex("middle", 26).move_to(c + 0.5 * UP)
        half = math(r"\lfloor \Delta/2 \rfloor", 30, HI).move_to(c + 0.55 * DOWN)
        kids = tex("three children", 32).move_to(like)
        self.play(
            FadeOut(outer), inner.animate.set_fill(opacity=0.35), FadeOut(seeds), FadeOut(t_lab), FadeOut(names),
            FadeIn(last), FadeIn(first), FadeIn(mid), ReplacementTransform(like, kids),
            run_time=self.span(cue, 0, 0.35),
        )
        self.bring_to_front(inner, cuts)
        self.play(LaggedStart(FadeIn(f_lab), FadeIn(m_lab), FadeIn(l_lab), lag_ratio=0.3), run_time=self.span(cue, 0.35, 0.65))
        self.play(FadeIn(half, scale=0.7), Indicate(mid, color=LEAF, scale_factor=1.04), run_time=self.span(cue, 0.65, 1.0))
        self.hold(cue)
        self.keep = dict(mid=mid, title=title, c=c)
        self.play(FadeOut(VGroup(region, r_lab, first, last, inner, cuts, keys, f_lab, l_lab, m_lab, half, kids, axis, ticks, tl, seg, g_lab, r_cap, mark)), run_time=0.4)

    # -- why the middle piece is small (Fig. 36), and what a heavy ending costs ----------------
    def middle_piece(self):
        mid, title, c = self.keep["mid"], self.keep["title"], self.keep["c"]
        cue = "c14.why"
        self.at(cue)
        q = tex("Why is the middle piece's diameter small?", 40, HI).to_edge(UP, buff=0.35)
        v = Dot(c + np.array([-0.3, 0.6, 0]), radius=0.1, color=INK)
        vp = Dot(c + np.array([0.25, -0.6, 0]), radius=0.1, color=INK)
        to = np.array([0, 0.3, 0]) - c
        self.play(ReplacementTransform(title, q), mid.animate.shift(to), run_time=self.span(cue, 0, 0.45))
        v.shift(to)
        vp.shift(to)
        vl = math("v", 32).next_to(v, LEFT, buff=0.12)
        vpl = math("v'", 32).next_to(vp, RIGHT, buff=0.12)
        self.play(FadeIn(VGroup(v, vp, vl, vpl), scale=0.6), run_time=self.span(cue, 0.45, 0.8))

        cue = "c14.why2"
        self.at(cue)
        y0 = 0.2
        zone = RoundedRectangle(width=4.8, height=2.0, corner_radius=0.4, fill_color=LEAF, fill_opacity=0.22, stroke_color=LEAF, stroke_width=3).move_to([0, y0, 0])
        z_cap = tex(r"the compact leaf $Z$ that supplied the seeds", 28, LEAF).next_to(zone, DOWN, buff=0.2)
        P = {"v": [-4.6, y0 + 0.3], "u": [-1.8, y0 + 0.3], "x": [0, y0], "u'": [1.8, y0 - 0.3], "v'": [4.6, y0 - 0.3]}
        dots = {k: Dot([*p, 0], radius=0.1, color=INK) for k, p in P.items()}
        labs = {k: math(k, 32).next_to(dots[k], DOWN if k in ("u'", "v'", "x") else UP, buff=0.15) for k in P}
        labs["x"].next_to(dots["x"], DOWN, buff=0.15)
        self.play(
            FadeOut(mid), FadeIn(zone), FadeIn(z_cap),
            v.animate.move_to(dots["v"]), vp.animate.move_to(dots["v'"]),
            vl.animate.move_to(labs["v"]), vpl.animate.move_to(labs["v'"]),
            run_time=self.span(cue, 0, 0.22),
        )
        self.play(*[FadeIn(dots[k], scale=0.5) for k in ("u", "x", "u'")], *[FadeIn(labs[k]) for k in ("u", "x", "u'")], run_time=self.span(cue, 0.22, 0.36))
        path = ["v", "u", "x", "u'", "v'"]
        arrows, bounds = VGroup(), VGroup()
        for a, b in zip(path, path[1:]):
            ar = Arrow(dots[a].get_center(), dots[b].get_center(), buff=0.14, color=PRICE, stroke_width=4, max_tip_length_to_length_ratio=0.12)
            d = normalize(ar.get_end() - ar.get_start())
            lb = math(r"\le 4D", 28, PRICE).move_to(ar.get_center() + 0.32 * rotate_vector(d, PI / 2))
            arrows.add(ar)
            bounds.add(lb)
        self.play(LaggedStart(*[AnimationGroup(GrowArrow(a), FadeIn(b)) for a, b in zip(arrows, bounds)], lag_ratio=0.5), run_time=self.span(cue, 0.36, 0.78))
        total = math(r"v \to v' \;\le\; 16D \;\le\; \lfloor \Delta/2 \rfloor", 40, PRICE).move_to([0, -2.3, 0])
        dd = math(r"D = \lfloor \Delta/32 \rfloor", 30, DIM).next_to(total, DOWN, buff=0.25)
        self.play(Write(total), FadeIn(dd), run_time=self.span(cue, 0.78, 1.0))
        self.hold(cue)
        self.clear()

        # earlier wide cuts survive; the three merges cost about L^{3/8} per unit of mass
        cue = "c14.survive"
        self.at(cue)
        head = tex("A heavy ending inside the wide chain", 40).to_edge(UP, buff=0.35)
        y = 0.9
        row = VGroup(
            box(1.2, 0.75, label=r"K_1^\circ"), box(0.45, 0.75, PEEL, 0.4),
            box(1.2, 0.75, label=r"K_3^\circ"), box(0.45, 0.75, PEEL, 0.4),
            box(4.2, 0.75, CORE_FILL, 0.35),
            box(0.45, 0.75, PEEL, 0.4), box(1.2, 0.75, label=r"K_2^\circ"),
        ).arrange(RIGHT, buff=0.08).move_to([0, y, 0])
        rbox = row[4]
        r_in = math("R", 32).move_to(rbox)
        self.play(FadeIn(head), LaggedStart(*[FadeIn(b, shift=0.1 * UP) for b in row], lag_ratio=0.1), FadeIn(r_in), run_time=self.span(cue, 0, 0.18))
        checks = VGroup()
        for i in (0, 2, 6):
            ck = VMobject(color=LEAF, stroke_width=6).set_points_as_corners([LEFT * 0.18 + UP * 0.02, LEFT * 0.04 + DOWN * 0.14, RIGHT * 0.22 + UP * 0.2]).next_to(row[i], UP, buff=0.18)
            checks.add(ck)
        kept = tex("earlier wide cuts: kept", 30, LEAF).next_to(row, UP, buff=0.75)
        self.play(LaggedStart(*[Create(k) for k in checks], lag_ratio=0.2), FadeIn(kept), run_time=self.span(cue, 0.18, 0.36))
        # R splits into first, middle, last around two thin cuts with two peels each
        x0, x1 = rbox.get_left()[0], rbox.get_right()[0]
        w = x1 - x0
        pieces = VGroup(
            Rectangle(width=0.3 * w, height=0.75, fill_color=CORE_FILL, fill_opacity=0.9, stroke_width=0).move_to([x0 + 0.15 * w, y, 0]),
            Rectangle(width=0.4 * w, height=0.75, fill_color=LEAF, fill_opacity=0.45, stroke_width=0).move_to([x0 + 0.5 * w, y, 0]),
            Rectangle(width=0.3 * w, height=0.75, fill_color=CORE_FILL, fill_opacity=0.5, stroke_width=0).move_to([x0 + 0.85 * w, y, 0]),
        )
        thin = VGroup()
        for xx in (x0 + 0.3 * w, x0 + 0.7 * w):
            thin.add(
                Rectangle(width=0.42, height=0.75, fill_color=PEEL, fill_opacity=0.3, stroke_width=0).move_to([xx, y, 0]),
                Rectangle(width=0.12, height=0.75, fill_color=PEEL, fill_opacity=0.9, stroke_width=0).move_to([xx, y, 0]),
                Line([xx, y - 0.45, 0], [xx, y + 0.45, 0], color=INK, stroke_width=4),
            )
        p_lab = VGroup(tex("first", 26).next_to(pieces[0], DOWN, buff=0.2), tex("middle", 26).next_to(pieces[1], DOWN, buff=0.2), tex("last", 26).next_to(pieces[2], DOWN, buff=0.2))
        self.beat(cue, 0.4)
        self.play(FadeOut(r_in), FadeIn(pieces), FadeIn(thin), FadeIn(p_lab), run_time=self.span(cue, 0.4, 0.55))
        three = tex("three merges around the two thin cuts", 30, COST).move_to([0, -0.9, 0])
        cost = math(r"\approx L^{3/8} \text{ per unit of mass of the call}", 42, COST).move_to([0, -2.0, 0])
        self.beat(cue, 0.56)
        self.play(FadeIn(three, shift=0.2 * UP), Indicate(thin, color=HI, scale_factor=1.03), run_time=self.span(cue, 0.56, 0.72))
        self.play(Write(cost), run_time=self.span(cue, 0.72, 1.0))
        self.hold(cue)
        self.clear()

    # -- one whole call: trial passes, then five phases (Fig. 16) -------------------------------
    def storyboard(self):
        cue = "c14.whole"
        self.at(cue)
        title = tex("One whole call", 46).to_edge(UP, buff=0.35)
        pos = {"a": [-6.1, 1.0], "b": [-5.1, 1.5], "c": [-5.0, 0.3], "d": [-4.1, 1.0], "e": [-5.9, -0.1]}
        g = WGraph(pos, [("a", "b", None), ("b", "d", None), ("a", "c", None), ("c", "d", None), ("e", "c", None), ("e", "a", None)], labels=False, radius=0.08)
        blob = RoundedRectangle(width=2.6, height=2.3, corner_radius=0.35, color=DIM, stroke_width=3).move_to(g)
        s_lab = math("S", 34).next_to(blob, DOWN, buff=0.15)
        self.play(Write(title), FadeIn(blob), Create(g), FadeIn(s_lab), run_time=self.span(cue, 0, 0.85))

        cue = "c14.trial"
        self.at(cue)
        bf = VGroup(RoundedRectangle(width=2.8, height=1.1, corner_radius=0.15, color=INK, stroke_width=3), tex(r"Bellman--Ford\\passes", 30)).move_to([-1.6, 0.6, 0])
        a0 = Arrow(blob.get_right(), bf.get_left(), buff=0.12, color=DIM, stroke_width=3)
        self.play(GrowArrow(a0), FadeIn(bf, shift=0.2 * RIGHT), run_time=self.span(cue, 0, 0.35))
        self.play(LaggedStart(*[Indicate(e, color=HI, scale_factor=1.1) for e in g.e.values()], lag_ratio=0.15), run_time=self.span(cue, 0.35, 0.95))

        rows = [
            (VGroup(math(r"|S| \le 16", 32, LEAF), tex(r": $|S|$ passes, always enough", 30)).arrange(RIGHT, buff=0.06), tex("the recursion stops here", 26, DIM)),
            (VGroup(tex("larger:", 30), tex("two passes", 30)).arrange(RIGHT, buff=0.2), tex("enough when little is wrong", 26, DIM)),
            (VGroup(tex("otherwise:", 30), tex("five phases", 30, PEEL)).arrange(RIGHT, buff=0.2), None),
        ]
        ys = [2.0, 0.6, -0.8]
        arrows, items = VGroup(), VGroup()
        for (main, sub), yy in zip(rows, ys):
            main.move_to([1.3, yy, 0], aligned_edge=LEFT)
            item = VGroup(main)
            if sub is not None:
                sub.next_to(main, DOWN, buff=0.15, aligned_edge=LEFT)
                item.add(sub)
            items.add(item)
            arrows.add(Arrow(bf.get_right(), [1.15, yy, 0], buff=0.1, color=DIM, stroke_width=3))
        cue = "c14.tiny"
        self.at(cue)
        self.play(GrowArrow(arrows[0]), FadeIn(items[0][0], shift=0.2 * RIGHT), run_time=self.span(cue, 0, 0.4))
        self.beat(cue, 0.6)
        self.play(FadeIn(items[0][1]), run_time=self.span(cue, 0.6, 0.85))
        cue = "c14.two"
        self.at(cue)
        self.play(GrowArrow(arrows[1]), FadeIn(items[1][0], shift=0.2 * RIGHT), run_time=self.span(cue, 0, 0.4))
        self.play(FadeIn(items[1][1]), run_time=self.span(cue, 0.45, 0.8))

        cue = "c14.phases"
        self.at(cue)
        self.play(GrowArrow(arrows[2]), FadeIn(items[2], shift=0.2 * RIGHT), run_time=self.span(cue, 0, 0.45))
        # the five panels
        names = ["1. Divide", "2. Decide", "3. Carve", "4. Solve", "5. Merge"]
        caps = [r"cut until the\\pieces are small", r"do the fat leaves\\own little?", r"if not: wide cuts,\\then divide again", r"recursion on\\every piece", r"peels first,\\then everything"]
        xs = [-5.3, -2.65, 0, 2.65, 5.3]
        py = 0.15
        panels = VGroup()
        for i, x in enumerate(xs):
            fr = RoundedRectangle(width=2.35, height=3.0, corner_radius=0.12, color=DIM, stroke_width=3).move_to([x, py, 0])
            nm = tex(names[i], 28).move_to([x, py + 1.18, 0])
            cp = tex(caps[i], 24, DIM).next_to(fr, DOWN, buff=0.18)
            panels.add(VGroup(fr, nm, cp))
        links = VGroup(*[Arrow(panels[i][0].get_right(), panels[i + 1][0].get_left(), buff=0.0, color=DIM, stroke_width=3, max_tip_length_to_length_ratio=0.5, tip_length=0.12) for i in range(4)])
        flow = VGroup(blob, g, s_lab, bf, a0, arrows, items)
        self.play(FadeOut(flow), LaggedStart(*[FadeIn(VGroup(p[0], p[1])) for p in panels], lag_ratio=0.1), FadeIn(links), run_time=self.span(cue, 0.45, 1.0))

        echo = [None]

        def say(s: str, cue: str, a: float, b: float, extra=()):
            new = tex(s, 30).move_to([0, -3.25, 0])
            anims = [FadeIn(new, shift=0.15 * UP)]
            if echo[0] is not None:
                anims.append(FadeOut(echo[0]))
            echo[0] = new
            self.play(*anims, *extra, run_time=self.span(cue, a, b))

        def focus(i: int) -> list:
            return [p[0].animate.set_color(HI if j == i else DIM) for j, p in enumerate(panels)]

        # 1 divide
        cue = "c14.divide"
        self.at(cue)
        o = np.array([xs[0], py - 0.25, 0])
        sx = 0.85
        rect = Rectangle(width=2.3 * sx, height=1.5, fill_color=CORE_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2).move_to(o + np.array([0, -0.15, 0]))
        lines = VGroup(*[Line(o + np.array([x * sx, -0.9, 0]), o + np.array([x * sx, 0.6, 0]), color=INK, stroke_width=2) for x in (-0.55, 0.05, 0.65)])
        lines.add(
            Line(o + np.array([-1.15 * sx, -0.1, 0]), o + np.array([-0.55 * sx, -0.1, 0]), color=INK, stroke_width=2),
            Line(o + np.array([0.05 * sx, -0.3, 0]), o + np.array([0.65 * sx, -0.3, 0]), color=INK, stroke_width=2),
            Line(o + np.array([0.65 * sx, 0.1, 0]), o + np.array([1.15 * sx, 0.1, 0]), color=INK, stroke_width=2),
        )
        green = Rectangle(width=0.6 * sx, height=1.5, fill_color=LEAF, fill_opacity=0.5, stroke_color=INK, stroke_width=2).move_to(o + np.array([-0.25 * sx, -0.15, 0]))
        self.play(*focus(0), FadeIn(rect), run_time=self.span(cue, 0, 0.2))
        self.play(LaggedStart(*[Create(ln) for ln in lines], lag_ratio=0.25), run_time=self.span(cue, 0.2, 0.55))
        self.play(FadeIn(green), FadeIn(panels[0][2]), run_time=self.span(cue, 0.55, 0.72))
        say(r"divide until every leaf is \emph{small} or \emph{compact}", cue, 0.72, 0.95)

        # 2 decide
        cue = "c14.decide"
        self.at(cue)
        o = np.array([xs[1], py - 0.2, 0])
        bar = VGroup(
            Rectangle(width=1.4 * sx, height=0.5, fill_color=CORE_FILL, fill_opacity=1, stroke_width=0).move_to(o + np.array([-0.45 * sx, 0, 0])),
            Rectangle(width=0.9 * sx, height=0.5, fill_color=LEAF, fill_opacity=0.5, stroke_width=0).move_to(o + np.array([0.7 * sx, 0, 0])),
            Rectangle(width=2.3 * sx, height=0.5, stroke_color=INK, stroke_width=2).move_to(o),
        )
        mid_line = DashedLine(o + np.array([0, -0.45, 0]), o + np.array([0, 0.5, 0]), color=HI, stroke_width=4, dash_length=0.08)
        half = tex("half", 26, HI).next_to(mid_line, UP, buff=0.08)
        self.play(*focus(1), FadeIn(bar[0]), FadeIn(bar[2]), run_time=self.span(cue, 0, 0.25))
        self.play(GrowFromEdge(bar[1], LEFT), run_time=self.span(cue, 0.25, 0.45))
        self.play(Create(mid_line), FadeIn(half), FadeIn(panels[1][2]), run_time=self.span(cue, 0.45, 0.65))
        say("the tolerance rule: can the compact leaves be afforded?", cue, 0.65, 0.95)

        # 3 carve
        cue = "c14.carve"
        self.at(cue)
        o = np.array([xs[2], py - 0.3, 0])
        s3 = 0.95
        fat = VGroup(
            Ellipse(width=2.2 * s3, height=1.5 * s3, fill_color=PEEL, fill_opacity=0.3, stroke_width=0),
            Ellipse(width=1.7 * s3, height=1.1 * s3, fill_color=PEEL, fill_opacity=0.9, stroke_width=0),
            Ellipse(width=1.0 * s3, height=0.5 * s3, fill_color=LEAF_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2),
            Ellipse(width=1.44 * s3, height=0.88 * s3, stroke_color=INK, stroke_width=5),
        ).move_to(o)
        loop = CurvedArrow(panels[2][0].get_top() + 0.05 * UP, panels[0][0].get_top() + 0.05 * UP, angle=0.55, color=PEEL, stroke_width=3, tip_length=0.16)
        again = tex("divide again", 26, PEEL).move_to(loop.point_from_proportion(0.5) + 0.3 * UP)
        self.play(*focus(2), FadeIn(fat[2]), run_time=self.span(cue, 0, 0.2))
        self.play(FadeIn(fat[0]), FadeIn(fat[1]), Create(fat[3]), run_time=self.span(cue, 0.2, 0.45))
        self.bring_to_front(fat[2], fat[3])
        self.play(FadeIn(panels[2][2]), run_time=self.span(cue, 0.45, 0.55))
        self.play(Create(loop), FadeIn(again), run_time=self.span(cue, 0.55, 0.75))
        say("if not: carve the fat leaves out by wide cuts, divide what is left", cue, 0.75, 0.97)

        # 4 solve
        cue = "c14.solve"
        self.at(cue)
        o = np.array([xs[3], py - 0.25, 0])
        sq = VGroup(*[Square(0.38, fill_color=CORE_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2).move_to(o + np.array([x * 0.85, y, 0])) for x, y in [(-0.8, 0.3), (-0.25, 0.3), (0.3, 0.3), (0.85, 0.3), (-0.55, -0.4), (0.05, -0.4), (0.65, -0.4)]])
        self.play(*focus(3), LaggedStart(*[FadeIn(s, scale=0.5) for s in sq], lag_ratio=0.15), run_time=self.span(cue, 0, 0.35))
        self.play(FadeIn(panels[3][2]), LaggedStart(*[Indicate(s, color=HI) for s in sq], lag_ratio=0.1), run_time=self.span(cue, 0.35, 0.65))
        say(r"recurse on the final leaves (or a heavy ending's pieces) and the wide pads", cue, 0.65, 0.95)

        # 5 merge
        cue = "c14.merge"
        self.at(cue)
        o = np.array([xs[4], py - 0.3, 0])
        nest = VGroup(
            Rectangle(width=2.3 * sx, height=1.45, fill_color=CORE_FILL, fill_opacity=0.7, stroke_color=INK, stroke_width=2),
            Rectangle(width=1.4 * sx, height=0.95, fill_color=PEEL, fill_opacity=0.3, stroke_color=INK, stroke_width=2),
            Rectangle(width=0.6 * sx, height=0.45, fill_color=PEEL, fill_opacity=0.9, stroke_color=INK, stroke_width=2),
        ).move_to(o)
        self.play(*focus(4), run_time=self.span(cue, 0, 0.12))
        self.play(LaggedStart(FadeIn(nest[2]), FadeIn(nest[1]), FadeIn(nest[0]), lag_ratio=0.6), run_time=self.span(cue, 0.12, 0.5))
        self.bring_to_front(nest[1], nest[2])
        self.play(FadeIn(panels[4][2]), run_time=self.span(cue, 0.5, 0.6))
        say(r"the division chain on $A$, then the wide chain on $S$", cue, 0.6, 0.9)
        self.hold(cue)
        self.clear()

    # -- the pieces of the last merge of each chain (Fig. 37) ------------------------------------
    def last_pieces(self):
        cue = "c14.pieces"
        self.at(cue)
        head1 = tex(r"\mbox{\textbf{Division chain, last merge}: exact parts of the leaves, separated by the exact peels}", 26).move_to([0, 2.9, 0])
        r1 = VGroup()
        for i in range(5):
            r1.add(box(1.1, 0.7, label=rf"Z_{i + 1}^\circ"))
            if i < 4:
                r1.add(box(0.42, 0.7, PEEL, 0.5))
        r1.arrange(RIGHT, buff=0.1).move_to([-1.3, 2.1, 0])
        to_a = tex(r"$\longrightarrow$ prices on $A$", 30).next_to(r1, RIGHT, buff=0.3)
        head2 = tex(r"\mbox{\textbf{Wide chain, last merge}: wide cores at both ends, the remainder in the middle}", 26).move_to([0, 0.95, 0])
        r2 = VGroup(
            box(1.2, 0.7, label=r"K_1^\circ"), box(0.5, 0.7, PEEL, 0.5), box(1.2, 0.7, label=r"K_3^\circ"), box(0.5, 0.7, PEEL, 0.5),
            box(2.6, 0.7, CORE_FILL, 0.35, label="A"), box(0.5, 0.7, PEEL, 0.5), box(1.2, 0.7, label=r"K_2^\circ"),
        ).arrange(RIGHT, buff=0.1).move_to([-1.3, 0.15, 0])
        to_s = tex(r"$\longrightarrow$ prices on $S$", 30).next_to(r2, RIGHT, buff=0.3)
        order = Arrow([r2.get_left()[0], -0.6, 0], [r2.get_right()[0], -0.6, 0], buff=0, color=DIM, stroke_width=3, max_tip_length_to_length_ratio=0.03)
        o_lab = tex("order: out-cores as created, the remainder, in-cores in reverse", 26, DIM).next_to(order, DOWN, buff=0.15)
        peels = VGroup(*[r1[i][0] for i in (1, 3, 5, 7)], *[r2[i][0] for i in (1, 3, 5)])
        note = tex("the earlier merges of each chain supply the prices of the peels", 30, PEEL).move_to([0, -2.6, 0])
        self.play(FadeIn(head1), LaggedStart(*[FadeIn(b, shift=0.1 * RIGHT) for b in r1], lag_ratio=0.08), run_time=self.span(cue, 0, 0.2))
        self.play(FadeIn(to_a), run_time=self.span(cue, 0.2, 0.27))
        self.play(FadeIn(head2), LaggedStart(*[FadeIn(b, shift=0.1 * RIGHT) for b in r2], lag_ratio=0.08), run_time=self.span(cue, 0.27, 0.47))
        self.play(FadeIn(to_s), GrowArrow(order), FadeIn(o_lab), run_time=self.span(cue, 0.47, 0.6))
        self.beat(cue, 0.62)
        self.play(FadeIn(note, shift=0.2 * UP), LaggedStart(*[Indicate(p, color=HI, scale_factor=1.15) for p in peels], lag_ratio=0.08), run_time=self.span(cue, 0.62, 1.0))
        self.hold(cue)
        self.clear()

    # -- small calls, the grid length, and on to the example ------------------------------------
    def small_calls(self):
        cue = "c14.small"
        self.at(cue)
        title = tex("Small calls", 46).to_edge(UP, buff=0.35)
        cond = math(r"\text{mass } M < 2^{2\tau}", 46, MASS)
        v256 = math(r"= 256", 46, MASS)
        VGroup(cond, v256).arrange(RIGHT, buff=0.2).move_to([0, 2.0, 0])
        real = tex("for every realistic input", 26, DIM).next_to(VGroup(cond, v256), DOWN, buff=0.15)
        there = cond.get_center()
        cond.move_to([0, 2.0, 0])
        self.play(Write(title), run_time=self.span(cue, 0, 0.45))
        self.play(FadeIn(cond, shift=0.2 * DOWN), run_time=self.span(cue, 0.45, 0.9))

        cue = "c14.small2"
        self.at(cue)
        self.play(cond.animate.move_to(there), FadeIn(v256, shift=0.3 * LEFT), FadeIn(real), run_time=self.span(cue, 0.05, 0.25))
        # three columns: depth-one division, compact leaves kept, no wide cuts
        y = -0.4
        root = box(3.0, 0.55, CORE_FILL, 0.6, label="S", size=28).move_to([-4.3, y + 0.85, 0])
        leaves = VGroup(box(0.5, 0.5), box(0.5, 0.5), box(1.0, 0.5, LEAF, 0.5), box(0.5, 0.5)).arrange(RIGHT, buff=0.12).move_to([-4.3, y - 0.45, 0])
        edges = VGroup(*[Line(root.get_bottom(), lf.get_top(), color=DIM, stroke_width=2) for lf in leaves])
        c1 = tex("a division of depth one", 28).move_to([-4.3, y - 1.45, 0])
        keep = VGroup(
            Ellipse(width=1.8, height=0.9, fill_color=LEAF, fill_opacity=0.5, stroke_color=LEAF, stroke_width=3),
            tex("compact", 26),
        ).move_to([0, y + 0.1, 0])
        keep[1].move_to(keep[0])
        ck = VMobject(color=LEAF, stroke_width=8).set_points_as_corners([LEFT * 0.3 + UP * 0.02, LEFT * 0.08 + DOWN * 0.24, RIGHT * 0.36 + UP * 0.34]).next_to(keep, RIGHT, buff=0.2)
        c2 = tex("keeps its compact leaves", 28).move_to([0, y - 1.45, 0])
        wide = VGroup(
            Ellipse(width=2.0, height=1.36, fill_color=PEEL, fill_opacity=0.3, stroke_width=0),
            Ellipse(width=1.55, height=1.0, fill_color=PEEL, fill_opacity=0.9, stroke_width=0),
            Ellipse(width=0.9, height=0.45, fill_color=LEAF_FILL, fill_opacity=1, stroke_color=INK, stroke_width=2),
            Ellipse(width=1.3, height=0.8, stroke_color=INK, stroke_width=4),
        ).move_to([4.3, y + 0.1, 0])
        no = Cross(wide, stroke_color=NEG, stroke_width=6, scale_factor=0.9)
        c3 = tex("makes no wide cuts", 28).move_to([4.3, y - 1.45, 0])
        self.beat(cue, 0.36)
        self.play(FadeIn(root), LaggedStart(*[Create(e) for e in edges], lag_ratio=0.1), LaggedStart(*[FadeIn(lf) for lf in leaves], lag_ratio=0.1), FadeIn(c1), run_time=self.span(cue, 0.36, 0.6))
        self.play(FadeIn(keep), Create(ck), FadeIn(c2), run_time=self.span(cue, 0.6, 0.78))
        self.play(FadeIn(wide), FadeIn(c3), run_time=self.span(cue, 0.8, 0.9))
        self.play(Create(no), run_time=self.span(cue, 0.9, 1.0))
        self.hold(cue)
        cols = VGroup(root, leaves, edges, c1, keep, ck, c2, wide, no, c3)

        cue = "c14.small3"
        self.at(cue)
        lab_big = tex("a large region", 28).move_to([-4.6, 0.3, 0], aligned_edge=LEFT)
        lab_small = tex("a small region", 28).move_to([-4.6, -0.8, 0], aligned_edge=LEFT)
        x0 = -1.6
        b_big = Rectangle(width=7.0, height=0.45, fill_color=MASS, fill_opacity=0.8, stroke_width=0).move_to([x0, 0.3, 0], aligned_edge=LEFT)
        b_small = Rectangle(width=0.7, height=0.45, fill_color=MASS, fill_opacity=0.8, stroke_width=0).move_to([x0, -0.8, 0], aligned_edge=LEFT)
        head = tex("credit left to spend", 30, MASS).move_to([x0 + 3.5, 1.0, 0])
        moral = tex("small calls cost little in total", 34, COST).move_to([0, -2.2, 0])
        self.play(FadeOut(cols), run_time=self.span(cue, 0, 0.1))
        self.play(FadeIn(head), FadeIn(lab_big), GrowFromEdge(b_big, LEFT), run_time=self.span(cue, 0.1, 0.4))
        self.play(FadeIn(lab_small), GrowFromEdge(b_small, LEFT), run_time=self.span(cue, 0.4, 0.62))
        self.play(Write(moral), run_time=self.span(cue, 0.62, 0.95))
        self.hold(cue)
        self.clear()

        cue = "c14.grid-length"
        self.at(cue)
        title = tex("The grids of a call", 46).to_edge(UP, buff=0.35)
        dd = math(r"D = \left\lfloor \frac{\Delta}{32} \right\rfloor", 52, PRICE).move_to([-1.6, 1.7, 0])
        x0, x1, yr = -3.5, 3.5, 0.0
        axis = Line([x0, yr, 0], [x1, yr, 0], color=INK, stroke_width=3)
        sh = VGroup(*[Line([x0 + (x1 - x0) * i / 16, yr - 0.1, 0], [x0 + (x1 - x0) * i / 16, yr + 0.1, 0], color=DIM, stroke_width=2) for i in range(17)])
        brace = BraceBetweenPoints([x0, yr - 0.15, 0], [x1, yr - 0.15, 0], DOWN, color=PRICE)
        b_lab = tex("every grid has the length $D$", 30, PRICE).next_to(brace, DOWN, buff=0.12)
        fixed = tex(r"peel widths and block counts: fixed once, from the size of the graph", 30, DIM).move_to([0, -2.5, 0])
        self.play(Write(title), run_time=self.span(cue, 0, 0.12))
        dname = tex(r"$\Delta$: the diameter parameter", 28, DIM).next_to(dd, RIGHT, buff=0.6)
        self.play(Write(dd), FadeIn(dname), run_time=self.span(cue, 0.12, 0.35))
        self.play(Create(axis), FadeIn(sh), GrowFromCenter(brace), FadeIn(b_lab), run_time=self.span(cue, 0.35, 0.55))
        self.beat(cue, 0.58)
        self.play(FadeIn(fixed, shift=0.2 * UP), run_time=self.span(cue, 0.58, 0.8))
        self.hold(cue)
        self.clear()

        cue = "c14.next"
        self.at(cue)
        names = ["Divide", "Decide", "Carve", "Solve", "Merge"]
        row = VGroup(*[VGroup(RoundedRectangle(width=2.1, height=0.9, corner_radius=0.12, color=DIM, stroke_width=3), tex(n, 30)) for n in names]).arrange(RIGHT, buff=0.3).move_to([0, 1.3, 0])
        for r in row:
            r[1].move_to(r[0])
        whole = tex("that is the whole algorithm", 34).next_to(row, UP, buff=0.5)
        m = mikan(0.55).move_to([-2.6, -1.4, 0])
        nxt = tex("next: one correction, by hand", 36, HI).next_to(m, RIGHT, buff=0.5)
        self.play(FadeIn(whole), LaggedStart(*[FadeIn(r, shift=0.15 * UP) for r in row], lag_ratio=0.12), run_time=self.span(cue, 0, 0.35))
        self.beat(cue, 0.42)
        self.play(FadeIn(m, shift=0.3 * UP), Write(nxt), run_time=self.span(cue, 0.42, 0.8))
        self.hold(cue)
