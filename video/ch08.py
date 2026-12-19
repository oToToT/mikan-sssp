"""Chapter 8: what a search does and costs, and the local split (Figs. 24, 25)."""

from common import *  # noqa: F403


# ---- helpers of this chapter -------------------------------------------------
def jitter_grid(cols: int, rows: int, dx: float, dy: float, center, amp: float = 0.06, seed: int = 8) -> list:
    """Points on a slightly shaken grid, column by column (index = col * rows + row)."""
    rng = np.random.default_rng(seed)
    cx, cy = center
    pts = []
    for c in range(cols):
        for r in range(rows):
            pts.append(np.array([cx + (c - (cols - 1) / 2) * dx + rng.uniform(-amp, amp), cy + ((rows - 1) / 2 - r) * dy + rng.uniform(-amp, amp), 0.0]))
    return pts


def nearest(pts, p) -> int:
    p = np.array([*p, 0.0]) if len(p) == 2 else np.array(p)
    return int(np.argmin([np.linalg.norm(q - p) for q in pts]))


def dots_of(pts, radius: float = 0.055, color=INK) -> VGroup:
    return VGroup(*[Dot(p, radius=radius, color=color) for p in pts])


def lit(dots: VGroup, center, r0: float, r1: float, color=PRICE, skip=()) -> Animation:
    """Color the dots at distance (r0, r1] from center as a ball grows from r0 to r1."""
    center = np.array(center)
    tg = [(d, np.linalg.norm(d.get_center() - center)) for d in dots if all(d is not s for s in skip)]
    tg = [(d, s) for d, s in tg if r0 < s <= r1]

    def upd(_, a):
        r = r0 + a * (r1 - r0)
        for d, s in tg:
            if s <= r:
                d.set_color(color)

    return UpdateFromAlphaFunc(dots, upd)


def cut_ball(center, rc: float, w_in: float = 0.34, w_out: float = 0.26, skin: float = 0.12) -> VGroup:
    """A cut around a center: gray core, dashed pale skin just outside, orange peel straddling the cut."""
    peel = Annulus(inner_radius=rc - w_in, outer_radius=rc + w_out, fill_color=PEEL, fill_opacity=0.45, stroke_width=0).move_to(center)
    core = Circle(radius=rc, stroke_color=CORE, stroke_width=2.5, fill_color=CORE_FILL, fill_opacity=0.9).move_to(center)
    ring = Annulus(inner_radius=rc - w_in, outer_radius=rc, fill_color=PEEL, fill_opacity=0.3, stroke_width=0).move_to(center)
    sk = DashedVMobject(Circle(radius=rc + skin).move_to(center), num_dashes=34).set_stroke(SKIN, 2.5)
    return VGroup(peel, core, ring, sk)


def rays(c, r0: float, r1: float, inward: bool = False, n: int = 6, color=PRICE) -> VGroup:
    out = VGroup()
    for k in range(n):
        d = np.array([np.cos(TAU * k / n + 0.25), np.sin(TAU * k / n + 0.25), 0])
        a, b = c + r0 * d, c + r1 * d
        out.add(Arrow(b if inward else a, a if inward else b, buff=0, stroke_width=3, color=color, max_tip_length_to_length_ratio=0.35, tip_length=0.14))
    return out


def vol(s: str) -> str:
    return rf"{s}\operatorname{{vol}}(T)"


def box(w: float, h: float, label: str, fill=CORE_FILL, stroke=CORE, size: float = 26, color=INK) -> VGroup:
    r = RoundedRectangle(width=w, height=h, corner_radius=0.1, stroke_color=stroke, stroke_width=2.5, fill_color=fill, fill_opacity=0.9)
    t = tex(label, size, color).move_to(r)
    return VGroup(r, t)


class Ch08(NarratedScene):
    chapter = "08"

    def construct(self):
        self.search()
        self.layers()
        self.cost()
        self.local_split()
        self.heavy()
        self.order()
        self.finish()

    # -- a search: domain, center or seeds, both directions, a common budget -------
    def search(self):
        self.at("c08.search")
        head = tex("A search", 46).to_edge(UP, buff=0.4)
        reg = RoundedRectangle(width=9.6, height=5.2, corner_radius=0.35, color=DIM, stroke_width=2.5).move_to([0, -0.5, 0])
        dom = tex("domain", 28, DIM).move_to(reg.get_corner(UL) + np.array([0.75, -0.35, 0]))
        pts = jitter_grid(12, 6, 0.74, 0.74, (0, -0.6), seed=3)
        dots = dots_of(pts)
        x = nearest(pts, (-2.2, -0.6))
        span = self.left("c08.search")
        self.play(Write(head), Create(reg), FadeIn(dots, lag_ratio=0.02), run_time=min(1.4, span * 0.25))
        self.play(dots[x].animate.set_color(HI).scale(1.7), run_time=0.4)
        ball = Circle(radius=1.7, stroke_color=PRICE, stroke_width=3, fill_color=PRICE, fill_opacity=0.1).move_to(pts[x])
        self.play(GrowFromCenter(ball), lit(dots, pts[x], 0, 1.7, skip=[dots[x]]), run_time=max(self.left("c08.search") - 0.2, 0.8))

        self.at("c08.searchdef")
        span = self.left("c08.searchdef")
        lab_c = tex("a center", 28, HI).move_to([pts[x][0], 2.42, 0])
        self.play(Indicate(dom, color=HI), Circumscribe(reg, color=HI, stroke_width=3), run_time=span * 0.22)
        self.play(FadeIn(lab_c, shift=0.1 * DOWN), run_time=span * 0.1)
        seeds = [nearest(pts, p) for p in [(1.5, 0.3), (2.6, -0.9), (1.3, -1.6)]]
        self.play(*[dots[i].animate.set_color(HI).scale(1.7) for i in seeds], run_time=span * 0.1)
        lab_s = tex("or a set of seeds", 28, HI).move_to([1.9, 2.42, 0])
        balls = VGroup(*[Circle(radius=0.95, stroke_color=PRICE, stroke_width=3, fill_color=PRICE, fill_opacity=0.08).move_to(pts[i]) for i in seeds])
        self.play(FadeIn(lab_s, shift=0.1 * DOWN), *[GrowFromCenter(b) for b in balls], *[lit(dots, pts[i], 0, 0.95, skip=[dots[j] for j in seeds]) for i in seeds], run_time=span * 0.22)
        dij = tex(r"by Dijkstra on the positive parts $c^+=\max(0,c)$", 32).to_edge(DOWN, buff=0.32)
        self.play(Write(dij), run_time=min(1.6, self.left("c08.searchdef") * 0.8))
        self.hold("c08.searchdef")

        # both directions: the region splits into two panels
        self.at("c08.both")
        span = self.left("c08.both")
        hot = seeds + [x]
        self.play(FadeOut(VGroup(ball, balls, lab_c, lab_s, dij, head, dom)), *[d.animate.set_color(INK) for i, d in enumerate(dots) if i not in hot],
                  *[dots[i].animate.set_color(INK).scale(1 / 1.7) for i in hot], run_time=min(0.5, span * 0.15))
        left = VGroup(reg, dots)
        right = left.copy()
        self.play(left.animate.scale(0.6).move_to([-3.3, 0.75, 0]), right.animate.scale(0.6).move_to([3.3, 0.75, 0]), run_time=span * 0.25)
        dl, dr = left[1], right[1]
        xl = nearest([d.get_center() for d in dl], (-3.3, 0.7))
        xr = nearest([d.get_center() for d in dr], (3.3, 0.7))
        cl, cr = dl[xl].get_center(), dr[xr].get_center()
        t_out = tex("out of the center", 30).move_to([-3.3, 2.75, 0])
        t_in = tex("into the center", 30).move_to([3.3, 2.75, 0])
        r_out, r_in = rays(cl, 0.2, 1.0), rays(cr, 0.2, 1.0, inward=True)
        self.play(dl[xl].animate.set_color(HI).scale(1.7), dr[xr].animate.set_color(HI).scale(1.7), FadeIn(t_out), FadeIn(t_in), run_time=span * 0.15)
        self.play(GrowFromCenter(r_out), FadeIn(r_in, scale=1.3), run_time=max(self.left("c08.both") - 0.1, 0.3))

        # one common budget that doubles
        self.at("c08.budget")
        span = self.left("c08.budget")
        q = tex("how far?", 30, DIM).move_to([0, 2.75, 0])
        self.play(FadeOut(r_out), FadeOut(r_in), FadeIn(q), run_time=span * 0.1)
        radii = [0.33, 0.47, 0.66, 0.93]
        bl = Circle(radius=radii[0], stroke_color=PRICE, stroke_width=3, fill_color=PRICE, fill_opacity=0.1).move_to(cl)
        br = DashedVMobject(Circle(radius=radii[0]).move_to(cr), num_dashes=24).set_stroke(PRICE, 3)
        self.play(GrowFromCenter(bl), GrowFromCenter(br), lit(dl, cl, 0, radii[0], skip=[dl[xl]]), lit(dr, cr, 0, radii[0], skip=[dr[xr]]), run_time=span * 0.2)
        blab = tex("common budget", 30, MASS).move_to([-6.6, -2.15, 0], aligned_edge=LEFT)
        x0, unit = -3.4, 0.5
        bar = Rectangle(width=unit, height=0.34, stroke_width=0, fill_color=MASS, fill_opacity=0.8).move_to([x0 + unit / 2, -2.15, 0])
        val = math(r"\operatorname{vol}(T)", 32, MASS).next_to(bar, RIGHT, buff=0.2)
        seedsay = tex("= the mass of the seeds", 28, DIM).next_to(val, RIGHT, buff=0.2)
        self.play(FadeIn(blab), GrowFromEdge(bar, LEFT), FadeIn(val), run_time=span * 0.25)
        self.play(FadeIn(seedsay), run_time=span * 0.12)
        self.hold("c08.budget")

        self.at("c08.double")
        span = self.left("c08.double")
        self.play(FadeOut(seedsay), FadeOut(q), run_time=0.3)
        step = (span - 0.3) * 0.62 / 3
        for k in range(1, 4):
            nb = Rectangle(width=unit * 2**k, height=0.34, stroke_width=0, fill_color=MASS, fill_opacity=0.8).move_to([x0 + unit * 2**k / 2, -2.15, 0])
            nv = math(vol(str(2**k)), 32, MASS).next_to(nb, RIGHT, buff=0.2)
            nbr = DashedVMobject(Circle(radius=radii[k]).move_to(cr), num_dashes=24 + 8 * k).set_stroke(PRICE, 3)
            self.play(Transform(bar, nb), Transform(val, nv), bl.animate.scale(radii[k] / radii[k - 1]), Transform(br, nbr),
                      lit(dl, cl, radii[k - 1], radii[k]), lit(dr, cr, radii[k - 1], radii[k]), run_time=step)
        cut = cut_ball(cl, 0.72, w_in=0.26, w_out=0.2, skin=0.1)
        self.bring_to_back(cut)
        ok = tex("accepts a block", 30, LEAF).move_to([-3.3, -1.2, 0])
        und = tex("undecided", 30, DIM).move_to([3.3, -1.2, 0])
        self.play(FadeIn(cut), FadeOut(bl), *[d.animate.set_color(INK) for i, d in enumerate(dl) if i != xl], FadeIn(ok), FadeIn(und), run_time=(span - 0.3) * 0.2)
        alt = tex("(or stop when both sides are heavy)", 28, DIM).to_edge(DOWN, buff=0.35)
        self.play(FadeIn(alt), run_time=max(self.left("c08.double") * 0.6, 0.3))
        self.hold("c08.double")
        self.clear()

    # -- an interrupted run trusts only completed layers ----------------------------
    def layers(self):
        self.at("c08.layers")
        span = self.left("c08.layers")
        top = tex("the budget can run out in the middle of a layer", 32, DIM).to_edge(UP, buff=0.5)
        xs = [-4.5 + 1.35 * i for i in range(7)]
        counts = [1, 3, 2, 4, 3, 3, 2]
        axis = Line([-5.2, -1.9, 0], [4.6, -1.9, 0], color=DIM, stroke_width=2.5)
        ticks = VGroup(*[VGroup(Line([x, -1.82, 0], [x, -1.98, 0], color=DIM), math(str(i), 28, DIM).move_to([x, -2.3, 0])) for i, x in enumerate(xs)])
        alab = tex("label", 28, DIM).move_to([5.3, -1.9, 0])
        cols = []
        for x, k in zip(xs, counts):
            cols.append([Dot([x, -1.45 + 0.42 * j, 0], radius=0.11, color=DIM) for j in range(k)])
        allv = VGroup(*[d for c in cols for d in c])
        self.play(FadeIn(top), Create(axis), FadeIn(ticks), FadeIn(alab), FadeIn(allv), run_time=span * 0.15)
        order = [d for c in cols for d in c][:12]
        self.play(LaggedStart(*[d.animate.set_color(LEAF) for d in order], lag_ratio=0.5), run_time=span * 0.3)
        done = SurroundingRectangle(VGroup(*[d for c in cols[:4] for d in c]), color=LEAF, buff=0.18, corner_radius=0.1)
        bad = DashedVMobject(SurroundingRectangle(VGroup(*cols[4]), color=HI, buff=0.18), num_dashes=30).set_stroke(HI, 3)
        t_done = tex("completed layers: trusted", 30, LEAF).next_to(done, UP, buff=0.2)
        t_bad = tex("incomplete", 30, HI).next_to(bad, UP, buff=0.2)
        self.play(Indicate(VGroup(*cols[4]), color=MASS), run_time=span * 0.08)
        self.play(Create(done), FadeIn(t_done), Create(bad), FadeIn(t_bad), run_time=span * 0.15)
        agree = tex("every block test agrees with the test on the full ball", 32, HI).to_edge(DOWN, buff=0.4)
        self.play(Write(agree), run_time=max(min(1.6, self.left("c08.layers") - 0.2), 0.3))
        self.hold("c08.layers")
        self.clear()

    # -- what a search costs (Fig. 24) ----------------------------------------------
    def cost(self):
        self.at("c08.cost")
        head = tex("What a search costs", 44).to_edge(UP, buff=0.35)
        self.play(Write(head), run_time=min(1.0, self.left("c08.cost")))
        self.at("c08.cost2")
        span = self.left("c08.cost2")
        u, x0 = 0.62, -5.6
        bars = VGroup()
        for k, (w, y) in enumerate([(1, 2.6), (2, 2.1), (4, 1.6)]):
            b = Rectangle(width=w * u, height=0.32, stroke_color=DIM, stroke_width=2, fill_color=SKIN, fill_opacity=0.2).move_to([x0 + w * u / 2, y, 0])
            t = tex(r"budget $" + vol(["", "2", "4"][k]) + r"$: undecided", 26, DIM).next_to(b, RIGHT, buff=0.15)
            bars.add(VGroup(b, t))
        fin = Rectangle(width=8 * u, height=0.36, stroke_color=LEAF, stroke_width=2, fill_color=LEAF, fill_opacity=0.35).move_to([x0 + 4 * u, 0.75, 0])
        ft = tex(r"first budget $\ge z$: the block is certified", 26).next_to(fin, RIGHT, buff=0.15)
        xz, xy = x0 + 5.2 * u, x0 + 2.9 * u
        zl = Line([xz, 0.5, 0], [xz, 1.0, 0], color=NEG, stroke_width=5)
        zt = math("z", 30, NEG).next_to(zl, UP, buff=0.06)
        yl = Line([xy, 0.5, 0], [xy, 1.0, 0], color=INK, stroke_width=3)
        yt = math(r"y^\circ", 30).next_to(yl, UP, buff=0.06)
        axis = Arrow([x0, 0.3, 0], [x0 + 9.4, 0.3, 0], buff=0, color=DIM, stroke_width=2.5, max_tip_length_to_length_ratio=0.03)
        at = tex("mass settled", 24, DIM).next_to(axis, RIGHT, buff=0.12)
        self.play(FadeIn(axis), FadeIn(at), run_time=span * 0.08)
        for b in bars:
            self.play(GrowFromEdge(b[0], LEFT), FadeIn(b[1]), run_time=span * 0.09)
        self.play(GrowFromEdge(fin, LEFT), FadeIn(ft), run_time=span * 0.12)
        self.play(Create(zl), FadeIn(zt), run_time=span * 0.08)
        s1 = math(r"\text{all budgets together} < 4z", 36, COST).move_to([x0, -1.15, 0], aligned_edge=LEFT)
        s1b = tex(r"($z$: mass at the end of the accepted block)", 26, DIM).next_to(s1, RIGHT, buff=0.3)
        self.play(Write(s1), FadeIn(s1b), run_time=max(min(1.4, self.left("c08.cost2") - 0.1), 0.3))
        self.hold("c08.cost2")

        self.at("c08.core")
        span = self.left("c08.core")
        br1 = BraceBetweenPoints([x0, 0.15, 0], [xy, 0.15, 0], DOWN, color=CORE)
        bt1 = tex(r"core $y^\circ$", 26, CORE).next_to(br1, DOWN, buff=0.08)
        self.play(Create(yl), FadeIn(yt), FadeIn(br1), FadeIn(bt1), run_time=span * 0.25)
        s2 = tex(r"cores of one split are disjoint: $\sum y^\circ \le \mu$, the mass of the set", 30, CORE).move_to([x0, -1.9, 0], aligned_edge=LEFT)
        self.play(Write(s2), run_time=min(2.0, span * 0.45))
        self.hold("c08.core")

        self.at("c08.excess")
        span = self.left("c08.excess")
        br2 = BraceBetweenPoints([xy, 0.15, 0], [xz, 0.15, 0], DOWN, color=HI)
        bt2 = tex(r"excess $z-y^\circ$", 26, HI).next_to(br2, DOWN, buff=0.08)
        self.play(FadeIn(br2), FadeIn(bt2), run_time=span * 0.2)
        s3 = MathTex(r"z-y^\circ", r"\;\le\;", r"\frac{\gamma}{6L}", r"\;y\lg\frac{\mu}{y}", font_size=40, color=INK, tex_template=TEX).move_to([x0, -2.95, 0], aligned_edge=LEFT)
        s3[0].set_color(HI)
        s3[3].set_color(MASS)
        cred = tex("the credit of the pad that is cut off", 28, MASS).next_to(s3, RIGHT, buff=0.4)
        self.play(Write(s3), run_time=span * 0.35)
        self.play(FadeIn(cred, shift=0.2 * LEFT), run_time=max(min(0.8, self.left("c08.excess") - 0.1), 0.3))
        self.hold("c08.excess")

        self.at("c08.excess2")
        span = self.left("c08.excess2")
        bits = tex(r"the pad has lost many bits of mass;\\the block test keeps the extra small", 28, INK).next_to(s3, RIGHT, buff=0.4)
        self.play(FadeOut(cred), Indicate(s3[3], color=MASS), run_time=span * 0.25)
        self.play(FadeIn(bits), Indicate(s3[2], color=HI), run_time=span * 0.3)
        self.hold("c08.excess2")
        self.clear()

    # -- the local split: centers in order, light steps, a quarter removed ---------
    def local_split(self):
        self.at("c08.split")
        span = self.left("c08.split")
        title = tex("The local split", 44).to_corner(UL, buff=0.4)
        after = tex("after Duong", 28, DIM).next_to(title, RIGHT, buff=0.35).align_to(title, DOWN)
        cy = -0.4
        reg = RoundedRectangle(width=9.6, height=3.8, corner_radius=0.3, color=DIM, stroke_width=2.5).move_to([-1.0, cy, 0])
        qlab = math("Q", 34, DIM).move_to(reg.get_corner(UL) + np.array([-0.3, 0.05, 0]))
        rows = 5
        pts = jitter_grid(13, rows, 0.7, 0.72, (-1.0, cy), amp=0.06, seed=5)
        dots = dots_of(pts)
        self.play(Write(title), FadeIn(after), run_time=span * 0.25)
        self.play(Create(reg), FadeIn(qlab), FadeIn(dots, lag_ratio=0.01), run_time=span * 0.3)

        # four light cuts: out, in, out, in
        centers = [1 * rows + 1, 11 * rows + 2, 5 * rows + 1, 8 * rows + 3]
        dirs = ["out", "in", "out", "in"]
        rc = 0.82
        alive = set(range(len(pts)))
        cores = []
        for c in centers:
            core = [i for i in alive if np.linalg.norm(pts[i] - pts[c]) <= rc]
            core.sort(key=lambda i: (i != c, np.linalg.norm(pts[i] - pts[c])))
            cores.append(core)
            alive -= set(core)
        rest = sorted(set(range(len(pts))) - {c for core in cores for c in core})
        rng = np.random.default_rng(11)
        rng.shuffle(rest)
        order = [centers[0], cores[0][1], cores[0][2], centers[1], cores[1][1], cores[0][3], centers[2], cores[2][1], centers[3]]
        order += [i for i in range(len(pts)) if i not in order and i not in rest] + list(rest)
        pos_of = {v: k for k, v in enumerate(order)}

        self.at("c08.centers")
        span = self.left("c08.centers")
        n = len(order)
        sx0, sw = -5.55, 9.1 / n
        squares = VGroup(*[Square(sw * 0.78, stroke_width=0, fill_color=DIM, fill_opacity=1).move_to([sx0 + sw * (k + 0.5), -2.95, 0]) for k in range(n)])
        olab = tex("order", 26, DIM).next_to(squares, LEFT, buff=0.2)
        ptr = Triangle(color=HI, fill_color=HI, fill_opacity=1, stroke_width=0).scale(0.09).move_to(squares[0].get_center() + 0.22 * DOWN)
        self.play(LaggedStart(*[FadeIn(s) for s in squares], lag_ratio=0.02), FadeIn(olab), run_time=span * 0.35)
        self.play(FadeIn(ptr, shift=0.1 * UP), squares[0].animate.set_fill(HI), dots[centers[0]].animate.set_color(HI).scale(1.8), run_time=span * 0.25)

        # meter of removed mass
        mx, mb, mh = 5.3, -2.3, 3.8
        meter = Rectangle(width=0.4, height=mh, stroke_color=DIM, stroke_width=2).move_to([mx, mb + mh / 2, 0])
        mlab = tex("removed", 26, DIM).next_to(meter, UP, buff=0.15)
        qt = Line([mx - 0.3, mb + mh / 4, 0], [mx + 0.3, mb + mh / 4, 0], color=HI, stroke_width=3)
        qtl = math(r"\tfrac14\mu", 30, HI).next_to(qt, RIGHT, buff=0.1)
        fill = Rectangle(width=0.4, height=0.001, stroke_width=0, fill_color=CORE, fill_opacity=1).move_to([mx, mb, 0], aligned_edge=DOWN)
        self.play(FadeIn(meter), FadeIn(mlab), FadeIn(qt), FadeIn(qtl), run_time=max(self.left("c08.centers") * 0.5, 0.3))
        self.add(fill)

        legend = VGroup(
            VGroup(Square(0.26, stroke_width=0, fill_color=CORE_FILL, fill_opacity=1), tex("core", 26)).arrange(RIGHT, buff=0.12),
            VGroup(DashedLine(LEFT * 0.2, RIGHT * 0.2, color=SKIN, stroke_width=3), tex("skin", 26, SKIN)).arrange(RIGHT, buff=0.12),
            VGroup(Square(0.26, stroke_width=0, fill_color=PEEL, fill_opacity=0.6), tex("peel", 26, PEEL)).arrange(RIGHT, buff=0.12),
        ).arrange(RIGHT, buff=0.4).to_corner(UR, buff=0.45)

        removed = [0]
        tags = VGroup()

        def carve(k: int, span: float, search_frac: float = 0.4) -> None:
            c = centers[k]
            cc = pts[c]
            out_c = Circle(radius=0.98, stroke_color=PRICE, stroke_width=3).move_to(cc)
            in_c = DashedVMobject(Circle(radius=0.9).move_to(cc), num_dashes=30).set_stroke(PRICE, 3)
            self.play(GrowFromCenter(out_c), GrowFromCenter(in_c), run_time=span * search_frac)
            rings = cut_ball(cc, rc + 0.04, w_in=0.34, w_out=0.24, skin=0.12)
            self.bring_to_back(rings)
            removed[0] += len(cores[k])
            nf = Rectangle(width=0.4, height=mh * removed[0] / len(pts), stroke_width=0, fill_color=CORE, fill_opacity=1).move_to([mx, mb, 0], aligned_edge=DOWN)
            y = reg.get_top()[1] + 0.3 if cc[1] > cy else reg.get_bottom()[1] - 0.3
            tg = tex(f"{dirs[k]}-pad {k + 1}", 26, PRICE).move_to([cc[0], y, 0])
            tags.add(tg)
            keep = out_c if dirs[k] == "out" else in_c
            drop = in_c if dirs[k] == "out" else out_c
            self.play(FadeIn(rings), FadeOut(drop), keep.animate.set_stroke(opacity=0), FadeIn(tg),
                      *[dots[i].animate.set_color(CORE).scale(1 / 1.8 if i == c else 1) for i in cores[k]],
                      *[squares[pos_of[i]].animate.set_fill(FAINT) for i in cores[k]],
                      Transform(fill, nf), run_time=span * (1 - search_frac) * 0.8)
            self.remove(keep)

        self.at("c08.light")
        span = self.left("c08.light")
        both = tex("search both ways in what remains", 28, PRICE).next_to(title, DOWN, buff=0.2, aligned_edge=LEFT)
        c = pts[centers[0]]
        out_c = Circle(radius=0.98, stroke_color=PRICE, stroke_width=3).move_to(c)
        in_c = DashedVMobject(Circle(radius=0.9).move_to(c), num_dashes=30).set_stroke(PRICE, 3)
        self.play(FadeIn(both), GrowFromCenter(out_c), GrowFromCenter(in_c), run_time=max(span * 0.8, 0.3))

        self.at("c08.lightstep")
        span = self.left("c08.lightstep")
        rings = cut_ball(c, rc + 0.04, w_in=0.34, w_out=0.24, skin=0.12)
        self.bring_to_back(rings)
        self.play(FadeIn(rings), FadeOut(in_c), out_c.animate.set_stroke(opacity=0), FadeIn(legend), run_time=span * 0.25)
        self.remove(out_c)
        rec = tex("record pad, core and peel; remove the core", 28, INK).next_to(title, DOWN, buff=0.2, aligned_edge=LEFT)
        removed[0] = len(cores[0])
        nf = Rectangle(width=0.4, height=mh * removed[0] / len(pts), stroke_width=0, fill_color=CORE, fill_opacity=1).move_to([mx, mb, 0], aligned_edge=DOWN)
        tg = tex("out-pad 1", 26, PRICE).move_to([c[0], reg.get_top()[1] + 0.3, 0])
        tags.add(tg)
        self.play(ReplacementTransform(both, rec), FadeIn(tg), run_time=span * 0.2)
        self.play(*[dots[i].animate.set_color(CORE).scale(1 / 1.8 if i == centers[0] else 1) for i in cores[0]],
                  *[squares[pos_of[i]].animate.set_fill(FAINT) for i in cores[0]], Transform(fill, nf), run_time=span * 0.3)
        self.hold("c08.lightstep")

        self.at("c08.quarter")
        span = self.left("c08.quarter")
        each = span * 0.72 / 3
        for k in (1, 2, 3):
            hop = 0.3 * each
            self.play(ptr.animate.move_to(squares[pos_of[centers[k]]].get_center() + 0.22 * DOWN), squares[pos_of[centers[k]]].animate.set_fill(HI),
                      dots[centers[k]].animate.set_color(HI).scale(1.8), run_time=hop)
            carve(k, each - hop, search_frac=0.35)
        stop = tex(r"a quarter is removed: stop, and keep the rest as one last piece", 28, HI).next_to(rec, DOWN, buff=0.15, aligned_edge=LEFT)
        last = [dots[i] for i in sorted(alive)]
        self.play(FadeIn(stop), Indicate(qt, scale_factor=1.3), run_time=span * 0.1)
        self.play(LaggedStart(*[d.animate.set_color(HI) for d in last], lag_ratio=0.01), run_time=max(self.left("c08.quarter") * 0.7, 0.3))
        self.hold("c08.quarter")
        self.clear()

    # -- the heavy outcome (Fig. 25b) -------------------------------------------------
    def heavy(self):
        x0 = np.array([-2.4, -0.1, 0])
        R = RoundedRectangle(width=7.4, height=4.7, corner_radius=0.35, color=DIM, stroke_width=2.5).move_to(x0)
        rlab = math("R", 32, DIM).move_to(x0 + np.array([3.3, 2.0, 0]))
        oc, ic = x0 + 0.75 * LEFT, x0 + 0.75 * RIGHT
        L_ = lambda s, p, size=28, col=INK: math(s, size, col).move_to(x0 + np.array([*p, 0]))
        lab = {
            "Out": L_(r"\mathrm{Out}", (-1.95, 1.72)), "Outc": L_(r"\mathrm{Out}^\circ", (-1.4, 0.62)),
            "In": L_(r"\mathrm{In}", (1.95, 1.72)), "Inc": L_(r"\mathrm{In}^\circ", (1.4, 0.62)),
        }
        first = tex("first", 28).move_to(x0 + np.array([-1.5, -0.4, 0]))
        middle = tex("middle", 28, LEAF).move_to(x0 + np.array([0, 2.03, 0]))
        mline = Line(x0 + np.array([0, 1.86, 0]), x0 + np.array([0, 1.3, 0]), color=LEAF, stroke_width=2)
        lastl = tex("last", 28).move_to(x0 + np.array([2.85, -1.75, 0]))
        xlab = math("x", 30, HI).move_to(x0 + np.array([0, -0.3, 0]))
        avoid = [*lab.values(), first, middle, mline, lastl, xlab, rlab]
        rng = np.random.default_rng(25)
        cand = [x0 + np.array([rng.uniform(-3.5, 3.5), rng.uniform(-2.0, 2.0), 0]) for _ in range(70)]
        cand += [x0 + np.array([*rng.normal(0, 0.75, 2), 0]) for _ in range(70)]
        pts = []
        for p in cand:
            if abs(p[0] - x0[0]) > 3.5 or abs(p[1] - x0[1]) > 2.0 or np.linalg.norm(p - x0) < 0.18:
                continue
            if any(m.get_left()[0] - 0.12 <= p[0] <= m.get_right()[0] + 0.12 and m.get_bottom()[1] - 0.12 <= p[1] <= m.get_top()[1] + 0.12 for m in avoid):
                continue
            if any(np.linalg.norm(p - q) < 0.17 for q in pts):
                continue
            pts.append(p)
        dots = dots_of(pts, 0.045)
        xd = Dot(x0, radius=0.09, color=HI)

        self.at("c08.heavy")
        span = self.left("c08.heavy")
        self.play(Create(R), FadeIn(rlab), FadeIn(dots), FadeIn(xd), FadeIn(xlab), run_time=span * 0.3)
        hb_o = Circle(radius=0.9, stroke_color=PRICE, stroke_width=3).move_to(x0 + 0.3 * LEFT)
        hb_i = DashedVMobject(Circle(radius=0.9).move_to(x0 + 0.3 * RIGHT), num_dashes=30).set_stroke(PRICE, 3)
        self.play(GrowFromCenter(hb_o), GrowFromCenter(hb_i), run_time=span * 0.3)
        h1 = tex("out-search: heavy", 30, NEG).move_to([4.35, 2.8, 0])
        h2 = tex("in-search: heavy", 30, NEG).move_to([4.35, 2.3, 0])
        self.play(hb_o.animate.set_stroke(NEG), hb_i.animate.set_stroke(NEG), FadeIn(h1), FadeIn(h2), run_time=max(self.left("c08.heavy") * 0.8, 0.3))

        self.at("c08.heavy2")
        span = self.left("c08.heavy2")
        near = [d for d in dots if np.linalg.norm(d.get_center() - x0) < 1.0]
        self.play(LaggedStart(*[Indicate(d, color=HI, scale_factor=2.0) for d in near], lag_ratio=0.03), run_time=span * 0.4)
        nolight = tex(r"no light cut\\need exist nearby", 28, DIM).move_to([4.35, 1.6, 0])
        self.play(FadeIn(nolight), run_time=span * 0.2)
        self.hold("c08.heavy2")

        self.at("c08.thin")
        span = self.left("c08.thin")
        rx0, rx1, ry = 2.4, 6.3, 0.35
        ruler = VGroup(Line([rx0, ry, 0], [rx1, ry, 0], color=DIM, stroke_width=3))
        tks = VGroup()
        for xx, s in [(rx0, "0"), ((rx0 + rx1) / 2, "D"), (rx1, "2D")]:
            tks.add(VGroup(Line([xx, ry - 0.1, 0], [xx, ry + 0.1, 0], color=INK, stroke_width=3), math(s, 30).move_to([xx, ry - 0.38, 0])))
        thinseg = Line([(rx0 + rx1) / 2, ry, 0], [rx1, ry, 0], color=PEEL, stroke_width=8)
        lg = tex("light grid", 26, DIM).move_to([(rx0 + (rx0 + rx1) / 2) / 2, ry + 0.38, 0])
        tg = tex("thin grid", 26, PEEL).move_to([((rx0 + rx1) / 2 + rx1) / 2, ry + 0.38, 0])
        rlab2 = tex("radius from $x$", 26, DIM).move_to([(rx0 + rx1) / 2, ry - 0.85, 0])
        self.play(FadeOut(nolight), Create(ruler), FadeIn(tks), FadeIn(lg), FadeIn(rlab2), run_time=span * 0.15)
        self.play(Create(thinseg), FadeIn(tg), run_time=span * 0.12)
        po = Circle(radius=1.75, stroke_color=INK, stroke_width=3).move_to(oc)
        pi = Circle(radius=1.75, stroke_color=INK, stroke_width=3).move_to(ic)
        self.play(ReplacementTransform(hb_o, po), ReplacementTransform(hb_i, pi), run_time=span * 0.2)
        thin = tex(r"thin compared with all of $R$,\\not with the ball", 28).move_to([4.35, -1.3, 0])
        self.play(FadeIn(thin), run_time=span * 0.15)
        self.hold("c08.thin")

        self.at("c08.thin2")
        span = self.left("c08.thin2")
        f = math(r"\text{skin} \;\le\; \frac{\operatorname{vol}(R)}{384\,L}", 38, SKIN).move_to([4.35, -1.3, 0])
        self.play(ReplacementTransform(thin, f), run_time=span * 0.35)
        oo = DashedVMobject(Circle(radius=1.35).move_to(oc), num_dashes=40).set_stroke(INK, 2)
        ii = DashedVMobject(Circle(radius=1.35).move_to(ic), num_dashes=40).set_stroke(INK, 2)
        self.play(Create(oo), Create(ii), run_time=span * 0.3)
        self.hold("c08.thin2")

        self.at("c08.three")
        span = self.left("c08.three")
        self.play(FadeOut(VGroup(h1, h2)), *[FadeIn(m) for m in lab.values()], run_time=span * 0.2)
        mid = Intersection(Circle(radius=1.75).move_to(oc), Circle(radius=1.75).move_to(ic), stroke_width=0, fill_color=LEAF, fill_opacity=0.3)
        fst = Difference(Circle(radius=1.75).move_to(oc), Circle(radius=1.35).move_to(ic), stroke_width=0, fill_color=CORE, fill_opacity=0.35)
        lst = Difference(RoundedRectangle(width=7.4, height=4.7, corner_radius=0.35).move_to(x0), Circle(radius=1.35).move_to(oc), stroke_width=0, fill_color=CORE, fill_opacity=0.35)
        each = span * 0.75 / 3
        self.bring_to_back(fst)
        self.play(FadeIn(fst), FadeIn(first), run_time=each * 0.6)
        self.bring_to_back(mid)
        self.play(FadeOut(fst), FadeIn(mid), FadeIn(middle), Create(mline), run_time=each * 0.6)
        self.bring_to_back(lst)
        self.play(FadeIn(lst), FadeIn(lastl), run_time=each * 0.6)
        self.play(FadeOut(lst), run_time=each * 0.4)
        self.hold("c08.three")

        self.at("c08.middle")
        span = self.left("c08.middle")
        self.play(Indicate(mid, color=LEAF, scale_factor=1.05), Indicate(xd, color=HI, scale_factor=1.8), run_time=span * 0.3)
        dia = math(r"\text{diameter} \le \Delta/2", 36, LEAF).move_to([4.35, -2.4, 0])
        self.play(Write(dia), run_time=span * 0.35)
        self.hold("c08.middle")

        self.at("c08.middle2")
        span = self.left("c08.middle2")
        prog = tex(r"progress: the diameter has halved", 26, LEAF).next_to(dia, DOWN, buff=0.25)
        self.play(FadeIn(prog, shift=0.1 * UP), Circumscribe(dia, color=LEAF), run_time=span * 0.5)
        self.hold("c08.middle2")
        self.clear()

    # -- the order of the pieces, padded cover and cut tree --------------------------
    def order(self):
        self.at("c08.order")
        span = self.left("c08.order")
        w, h, y = 1.85, 0.95, 1.0
        xs = [-4.1, -2.05, 0.0, 2.05, 4.1]
        names = ["out-pad 1", "out-pad 3", "last piece", "in-pad 4", "in-pad 2"]
        boxes = [box(w, h, s, size=26).move_to([x, y, 0]) for x, s in zip(xs, names)]
        boxes[2][0].set_fill(FAINT)
        head = tex("The order of the pieces", 40).to_edge(UP, buff=0.4)
        self.play(FadeIn(head), run_time=span * 0.08)
        self.play(FadeIn(boxes[0], shift=0.4 * DOWN), run_time=span * 0.1)
        self.play(FadeIn(boxes[1], shift=0.4 * DOWN), run_time=span * 0.1)
        self.play(FadeIn(boxes[2], shift=0.4 * DOWN), run_time=span * 0.1)
        trio = VGroup(box(0.95, 0.7, "first", size=24), box(1.1, 0.7, "middle", fill=LEAF, stroke=LEAF, size=24), box(0.95, 0.7, "last", size=24)).arrange(RIGHT, buff=0.08)
        trio[1][0].set_fill(opacity=0.35)
        trio.move_to([0, -0.35, 0])
        orl = tex("or", 28, DIM).next_to(trio, LEFT, buff=0.25)
        self.play(FadeIn(trio, shift=0.2 * UP), FadeIn(orl), run_time=span * 0.12)
        rev = CurvedArrow([4.6, 1.75, 0], [1.6, 1.75, 0], angle=0.5, color=DIM, stroke_width=3, tip_length=0.16)
        revl = tex("reverse order of removal", 26, DIM).next_to(rev, UP, buff=0.08)
        self.play(FadeIn(boxes[4], shift=0.4 * DOWN), run_time=span * 0.1)
        self.play(FadeIn(boxes[3], shift=0.4 * DOWN), Create(rev), FadeIn(revl), run_time=span * 0.15)
        self.hold("c08.order")

        self.at("c08.delivers")
        span = self.left("c08.delivers")
        self.play(FadeOut(VGroup(rev, revl, trio, orl)), run_time=span * 0.08)
        skins = VGroup(*[Rectangle(width=0.22, height=h + 0.1, stroke_width=0, fill_color=SKIN, fill_opacity=0.85).move_to([(xs[i] + xs[i + 1]) / 2, y, 0]) for i in range(4)])
        pc = tex("padded cover: for the recursion", 30, SKIN).move_to([0, 2.2, 0])
        self.play(FadeIn(skins), FadeIn(pc), run_time=span * 0.25)
        # cut tree: out1 | (out3 | (R | in4)) | in2
        bx = [(xs[i] + xs[i + 1]) / 2 for i in range(4)]
        cut_at = {"c1": (bx[0], -2.55), "c2": (bx[3], -2.0), "c3": (bx[1], -1.45), "c4": (bx[2], -0.9)}
        leaf_at = [np.array([x, y - h / 2, 0]) for x in xs]
        P = lambda k: np.array([*cut_at[k], 0])
        edges = [(P("c1"), leaf_at[0]), (P("c1"), P("c2")), (P("c2"), P("c3")), (P("c2"), leaf_at[4]), (P("c3"), leaf_at[1]), (P("c3"), P("c4")), (P("c4"), leaf_at[2]), (P("c4"), leaf_at[3])]
        tree = VGroup(*[Line(a, b, color=DIM, stroke_width=2.5) for a, b in edges])
        nodes = VGroup(*[Dot(P(k), radius=0.09, color=PEEL) for k in cut_at])
        peels = VGroup(*[Rectangle(width=0.5, height=h + 0.3, stroke_width=0, fill_color=PEEL, fill_opacity=0.45).move_to([x, y, 0]) for x in bx])
        ct = tex("cut tree: for the merges", 30, PEEL).move_to([0, -3.25, 0])
        self.bring_to_back(peels)
        self.play(FadeIn(peels), Create(tree), FadeIn(nodes), FadeIn(ct), run_time=span * 0.4)
        self.hold("c08.delivers")

        self.at("c08.progress")
        span = self.left("c08.progress")
        self.play(FadeOut(VGroup(pc, tree, nodes, ct)), run_time=span * 0.1)
        caps = VGroup(*[math(r"\le \tfrac78\mu", 30, MASS).next_to(b, UP, buff=0.25) for b in boxes])
        self.play(LaggedStart(*[FadeIn(c, shift=0.1 * DOWN) for c in caps], lag_ratio=0.2), run_time=span * 0.35)
        mb = box(1.85, 0.95, "middle piece", fill=LEAF, stroke=LEAF, size=26)
        mb[0].set_fill(opacity=0.35)
        mb.move_to([0, -1.1, 0])
        orl = tex("or", 28, DIM).next_to(mb, LEFT, buff=0.3)
        md = math(r"\text{parameter } \lfloor\Delta/2\rfloor", 30, LEAF).next_to(mb, DOWN, buff=0.25)
        self.play(FadeIn(mb, shift=0.2 * UP), FadeIn(orl), FadeIn(md), run_time=span * 0.3)
        self.hold("c08.progress")

        self.at("c08.next")
        span = self.left("c08.next")
        self.play(FadeOut(VGroup(mb, orl, md, caps, head, *[b[1] for b in boxes])), run_time=span * 0.08)
        lvl1 = tex("one level of cuts", 30, DIM).move_to([0, 2.2, 0])
        self.play(FadeIn(lvl1), run_time=span * 0.1)
        row2 = VGroup(*[b[0] for b in boxes], skins, peels)
        self.play(row2.animate.scale(0.55).move_to([0, 2.6, 0]), FadeOut(lvl1), run_time=span * 0.15)
        levels = VGroup()
        for li, (cnt, yy) in enumerate([(10, 1.5), (20, 0.45)]):
            ww = 10.2 / cnt
            lv = VGroup(*[RoundedRectangle(width=ww * 0.86, height=0.5, corner_radius=0.06, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.9).move_to([-5.1 + ww * (k + 0.5), yy, 0]) for k in range(cnt)])
            levels.add(lv)
        for lv in levels:
            self.play(LaggedStart(*[FadeIn(b, shift=0.2 * DOWN) for b in lv], lag_ratio=0.03), run_time=span * 0.13)
        merge = Arrow([5.9, 0.3, 0], [5.9, 2.75, 0], buff=0, color=PRICE, stroke_width=5)
        ml = tex(r"many levels of cuts,\\then one merge", 32, PRICE).move_to([0, -1.2, 0])
        mk = mikan(0.45).move_to([4.6, -2.5, 0])
        self.play(GrowArrow(merge), FadeIn(ml), FadeIn(mk, shift=0.3 * UP), run_time=span * 0.2)
        self.hold("c08.next")
        self.clear(0.8)
