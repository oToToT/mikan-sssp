"""Chapter 16: why it is correct (sound plans, progress, scaling) and why it is fast (the bill, Tab. 6, and Thm. 8.6)."""

from common import *  # noqa: F403


def check_mark(size: float = 0.5, color=LEAF, width: float = 8) -> VMobject:
    m = VMobject(color=color, stroke_width=width).set_points_as_corners([LEFT * 0.7, LEFT * 0.15 + DOWN * 0.6, RIGHT * 0.9 + UP * 0.8])
    return m.scale(size / 1.6)


def cross_mark(size: float = 0.4, color=NEG, width: float = 8) -> VGroup:
    return VGroup(Line(UL, DR), Line(UR, DL)).set_stroke(color, width).scale(size / 2)


def card(text: str, w: float, h: float = 0.85, color=DIM, size: float = 32) -> VGroup:
    r = RoundedRectangle(width=w, height=h, corner_radius=0.14, color=color, stroke_width=3)
    return VGroup(r, tex(text, size).move_to(r))


class Ch16(NarratedScene):
    chapter = "16"

    def construct(self):
        self.correctness()
        self.scaling()
        self.bill()
        self.mass_and_small()
        self.theorem()
        self.finish()

    # -- sound plans and progress ------------------------------------------------
    def correctness(self):
        self.at("c16.correct")
        T = self.left("c16.correct")
        box = RoundedRectangle(width=3.2, height=1.5, corner_radius=0.15, color=HI, stroke_width=3)
        act = VGroup(box, tex("Why it works", 36).move_to(box), tex("V", 30, DIM).next_to(box, UP, buff=0.15)).move_to(0.9 * UP)
        q = tex("Why is the answer right?", 42).move_to(1.0 * DOWN)
        self.play(FadeIn(act, shift=0.2 * UP), run_time=min(0.6, 0.3 * T))
        self.play(Write(q), run_time=min(0.9, 0.45 * T))
        head = tex("Why is the answer right?", 42).to_edge(UP, buff=0.4)
        self.head = head

        # a split, and the two things the framework asks of it
        self.at("c16.two")
        self.play(FadeOut(act, shift=0.3 * UP), ReplacementTransform(q, head), run_time=0.6)
        T = self.left("c16.two")
        c = np.array([-3.6, -0.4, 0])
        region = Ellipse(width=3.8, height=2.9, color=CORE, stroke_width=3, fill_color=CORE_FILL, fill_opacity=0.45).move_to(c)
        cut = Ellipse(width=1.7, height=1.3, color=INK, stroke_width=4).move_to(c + 0.55 * LEFT)
        skin = Ellipse(width=1.95, height=1.55, color=SKIN, stroke_width=2).move_to(c + 0.55 * LEFT)
        skin = DashedVMobject(skin, num_dashes=28)
        lab = tex("one call, split into pieces", 28, DIM).next_to(region, DOWN, buff=0.3)
        self.play(FadeIn(region), Create(cut), Create(skin), FadeIn(lab), run_time=min(1.2, 0.25 * T))
        c1 = card("its plans are sound", 4.6).move_to([2.9, 0.5, 0])
        c2 = card("its children make progress", 4.6).move_to([2.9, -1.3, 0])
        n1 = tex("1", 30, DIM).next_to(c1, LEFT, buff=0.25)
        n2 = tex("2", 30, DIM).next_to(c2, LEFT, buff=0.25)
        arr = Arrow(region.get_right() + 0.1 * RIGHT, [0.05, -0.4, 0], buff=0.05, color=DIM, stroke_width=3)
        self.wait(0.2 * T)
        self.play(GrowArrow(arr), FadeIn(c1, shift=0.2 * LEFT), FadeIn(n1), run_time=min(1.0, 0.2 * T))
        self.wait(0.12 * T)
        self.play(FadeIn(c2, shift=0.2 * LEFT), FadeIn(n2), run_time=min(0.8, 0.15 * T))

        # sound: feasible prices in, feasible prices out
        self.at("c16.sound")
        T = self.left("c16.sound")
        top1 = card("sound plans", 3.6, 0.75, HI, 30).move_to([-3.2, 2.35, 0])
        top2 = card("progress", 3.6, 0.75, DIM, 30).move_to([3.2, 2.35, 0])
        self.play(FadeOut(VGroup(region, cut, skin, lab, arr, n1, n2)), ReplacementTransform(c1, top1), ReplacementTransform(c2, top2), run_time=min(0.8, 0.15 * T))
        y = -0.5
        pieces = VGroup()
        for i, x in enumerate([-5.7, -4.1, -2.5]):
            r = RoundedRectangle(width=1.4, height=1.0, corner_radius=0.1, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=2).move_to([x, y, 0])
            pieces.add(VGroup(r, math(f"p_{i + 1}", 34, PRICE).move_to(r)))
        pin = tex("feasible prices on the pieces", 26, PRICE).next_to(pieces, DOWN, buff=0.3)
        self.play(LaggedStart(*[FadeIn(p, shift=0.2 * UP) for p in pieces], lag_ratio=0.2), FadeIn(pin), run_time=min(1.2, 0.22 * T))
        a1 = Arrow([-1.7, y, 0], [-0.55, y, 0], buff=0, color=DIM, stroke_width=3)
        mbox = RoundedRectangle(width=1.9, height=1.0, corner_radius=0.12, color=INK, stroke_width=3).move_to([0.5, y, 0])
        mtxt = tex("merge", 32).move_to(mbox)
        rounds = tex(r"rounds $\le$ its limit", 26, COST).next_to(mbox, DOWN, buff=0.3)
        self.play(GrowArrow(a1), Create(mbox), Write(mtxt), run_time=min(0.8, 0.15 * T))
        self.play(FadeIn(rounds), Indicate(mbox, color=COST, scale_factor=1.06), run_time=min(0.9, 0.17 * T))
        a2 = Arrow([1.55, y, 0], [2.7, y, 0], buff=0, color=DIM, stroke_width=3)
        out = RoundedRectangle(width=3.4, height=1.0, corner_radius=0.1, color=PRICE, fill_color=PRICE, fill_opacity=0.18, stroke_width=3).move_to([4.75, y, 0])
        pout = math("p", 38, PRICE).move_to(out)
        ok = tex("feasible prices", 26, PRICE).next_to(out, DOWN, buff=0.3)
        chk = check_mark(0.45).next_to(ok, RIGHT, buff=0.2)
        self.play(GrowArrow(a2), FadeIn(out), FadeIn(pout), run_time=min(0.7, 0.13 * T))
        self.play(FadeIn(ok), Create(chk), run_time=min(0.6, 0.12 * T))
        sound_pic = VGroup(pieces, pin, a1, mbox, mtxt, rounds, a2, out, pout, ok, chk)

        # why the plans are sound: two covers, short walks
        self.at("c16.sound2")
        T = self.left("c16.sound2")
        self.play(FadeOut(sound_pic), run_time=min(0.5, 0.06 * T))
        yy = -0.4
        # padded cover: two pieces that overlap in a thin skin
        xa = -4.5
        left = Rectangle(width=1.75, height=1.5, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=2).move_to([xa - 0.62, yy, 0])
        right = Rectangle(width=1.75, height=1.5, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=2).move_to([xa + 0.62, yy, 0])
        sk = Rectangle(width=0.5, height=1.5, stroke_width=0, fill_color=SKIN, fill_opacity=0.75).move_to([xa, yy, 0])
        wa = Arrow([xa + 1.2, yy - 0.3, 0], [xa - 1.2, yy - 0.3, 0], buff=0, color=NEG, stroke_width=4, max_tip_length_to_length_ratio=0.12)
        padded = VGroup(left, right, sk, wa, tex("padded cover", 28).move_to([xa, yy - 1.2, 0]), tex("crossing pays the skin", 24, DIM).move_to([xa, yy - 1.65, 0]))
        # peeled cover: two disjoint sides, a wide peel straddling the cut
        xb = 0.0
        sides = VGroup(
            Rectangle(width=1.6, height=1.5, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=2).move_to([xb - 0.8, yy, 0]),
            Rectangle(width=1.6, height=1.5, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=2).move_to([xb + 0.8, yy, 0]),
        )
        pl = Rectangle(width=1.4, height=1.5, stroke_width=0, fill_color=PEEL, fill_opacity=0.55).move_to([xb, yy, 0])
        cutl = Line([xb, yy - 0.75, 0], [xb, yy + 0.75, 0], color=INK, stroke_width=5)
        wb = Arrow([xb + 1.25, yy - 0.3, 0], [xb - 1.25, yy - 0.3, 0], buff=0, color=NEG, stroke_width=4, max_tip_length_to_length_ratio=0.12)
        peeled = VGroup(sides, pl, cutl, wb, tex("peeled cover", 28).move_to([xb, yy - 1.2, 0]), tex("crossing pays half the peel", 24, DIM).move_to([xb, yy - 1.65, 0]))
        # a cheapest walk is short
        xc = 4.5
        pts = [np.array([xc - 1.4 + 0.7 * i, yy + 0.35 * np.sin(1.7 * i), 0]) for i in range(5)]
        walk = VGroup(*[Line(pts[i], pts[i + 1], color=PRICE, stroke_width=4) for i in range(4)], *[Dot(p, radius=0.07, color=INK) for p in pts])
        br = Brace(VGroup(*[Dot(p) for p in pts]), DOWN, buff=0.15, color=DIM)
        short = VGroup(walk, br, tex("cheapest walks are short", 28).move_to([xc, yy - 1.2, 0]), tex(r"positive length $\le 2\Delta$", 24, DIM).move_to([xc, yy - 1.65, 0]))
        third = 0.27 * T
        for g in (padded, peeled, short):
            self.play(FadeIn(g, shift=0.15 * UP), run_time=min(0.9, 0.5 * third))
            self.wait(max(third - min(0.9, 0.5 * third), 0.05))
        tick1 = check_mark(0.45).next_to(top1, RIGHT, buff=0.2)
        self.play(Create(tick1), run_time=min(0.5, 0.05 * T))
        covers = VGroup(padded, peeled, short)

        # progress: mass at most seven eighths, or half the parameter
        self.at("c16.progress")
        T = self.left("c16.progress")
        self.play(FadeOut(covers), top1[0].animate.set_color(DIM), top2[0].animate.set_color(HI), run_time=min(0.6, 0.08 * T))
        x0 = -6.0
        parent = Rectangle(width=6.4, height=0.55, stroke_color=MASS, stroke_width=2, fill_color=MASS, fill_opacity=0.35)
        parent.move_to([x0, 0.6, 0], aligned_edge=LEFT)
        plab = tex(r"a call: mass $M$", 28, MASS).next_to(parent, UP, buff=0.15).align_to(parent, LEFT)
        child = Rectangle(width=6.4 * 7 / 8, height=0.55, stroke_color=MASS, stroke_width=2, fill_color=MASS, fill_opacity=0.6)
        child.move_to([x0, -0.7, 0], aligned_edge=LEFT)
        clab = math(r"\le \tfrac78\,M", 32, MASS).next_to(child, RIGHT, buff=0.25)
        chlab = tex("a child", 28, DIM).next_to(child, UP, buff=0.15).align_to(child, LEFT)
        self.play(FadeIn(parent), FadeIn(plab), run_time=min(0.6, 0.1 * T))
        self.play(TransformFromCopy(parent, child), FadeIn(chlab), run_time=min(0.9, 0.14 * T))
        self.play(Write(clab), run_time=min(0.6, 0.1 * T))
        # or: the diameter parameter halves
        orr = tex("or", 32, DIM).move_to([2.25, -0.1, 0])
        cc = np.array([4.6, 0.1, 0])
        big = Circle(radius=1.15, color=CORE, stroke_width=3).move_to(cc)
        dia = DoubleArrow(cc + 1.15 * LEFT, cc + 1.15 * RIGHT, buff=0, color=INK, stroke_width=3, tip_length=0.18)
        dl = math(r"\Delta", 32).next_to(dia, UP, buff=0.08)
        self.play(FadeIn(orr), Create(big), GrowFromCenter(dia), FadeIn(dl), run_time=min(0.9, 0.14 * T))
        small = Circle(radius=0.58, color=CORE, stroke_width=3).move_to(cc)
        dia2 = DoubleArrow(cc + 0.58 * LEFT, cc + 0.58 * RIGHT, buff=0, color=INK, stroke_width=3, tip_length=0.14)
        dl2 = math(r"\le \Delta/2", 30).next_to(big, DOWN, buff=0.2)
        self.play(ReplacementTransform(big, small), ReplacementTransform(dia, dia2), ReplacementTransform(dl, dl2), run_time=min(1.0, 0.16 * T))
        rule = tex(r"every child: mass $\le \tfrac78 M$, or parameter $\le \Delta/2$", 30).move_to([0, -2.6, 0])
        self.play(FadeIn(rule, shift=0.15 * UP), run_time=min(0.7, 0.12 * T))
        prog = VGroup(parent, plab, child, clab, chlab, orr, small, dia2, dl2, rule)

        # the recursion ends
        self.at("c16.terminate")
        T = self.left("c16.terminate")
        tick2 = check_mark(0.45).next_to(top2, RIGHT, buff=0.2)
        self.play(FadeOut(prog), top2[0].animate.set_color(DIM), Create(tick2), run_time=min(0.5, 0.12 * T))
        tree, levels = self.call_tree()
        self.tree = tree
        meas = math(r"M_i + \Delta_i \;<\; M + \Delta", 34).move_to([4.4, 0.6, 0])
        each = (0.62 * T) / len(levels)
        for k, lev in enumerate(levels):
            anims = [FadeIn(lev, shift=0.1 * DOWN)]
            if k == 1:
                anims.append(Write(meas))
            self.play(*anims, run_time=max(each, 0.2))
        ends = tex("the recursion ends", 30, INK).move_to([4.4, -0.4, 0])
        self.play(FadeIn(ends), run_time=min(0.5, 0.12 * T))

        # restricted costs: no check fails, every returned potential is feasible
        self.at("c16.never")
        T = self.left("c16.never")
        notes = VGroup(tex("on restricted costs:", 28, DIM), tex("no check fails", 30, LEAF), tex("every returned potential", 30, PRICE), tex("is feasible", 30, PRICE)).arrange(DOWN, buff=0.22, aligned_edge=LEFT).move_to([4.4, -0.3, 0])
        self.play(FadeOut(meas), FadeOut(ends), FadeIn(notes[0]), run_time=min(0.6, 0.12 * T))
        nodes = [n for lev in levels for n in lev if isinstance(n, Circle)]
        self.play(LaggedStart(*[n.animate.set_stroke(LEAF, width=4) for n in reversed(nodes)], lag_ratio=0.05), FadeIn(notes[1]), run_time=min(1.6, 0.35 * T))
        ps = [tag("p", n, LEFT, PRICE, 26, buff=0.1) for n in nodes[:4]]
        self.play(FadeIn(VGroup(*ps)), FadeIn(notes[2:]), run_time=min(0.8, 0.2 * T))
        self.hold("c16.never")
        self.play(FadeOut(VGroup(tree, notes, *ps, top1, top2, tick1, tick2)), run_time=0.4)

    def call_tree(self):
        """A recursion tree whose calls shrink: circles sized by mass."""
        cx, ys = -2.0, [0.95, -0.35, -1.55, -2.65]
        root = Circle(radius=0.42, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=3).move_to([cx, ys[0], 0])
        xs1 = [cx - 3.0, cx, cx + 3.0]
        r1 = [0.3, 0.26, 0.28]
        l1 = [Circle(radius=r, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=3).move_to([x, ys[1], 0]) for x, r in zip(xs1, r1)]
        l2, l3 = [], []
        for x in xs1:
            for d in (-0.7, 0.7):
                l2.append(Circle(radius=0.17, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=3).move_to([x + d, ys[2], 0]))
        for c in l2:
            for d in (-0.22, 0.22):
                l3.append(Circle(radius=0.08, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=3).move_to(c.get_center() + np.array([d, ys[3] - ys[2], 0])))

        def edges(parents, kids, per):
            return [Line(p.get_bottom(), k.get_top(), color=FAINT, stroke_width=2) for i, p in enumerate(parents) for k in kids[per * i : per * (i + 1)]]

        lev0 = VGroup(root)
        lev1 = VGroup(*edges([root], l1, 3), *l1)
        lev2 = VGroup(*edges(l1, l2, 2), *l2)
        lev3 = VGroup(*edges(l2, l3, 2), *l3)
        return VGroup(lev0, lev1, lev2, lev3), [lev0, lev1, lev2, lev3]

    # -- scaling: all corrections succeed, or one fails ------------------------------
    def scaling(self):
        self.at("c16.scales")
        T = self.left("c16.scales")
        y = 0.4
        boxes = VGroup()
        names = ["scale 1", "scale 2", "", "scale $J$"]
        for i, x in enumerate([-5.9, -4.4, -3.15, -1.9]):
            if names[i] == "":
                boxes.add(math(r"\cdots", 36, DIM).move_to([x, y, 0]))
                continue
            r = RoundedRectangle(width=1.2, height=0.9, corner_radius=0.1, color=INK, stroke_width=3).move_to([x, y, 0])
            boxes.add(VGroup(r, tex(names[i], 24, DIM).next_to(r, DOWN, buff=0.15)))
        br = Brace(VGroup(boxes[0], boxes[3]), UP, buff=0.15, color=DIM)
        brl = tex("one correction per scale", 26, DIM).next_to(br, UP, buff=0.1)
        self.play(FadeIn(boxes, lag_ratio=0.2), GrowFromCenter(br), FadeIn(brl), run_time=min(1.0, 0.18 * T))
        checks = VGroup(*[check_mark(0.5).move_to(boxes[i][0]) for i in (0, 1, 3)])
        self.play(LaggedStart(*[Create(c) for c in checks], lag_ratio=0.3), run_time=min(1.0, 0.18 * T))
        a1 = Arrow([-1.2, y, 0], [-0.3, y, 0], buff=0, color=DIM, stroke_width=3)
        dj = card("Dijkstra", 1.9, 0.9, INK, 28).move_to([0.75, y, 0])
        a2 = Arrow([1.75, y, 0], [2.4, y, 0], buff=0, color=DIM, stroke_width=3)
        rd = card("round", 1.4, 0.9, INK, 28).move_to([3.15, y, 0])
        a3 = Arrow([3.9, y, 0], [4.5, y, 0], buff=0, color=DIM, stroke_width=3)
        dist = VGroup(tex("exact", 30, PRICE), tex("distances", 30, PRICE)).arrange(DOWN, buff=0.12).move_to([5.6, y, 0])
        self.play(GrowArrow(a1), FadeIn(dj), run_time=min(0.7, 0.13 * T))
        self.play(GrowArrow(a2), FadeIn(rd), run_time=min(0.6, 0.11 * T))
        self.play(GrowArrow(a3), FadeIn(dist, shift=0.1 * RIGHT), run_time=min(0.7, 0.13 * T))
        tail = VGroup(a1, dj, a2, rd, a3, dist)

        self.at("c16.fail")
        T = self.left("c16.fail")
        bad = boxes[1][0]
        x = cross_mark(0.42).move_to(bad)
        self.play(FadeOut(checks[1]), bad.animate.set_color(NEG), Create(x), tail.animate.set_opacity(0.25), run_time=min(0.8, 0.12 * T))
        d1 = Arrow(bad.get_bottom() + 0.45 * DOWN, bad.get_bottom() + 1.25 * DOWN, buff=0, color=NEG, stroke_width=3)
        nr = tex("the costs at that scale were not restricted", 30, NEG).next_to(d1, DOWN, buff=0.15)
        nr.shift((-6.6 - nr.get_left()[0]) * RIGHT)
        self.play(GrowArrow(d1), FadeIn(nr), run_time=min(0.9, 0.16 * T))
        cyc = WGraph({"a": [3.9, -3.0], "b": [5.9, -3.0], "c": [4.9, -1.5]}, [("a", "c", 2), ("c", "b", -5), ("b", "a", 1)], labels=False, size=28)
        sv = Dot([1.9, -2.75, 0], radius=0.12, color=HI)
        sl = math("s", 30, HI).next_to(sv, LEFT, buff=0.12)
        sa = Arrow(sv.get_center(), cyc.v["a"].get_center(), buff=0.16, color=DIM, stroke_width=3)
        only = tex("only if $s$ reaches a negative cycle", 30).move_to([-3.0, -2.75, 0])
        self.wait(0.12 * T)
        self.play(FadeIn(only), FadeIn(sv), FadeIn(sl), run_time=min(0.7, 0.12 * T))
        self.play(GrowArrow(sa), Create(cyc), run_time=min(1.0, 0.16 * T))
        ring = VGroup(*[cyc.e[k].copy().set_stroke(NEG, width=7) for k in cyc.e])
        self.play(Create(ring), run_time=min(0.6, 0.1 * T))
        self.hold("c16.fail")
        self.clear()

    # -- the bill of a call (Tab. 6) ---------------------------------------------
    def bill(self):
        self.at("c16.bill")
        T = self.left("c16.bill")
        title = tex("The bill of one call", 40).to_edge(UP, buff=0.3)
        sub = tex("work per credit of its children, constant factors omitted", 24, DIM).next_to(title, DOWN, buff=0.12)
        xn, xc, xw = -6.5, 0.0, 1.6
        hy = 2.0
        heads = VGroup(
            tex("line of the bill", 26, DIM).move_to([xn, hy, 0], aligned_edge=LEFT),
            tex("cost per credit", 26, DIM).move_to([xc, hy, 0]),
            tex("why it is small", 26, DIM).move_to([xw, hy, 0], aligned_edge=LEFT),
        )
        r1 = Line([-6.6, hy - 0.32, 0], [6.6, hy - 0.32, 0], color=FAINT, stroke_width=2)
        rows = [
            ("division searches", r"\tau", r"$\tau$ levels, aligned queues"),
            ("wide searches", r"1", "growth cap, disjoint cores"),
            ("division chain, on the peels", r"\sqrt{L}\,/\,b", "the peels of all levels telescope"),
            ("division chain, on the whole set", r"L\,/\,(b\tau)", "small leaves pay; tolerance rule"),
            ("heavy ending", r"L^{3/8}", "two thin cuts"),
            ("wide chain", r"N_{\mathrm{wide}} \approx \tau", "peel inside the peel"),
        ]
        ys = [1.35, 0.7, 0.05, -0.6, -1.25, -1.9]
        names, costs, whys = VGroup(), VGroup(), VGroup()
        for (nm, c, w), y in zip(rows, ys):
            names.add(tex(nm, 28, DIM).move_to([xn, y, 0], aligned_edge=LEFT))
            costs.add(math(c, 34, COST).move_to([xc, y, 0]))
            whys.add(tex(w, 26, DIM).move_to([xw, y, 0], aligned_edge=LEFT))
        self.play(Write(title), FadeIn(sub), run_time=min(1.0, 0.2 * T))
        self.play(FadeIn(heads), Create(r1), LaggedStart(*[FadeIn(n, shift=0.1 * RIGHT) for n in names], lag_ratio=0.1), run_time=min(1.6, 0.35 * T))
        self.heads, self.names = heads, names
        box = None
        for k, cue in enumerate(["c16.l1", "c16.l2", "c16.l3", "c16.l4", "c16.l5", "c16.l6"]):
            self.at(cue)
            T = self.left(cue)
            nb = SurroundingRectangle(VGroup(names[k], whys[k], costs[k]), color=HI, buff=0.1, stroke_width=3)
            nb.stretch_to_fit_width(13.3).set_x(0)
            first = [names[k].animate.set_color(INK)]
            first.append(Create(nb) if box is None else ReplacementTransform(box, nb))
            if box is not None:
                first.append(names[k - 1].animate.set_color(INK))
            box = nb
            self.play(*first, run_time=min(0.5, 0.15 * T))
            self.play(Write(costs[k]), run_time=min(0.8, 0.25 * T))
            self.play(FadeIn(whys[k], shift=0.1 * LEFT), run_time=min(0.6, 0.2 * T))

        # every line is at most about tau, and so is the total
        self.at("c16.total")
        T = self.left("c16.total")
        marks = VGroup(*[math(r"\lesssim \tau", 32, LEAF).move_to([xw, y, 0], aligned_edge=LEFT) for y in ys])
        newhead = tex("at most about $\\tau$", 26, DIM).move_to([xw, hy, 0], aligned_edge=LEFT)
        self.play(FadeOut(box), run_time=min(0.3, 0.05 * T))
        self.play(LaggedStart(*[ReplacementTransform(w, m) for w, m in zip(whys, marks)], lag_ratio=0.12), ReplacementTransform(heads[2], newhead), run_time=min(1.8, 0.3 * T))
        r2 = Line([-6.6, -2.32, 0], [6.6, -2.32, 0], color=FAINT, stroke_width=2)
        tn = tex(r"\textbf{total}", 30).move_to([xn, -2.75, 0], aligned_edge=LEFT)
        tc = math(r"\tau = \sqrt{L/b}", 38, COST).move_to([xc, -2.75, 0])
        self.play(Create(r2), FadeIn(tn), run_time=min(0.5, 0.1 * T))
        self.play(Write(tc), run_time=min(1.0, 0.2 * T))
        self.play(Circumscribe(tc, color=HI), run_time=min(1.0, 0.2 * T))
        self.hold("c16.total")
        self.clear()

    # -- work proportional to mass; small calls ----------------------------------------
    def mass_and_small(self):
        self.at("c16.eighth")
        T = self.left("c16.eighth")
        x0, w = -3.6, 8.8
        mass = Rectangle(width=w, height=0.6, stroke_color=MASS, stroke_width=2, fill_color=MASS, fill_opacity=0.3).move_to([x0, 1.4, 0], aligned_edge=LEFT)
        ml = tex("mass $M$", 30, MASS).next_to(mass, LEFT, buff=0.3)
        ticks = VGroup(*[DashedLine([x0 + w * k / 8, 1.1, 0], [x0 + w * k / 8, 0.0, 0], color=FAINT, stroke_width=2) for k in range(1, 8)])
        eighth = Brace(Line([x0, 1.1, 0], [x0 + w / 8, 1.1, 0]), DOWN, buff=0.05, color=DIM)
        el = math(r"M/8", 26, DIM).next_to(eighth, DOWN, buff=0.08)
        self.play(FadeIn(mass), FadeIn(ml), run_time=min(0.7, 0.08 * T))
        self.play(Create(ticks), GrowFromCenter(eighth), FadeIn(el), run_time=min(0.8, 0.1 * T))
        credit = Rectangle(width=w * 0.2, height=0.6, stroke_color=MASS, stroke_width=2, fill_color=MASS, fill_opacity=0.85).move_to([x0, -0.6, 0], aligned_edge=LEFT)
        cl = tex(r"credit $\Psi$", 30, MASS).next_to(credit, LEFT, buff=0.3).align_to(ml, RIGHT)
        cl2 = tex("of its children", 26, DIM).next_to(credit, RIGHT, buff=0.3)
        self.play(GrowFromEdge(credit, LEFT), FadeIn(cl), FadeIn(cl2), run_time=min(1.0, 0.12 * T))
        f = math(r"M \;\le\; 8\,\Psi", 46, MASS).move_to([0, -1.75, 0])
        self.play(Write(f), run_time=min(0.9, 0.12 * T))
        self.wait(0.12 * T)
        fit = tex(r"work proportional to $M$ costs at most 8 per credit: it fits in the bill", 30, COST).move_to([0, -2.85, 0])
        self.play(FadeIn(fit, shift=0.15 * UP), run_time=min(0.8, 0.1 * T))
        self.hold("c16.eighth")
        self.clear(0.35)

        self.at("c16.small")
        T = self.left("c16.small")
        cx = -3.4
        root = Circle(radius=0.38, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=3).move_to([cx, 2.3, 0])
        kids = [Circle(radius=r, color=CORE, fill_color=CORE_FILL, fill_opacity=0.6, stroke_width=3).move_to([cx + dx, 0.9, 0]) for dx, r in ((-1.9, 0.3), (0.0, 0.27), (1.9, 0.2))]
        es = VGroup(*[Line(root.get_bottom(), k.get_top(), color=FAINT, stroke_width=2) for k in kids])
        sm = kids[2]
        top = sm.get_bottom()
        tri = Polygon(top, top + np.array([-1.0, -2.9, 0]), top + np.array([1.0, -2.9, 0]), stroke_color=DIM, stroke_width=2, fill_color=FAINT, fill_opacity=0.6)
        self.play(FadeIn(root), Create(es), FadeIn(VGroup(*kids)), run_time=min(0.8, 0.15 * T))
        self.play(sm.animate.set_stroke(HI, width=4), FadeIn(tri), run_time=min(0.7, 0.13 * T))
        lab = tex(r"a small call: mass $M_0 < 2^{2\tau}$", 30, HI).move_to([2.9, 1.0, 0])
        bill = math(r"\text{its whole subtree} \;\lesssim\; M_0 \cdot \tau \cdot L", 36, COST).move_to([2.9, -0.6, 0])
        self.play(FadeIn(lab), run_time=min(0.6, 0.12 * T))
        self.play(Write(bill), run_time=min(1.2, 0.3 * T))
        self.hold("c16.small")
        self.clear(0.35)

    # -- the main theorem --------------------------------------------------------------
    def theorem(self):
        self.at("c16.correction")
        T = self.left("c16.correction")
        head = tex("one correction", 34, DIM).move_to([0, 2.9, 0])
        f1 = math(r"V \cdot L \cdot \sqrt{L/b}", 54, COST).move_to([0, 1.8, 0])
        self.play(FadeIn(head), Write(f1), run_time=min(1.2, 0.15 * T))
        notes = VGroup(math(r"V \approx m", 32, DIM), math(r"L \approx \log n", 32, DIM), math(r"8b \approx \log\log n", 32, DIM)).arrange(RIGHT, buff=1.0).move_to([0, 0.65, 0])
        self.wait(0.15 * T)
        self.play(LaggedStart(*[FadeIn(n, shift=0.1 * DOWN) for n in notes], lag_ratio=0.3), run_time=min(1.5, 0.2 * T))
        f2 = math(r"= \; m \cdot \frac{\log^{3/2} n}{\sqrt{\log\log n}}", 54, COST).move_to([0, -0.75, 0])
        self.play(Write(f2), run_time=min(1.4, 0.2 * T))

        self.at("c16.total2")
        T = self.left("c16.total2")
        times = math(r"\times \;\; \log(nW) \text{ corrections}", 40, PRICE).move_to([0, -2.2, 0])
        self.play(FadeIn(times, shift=0.15 * UP), run_time=min(0.9, 0.12 * T))
        self.wait(0.15 * T)
        frame = RoundedRectangle(width=11.6, height=4.4, corner_radius=0.2, color=PEEL, stroke_width=3).move_to([0, 0.2, 0])
        name = tex(r"\textbf{Theorem} (Mikan)", 36).move_to([0, 1.85, 0])
        bound = math(r"O\!\left(n \;+\; \frac{m\,\log^{3/2} n\,\log(nW)}{\sqrt{\log\log n}}\right)", 58, PEEL).move_to([0, 0.45, 0])
        self.play(FadeOut(VGroup(head, notes)), ReplacementTransform(VGroup(f1, f2, times), bound), run_time=min(1.6, 0.2 * T))
        self.play(Create(frame), FadeIn(name), run_time=min(1.0, 0.13 * T))
        m = mikan(0.32).next_to(frame, DOWN, buff=0.3).shift(4.8 * RIGHT)
        self.play(FadeIn(m, shift=0.2 * UP), run_time=min(0.6, 0.08 * T))

        self.at("c16.det")
        T = self.left("c16.det")
        badges = VGroup(*[card(s, 2.9, 0.7, HI, 30) for s in ("deterministic", "worst case", "word RAM")]).arrange(RIGHT, buff=0.4).move_to([0, -1.05, 0])
        self.play(LaggedStart(*[FadeIn(b, shift=0.15 * UP) for b in badges], lag_ratio=0.3), run_time=min(1.5, 0.6 * T))
        self.hold("c16.det")
