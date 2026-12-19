"""Chapter 12: compact leaves, the tolerance rule, and Carve (Figs. 15, 32, 33, 34)."""

from common import *  # noqa: F403

OUTER = interpolate_color(ManimColor(PEEL), ManimColor(INK), 0.45)  # the wide peel, light orange
ACTS = ["The framework", "One cut", "One division", "One call", "Why it works"]

# The frontier after a division: (kind, exact mass, duplicated mass); s small, F fat, N compact but not fat.
FRONTIER = [("s", 6, 1), ("F", 25, 9), ("s", 7, 1), ("s", 6, 1), ("N", 8, 12), ("s", 7, 1), ("F", 22, 8), ("s", 6, 1), ("s", 7, 1), ("s", 6, 1)]
U = 0.088  # screen width of one unit of mass in the rows


def rect(w: float, h: float = 0.55, stroke=CORE, fill=CORE_FILL, op: float = 1.0, sw: float = 1.5) -> Rectangle:
    return Rectangle(width=w, height=h, stroke_color=stroke, stroke_width=sw, fill_color=fill, fill_opacity=op)


def centers(widths: list, gap: float, cx: float = 0.0) -> list:
    total = sum(widths) + gap * (len(widths) - 1)
    x, out = cx - total / 2, []
    for w in widths:
        out.append(x + w / 2)
        x += w + gap
    return out


def whole_piece(kind: str, ex: int, dup: int, h: float = 0.55) -> Rectangle:
    if kind == "s":
        return rect((ex + dup) * U, h)
    return rect((ex + dup) * U, h, LEAF, LEAF, 0.35, 2)


def split_piece(kind: str, ex: int, dup: int, h: float = 0.55) -> VGroup:
    if kind == "s":
        a, b = rect(ex * U, h), rect(dup * U, h, CORE, SKIN, 0.3)
    else:
        a, b = rect(ex * U, h, LEAF, LEAF, 0.6, 2), rect(dup * U, h, LEAF, LEAF, 0.12, 2)
    return VGroup(a, b).arrange(RIGHT, buff=0)


def exact_seg(kind: str, ex: int, h: float = 0.55) -> Rectangle:
    if kind == "s":
        return rect(ex * U, h)
    return rect(ex * U, h, LEAF, LEAF, 0.6, 2)


class Ch12(NarratedScene):
    chapter = "12"

    def construct(self):
        self.act()
        self.cluster()
        self.ownership()
        self.carve()
        self.series()
        self.finish()

    def purge(self, *mobs) -> None:
        """Drop from the scene every top-level entry that belongs to these mobjects (left over after a merging transform)."""
        fam = set()
        for m in mobs:
            fam.update(m.get_family())
        self.mobjects = [m for m in self.mobjects if m not in fam]

    # -- Act IV ------------------------------------------------------------------------
    def act(self):
        self.at("c12.trouble")
        T = self.left("c12.trouble")
        n = tex("Act IV", 30, DIM)
        t = tex("One call", 64, PEEL)
        g = VGroup(n, t).arrange(DOWN, buff=0.25).move_to([0, 1.3, 0])
        self.play(FadeIn(g, shift=0.2 * UP), run_time=0.3 * T)
        a, b = rect(5.4, 0.5), rect(0.6, 0.5)
        bars = VGroup(a, b).arrange(RIGHT, buff=0.12).move_to([0, -0.9, 0])
        sub = tex("real cuts are not balanced", 32).next_to(bars, DOWN, buff=0.4)
        self.play(FadeIn(bars), FadeIn(sub), run_time=0.3 * T)
        self.hold("c12.trouble")
        self.clear()

    # -- a dense cluster, swallowed by a ball; cut around it ----------------------------------
    def cluster(self):
        rng = np.random.default_rng(11)
        c = np.array([-1.6, -0.5, 0])
        region = RoundedRectangle(width=11.6, height=5.2, corner_radius=0.8, stroke_color=DIM, stroke_width=2).move_to([0, -0.55, 0])
        bg = []
        while len(bg) < 44:
            p = np.array([rng.uniform(-5.4, 5.4), rng.uniform(-2.85, 1.75), 0])
            free = not (0.7 < p[0] < 4.6 and 0.15 < p[1] < 1.95)  # room for the labels
            if free and np.linalg.norm(p - c) > 1.75 and all(np.linalg.norm(p - q) > 0.45 for q in bg):
                bg.append(p)
        cl = []
        while len(cl) < 24:
            r, a = 0.82 * np.sqrt(rng.uniform(0.04, 1)), rng.uniform(0, TAU)
            p = c + r * np.array([np.cos(a), np.sin(a), 0])
            if all(np.linalg.norm(p - q) > 0.2 for q in cl):
                cl.append(p)
        bgd = VGroup(*[Dot(p, radius=0.06, color=INK) for p in bg])
        cld = VGroup(*[Dot(p, radius=0.06, color=INK) for p in cl])
        cen = Dot(c, radius=0.1, color=HI)

        self.at("c12.cluster")
        T = self.left("c12.cluster")
        head = tex("short paths to and from one center", 34).move_to([0, 3.2, 0])
        self.play(Create(region), FadeIn(bgd), FadeIn(head), run_time=0.25 * T)
        self.play(LaggedStart(*[FadeIn(d, scale=0.5) for d in cld], lag_ratio=0.03), run_time=0.2 * T)
        self.play(FadeIn(cen, scale=0.5), run_time=0.1 * T)
        far = np.argsort([-np.linalg.norm(p - c) for p in cl])
        picks, used = [], []
        for i in far:  # four far vertices in different directions
            a = np.arctan2(*(cl[i] - c)[1::-1])
            if all(abs((a - b + PI) % TAU - PI) > 1.2 for b in used):
                picks.append(cl[i])
                used.append(a)
            if len(picks) == 4:
                break
        arcs = VGroup()
        for p in picks:
            arcs.add(CurvedArrow(c, p, angle=0.9, color=PRICE, stroke_width=2.5, tip_length=0.12))
            arcs.add(CurvedArrow(p, c, angle=0.9, color=PEEL, stroke_width=2.5, tip_length=0.12))
        self.play(LaggedStart(*[Create(a) for a in arcs], lag_ratio=0.05), run_time=0.3 * T)

        # a ball swallows much of the set in one shell
        self.at("c12.swallow")
        T = self.left("c12.swallow")
        shells = VGroup(*[Circle(radius=r, color=FAINT, stroke_width=2).move_to(c) for r in (0.45, 0.95, 1.45, 1.95)])
        ball = Circle(radius=0.45, stroke_color=CORE, stroke_width=2, fill_color=CORE_FILL, fill_opacity=0.55).move_to(c)
        self.play(FadeOut(arcs), Create(shells), run_time=0.15 * T)
        self.add(ball, cld, cen)
        self.play(GrowFromCenter(ball), run_time=0.15 * T)
        self.play(ball.animate.scale(0.95 / 0.45), run_time=0.25 * T)
        say = tex(r"one shell:\\ a big part of the set", 30, NEG).move_to([2.6, 1.05, 0])
        h2 = tex("no light cut nearby", 34, NEG).move_to(head)
        self.play(FadeIn(say), Transform(head, h2), run_time=0.2 * T)

        # cut around the set with two thin cuts
        self.at("c12.around")
        T = self.left("c12.around")
        c1 = Circle(radius=1.3, color=INK, stroke_width=3).move_to(c + np.array([-0.18, 0.1, 0]))
        c2 = Circle(radius=1.3, color=INK, stroke_width=3).move_to(c + np.array([0.18, -0.1, 0]))
        h3 = tex("cut around it, a little further out", 34).move_to(head)
        lab = tex(r"two thin cuts\\(the heavy outcome)", 30).move_to([2.6, 1.05, 0])
        self.play(FadeOut(ball), FadeOut(shells), Transform(head, h3), FadeOut(say), run_time=0.2 * T)
        self.play(Create(c1), run_time=0.22 * T)
        self.play(Create(c2), FadeIn(lab), run_time=0.22 * T)

        # the middle piece is a compact leaf
        self.at("c12.compact")
        T = self.left("c12.compact")
        mid = Intersection(c1, c2, stroke_color=LEAF, stroke_width=3, fill_color=LEAF, fill_opacity=0.35)
        self.add(mid, cld, cen)
        lab2 = tex(r"a compact leaf:\\ small diameter", 30, LEAF).move_to([2.6, 1.05, 0])
        self.play(FadeIn(mid), Transform(lab, lab2), FadeOut(head), run_time=0.2 * T)
        self.wait(0.1 * T)

        # into a row: the other leaves are small
        widths = [0.85, 2.6] + [0.85] * 6
        xs = centers(widths, 0.12, 0.0)
        y = 0.4
        row = VGroup(*[rect(w, 0.6) for w in widths])
        for b, x in zip(row, xs):
            b.move_to([x, y, 0])
        row[1].set_stroke(LEAF, 2).set_fill(LEAF, 0.35)
        groups = [[] for _ in range(7)]
        order = np.argsort([p[0] for p in bg])
        for k, i in enumerate(order):
            groups[min(k * 7 // len(bg), 6)].append(bgd[i])
        others = [0, 2, 3, 4, 5, 6, 7]
        anims = [ReplacementTransform(VGroup(mid, cld, cen, c1, c2), row[1])]
        for gi, bi in enumerate(others):
            anims.append(ReplacementTransform(VGroup(*groups[gi]), row[bi]))
        self.play(*anims, FadeOut(region), FadeOut(lab), run_time=0.3 * T)
        self.purge(bgd, cld, cen, mid, c1, c2)
        cl_lab = tex("compact: small diameter", 28, LEAF).next_to(row[1], DOWN, buff=0.3)
        sm_lab = tex(r"small: lost at least $\tau$ bits of mass", 28).next_to(VGroup(*row[2:]), DOWN, buff=0.3)
        self.play(FadeIn(cl_lab), FadeIn(sm_lab), run_time=0.2 * T)

        # a compact leaf earns little credit
        self.at("c12.problem")
        T = self.left("c12.problem")
        bars = VGroup()
        for i, b in enumerate(row):
            hgt = 0.12 if i == 1 else 1.3
            bars.add(Rectangle(width=b.width - 0.2 if i != 1 else 2.2, height=hgt, stroke_width=0, fill_color=MASS, fill_opacity=0.9).next_to(b, UP, buff=0.1))
        head = tex("progress in diameter, not in mass", 34).move_to([0, 3.2, 0])
        self.play(FadeIn(head), run_time=0.15 * T)
        self.play(LaggedStart(*[GrowFromEdge(b, DOWN) for b in bars], lag_ratio=0.08), run_time=0.35 * T)
        tl = math(r"\tau \text{ per unit}", 30, MASS).next_to(bars[3], UP, buff=0.15)
        el = math(r"\tfrac18 \text{ per unit}", 30, MASS).next_to(bars[1], UP, buff=0.15)
        self.play(FadeIn(tl), FadeIn(el), run_time=0.2 * T)

        # yet the merge scans it in every round
        self.at("c12.problem2")
        T = self.left("c12.problem2")
        sweep = Rectangle(width=row.width + 0.2, height=0.8, stroke_width=0, fill_color=PRICE, fill_opacity=0.35).move_to(row)
        ml = tex("the merge scans it in every round", 30, PRICE).move_to([0, -1.9, 0])
        self.play(FadeIn(ml), run_time=0.15 * T)
        for k in range(3):
            self.play(GrowFromEdge(sweep, LEFT), run_time=0.17 * T, rate_func=linear)
            if k < 2:
                self.remove(sweep)
                sweep = sweep.copy()

        # only after the division: all compact leaves together
        self.at("c12.later")
        T = self.left("c12.later")
        full = VGroup(*[whole_piece(k, e, d) for k, e, d in FRONTIER])
        for b, x in zip(full, centers([b.width for b in full], 0.07, 0.0)):
            b.move_to([x, 0.4, 0])
        self.play(FadeOut(VGroup(bars, tl, el, ml, head, cl_lab, sm_lab, sweep)), run_time=0.15 * T)
        src = [0, 2, 3, 5, 7, 8, 9]  # small pieces of the full row, in order
        anims = [ReplacementTransform(row[1], full[1])]
        for j, bi in enumerate(others):
            anims.append(ReplacementTransform(row[bi], full[src[j]]))
        self.play(*anims, FadeIn(full[4]), FadeIn(full[6]), run_time=0.3 * T)
        done = tex(r"the division is finished", 30, DIM).move_to([0, 1.6, 0])
        frames = VGroup(*[SurroundingRectangle(full[i], color=HI, buff=0.08) for i in (1, 4, 6)])
        tog = tex("then: all compact leaves together", 30, HI).move_to([0, -0.8, 0])
        self.play(FadeIn(done), run_time=0.15 * T)
        self.play(Create(frames), FadeIn(tog), run_time=0.25 * T)
        self.hold("c12.later")
        self.play(FadeOut(VGroup(done, frames, tog)), run_time=0.3)
        self.full = full

    # -- exact parts, fat leaves, the tolerance rule -----------------------------------------------
    def ownership(self):
        full = self.full
        self.at("c12.own")
        T = self.left("c12.own")
        pieces = VGroup(*[split_piece(k, e, d) for k, e, d in FRONTIER])
        for p, x in zip(pieces, centers([p.width for p in pieces], 0.07, 0.0)):
            p.move_to([x, 2.0, 0])
        head = tex("every vertex is owned by exactly one leaf", 34).move_to([0, 3.25, 0])
        self.play(*[ReplacementTransform(full[i], pieces[i]) for i in range(len(FRONTIER))], FadeIn(head), run_time=0.25 * T)
        segs = VGroup(*[exact_seg(k, e) for k, e, _ in FRONTIER])
        x = -50 * U
        for s_ in segs:
            s_.move_to([x + s_.width / 2, 0.2, 0])
            x += s_.width
        a_lab = math("A", 40).next_to(segs, LEFT, buff=0.3)
        self.play(LaggedStart(*[TransformFromCopy(p[0], s_) for p, s_ in zip(pieces, segs)], lag_ratio=0.06), FadeIn(a_lab), run_time=0.4 * T)
        ex_lab = tex("exact part", 28, LEAF).move_to([pieces[1][0].get_x(), 1.15, 0])
        ex_ar = Arrow(ex_lab.get_top(), pieces[1][0].get_bottom(), buff=0.06, color=LEAF, stroke_width=3, max_tip_length_to_length_ratio=0.3)
        dp_lab = tex("duplicated", 28, DIM).move_to([pieces[4][1].get_x() + 0.3, 1.15, 0])
        dp_ar = Arrow(dp_lab.get_top(), pieces[4][1].get_bottom(), buff=0.06, color=DIM, stroke_width=3, max_tip_length_to_length_ratio=0.3)
        self.play(FadeIn(ex_lab), GrowArrow(ex_ar), FadeIn(dp_lab), GrowArrow(dp_ar), run_time=0.2 * T)

        # fat: owns more than half of its own mass
        self.at("c12.fat")
        T = self.left("c12.fat")
        h2 = tex("fat: owns more than half of its own mass", 34).move_to(head)
        ticks, verdicts = VGroup(), VGroup()
        for i in (1, 4, 6):
            p = pieces[i]
            xm = p.get_left()[0] + p.width / 2
            ticks.add(Line([xm, 1.7, 0], [xm, 2.3, 0], color=HI, stroke_width=4))
            fat = FRONTIER[i][0] == "F"
            verdicts.add(tex("fat" if fat else "not fat", 28, LEAF if fat else DIM).next_to(p, UP, buff=0.2))
        self.play(Transform(head, h2), FadeOut(VGroup(ex_lab, ex_ar, dp_lab, dp_ar)), run_time=0.25 * T)
        self.play(Create(ticks), run_time=0.25 * T)
        self.play(FadeIn(verdicts), *[pieces[i].animate.set_stroke(width=4) for i in (1, 6)], run_time=0.25 * T)
        head.become(h2)

        # how much of A do the fat leaves own?
        self.at("c12.rule")
        T = self.left("c12.rule")
        h3 = tex(r"the tolerance rule: how much of $A$ do the fat leaves own?", 34).move_to(head)
        self.play(Transform(head, h3), run_time=0.3 * T)
        glow = VGroup(*[SurroundingRectangle(segs[i], color=HI, buff=0.05, stroke_width=4) for i in (1, 6)])
        self.play(Create(glow), *[segs[i].animate.set_fill(opacity=0.45) for i in range(len(segs)) if FRONTIER[i][0] != "F"], run_time=0.35 * T)

        # Fig. 32: the share of the fat leaves, against one half
        self.at("c12.half")
        T = self.left("c12.half")
        W = 11.0
        y = 0.9
        small_b = rect(W * 0.45, 0.8).move_to([-5.5 + W * 0.225, y, 0])
        nf_b = rect(W * 0.08, 0.8, LEAF, LEAF, 0.15, 2).move_to([-5.5 + W * 0.49, y, 0])
        fat_b = rect(W * 0.47, 0.8, LEAF, LEAF, 0.6, 2).move_to([-5.5 + W * 0.765, y, 0])
        smalls = VGroup(*[segs[i] for i in range(len(segs)) if FRONTIER[i][0] == "s"])
        self.play(FadeOut(VGroup(pieces, ticks, verdicts, glow, a_lab)), run_time=0.15 * T)
        self.play(ReplacementTransform(smalls, small_b), ReplacementTransform(segs[4], nf_b), ReplacementTransform(VGroup(segs[1], segs[6]), fat_b), run_time=0.3 * T)
        self.purge(segs)
        half = DashedLine([0, y - 0.6, 0], [0, y + 0.6, 0], color=NEG, stroke_width=4, dash_length=0.1)
        hl = tex("half", 28, NEG).next_to(half, UP, buff=0.08)
        fl = tex(r"fat: $47\%$", 30, INK).move_to(fat_b)
        sl = tex("small leaves", 28, INK).move_to(small_b)
        h4 = tex(r"the fat leaves own at most half of $A$", 34).move_to(head)
        self.play(Create(half), FadeIn(hl), FadeIn(fl), FadeIn(sl), Transform(head, h4), run_time=0.25 * T)
        nl = tex("not fat", 28, LEAF).move_to([0.3, -0.7, 0])
        nline = Line(nl.get_top() + 0.05 * UP, nf_b.get_bottom(), color=LEAF, stroke_width=2)
        self.play(FadeIn(nl), Create(nline), run_time=0.15 * T)

        self.at("c12.small")
        T = self.left("c12.small")
        br = Brace(small_b, DOWN, buff=0.1, color=MASS)
        bl = tex(r"own credit: $\tau$ per unit", 28, MASS).next_to(br, DOWN, buff=0.1)
        self.play(GrowFromCenter(br), FadeIn(bl), Indicate(sl, color=MASS), run_time=0.5 * T)

        self.at("c12.notfat")
        T = self.left("c12.notfat")
        nl2 = tex(r"not fat: mostly duplicates,\\ paid for by the skins", 28, SKIN).move_to([0.9, -1.45, 0])
        nline2 = Line(nl2.get_top() + 0.05 * UP, nf_b.get_bottom(), color=SKIN, stroke_width=2)
        self.play(ReplacementTransform(nl, nl2), ReplacementTransform(nline, nline2), Indicate(nf_b, color=SKIN), run_time=0.4 * T)

        self.at("c12.accept")
        T = self.left("c12.accept")
        acc = tex(r"accepted", 40, LEAF).move_to([4.0, -0.5, 0])
        chk = VMobject(color=LEAF, stroke_width=8).set_points_as_corners([LEFT * 0.25, DOWN * 0.22 + LEFT * 0.05, RIGHT * 0.35 + UP * 0.3]).next_to(acc, LEFT, buff=0.2)
        self.play(FadeIn(acc, scale=0.8), Create(chk), run_time=0.6 * T)

        # the second alternative: tiny fat leaves
        self.at("c12.tiny")
        T = self.left("c12.tiny")
        rule = math(r"\text{accept if}\quad 2\,M_{\text{fat}} \le \mathrm{mass}(A) \quad\text{or}\quad \tau\,M_{\text{fat}} \le M", 38).move_to(head)
        self.play(ReplacementTransform(head, rule), run_time=0.25 * T)
        alt = SurroundingRectangle(rule[0][-7:], color=HI, buff=0.08)
        self.play(Create(alt), run_time=0.15 * T)
        mbar = Rectangle(width=W, height=0.4, stroke_color=DIM, stroke_width=2, fill_opacity=0).move_to([0, -2.85, 0])
        sliver = rect(W * 0.1, 0.4, LEAF, LEAF, 0.6, 2).align_to(mbar, LEFT).move_to([mbar.get_left()[0] + W * 0.05, -2.85, 0])
        tick = DashedLine([-5.5 + W / 4, -3.15, 0], [-5.5 + W / 4, -2.55, 0], color=HI, stroke_width=3, dash_length=0.06)
        ml = math(r"M \text{: the whole call}", 28, DIM).next_to(mbar, UP, buff=0.12).align_to(mbar, RIGHT)
        tl = math(r"M/\tau", 28, HI).next_to(tick, UP, buff=0.08)
        self.play(FadeIn(mbar), FadeIn(ml), run_time=0.2 * T)
        self.play(FadeIn(sliver), Create(tick), FadeIn(tl), run_time=0.2 * T)

        # what the merge needs
        self.at("c12.lemma")
        T = self.left("c12.lemma")
        self.play(FadeOut(VGroup(br, bl, nl2, nline2, acc, chk, mbar, sliver, tick, ml, tl, alt)), run_time=0.1 * T)
        lem = math(r"\tau \cdot \mathrm{mass}(A) \;\le\; 4\cdot \mathrm{credit}(\text{leaves}) \;+\; M", 44).move_to([0, -0.7, 0])
        self.play(Write(lem), run_time=0.3 * T)
        need = tex(r"so the merge on $A$ costs $L/(b\tau)$ per credit", 34, PRICE).move_to([0, -2.1, 0])
        self.play(FadeIn(need, shift=0.15 * UP), run_time=0.2 * T)
        self.hold("c12.lemma")
        self.play(FadeOut(VGroup(lem, need, rule, half, hl, sl, nf_b, small_b)), run_time=0.4)
        self.fat_b, self.fl = fat_b, fl

    # -- Carve: wide cuts from whole leaves --------------------------------------------------------
    def carve(self):
        W, y = 11.0, 0.9
        fat_b, fl = self.fat_b, self.fl
        self.at("c12.else")
        T = self.left("c12.else")
        rest = rect(W * 0.4, 0.8).move_to([-5.5 + W * 0.2, y, 0])
        fat2 = rect(W * 0.6, 0.8, LEAF, LEAF, 0.6, 2).move_to([-5.5 + W * 0.7, y, 0])
        half = DashedLine([0, y - 0.6, 0], [0, y + 0.6, 0], color=NEG, stroke_width=4, dash_length=0.1)
        hl = tex("half", 28, NEG).next_to(half, UP, buff=0.08)
        rl = tex("the rest", 28).move_to(rest)
        fl2 = tex(r"fat: $60\%$", 30).move_to(fat2)
        q = tex("and if the fat leaves own more than half?", 34).move_to([0, 3.2, 0])
        self.play(FadeIn(rest), ReplacementTransform(fat_b, fat2), ReplacementTransform(fl, fl2), FadeIn(rl), FadeIn(q), run_time=0.45 * T)
        self.play(Create(half), FadeIn(hl), run_time=0.3 * T)

        self.at("c12.start")
        T = self.left("c12.start")
        carve = tex(r"\textbf{Carve}", 48, PEEL).move_to([0, -0.9, 0])
        sub = tex("start a ball at each fat leaf", 30).next_to(carve, DOWN, buff=0.3)
        self.play(FadeIn(carve, scale=0.8), run_time=0.3 * T)
        self.play(FadeIn(sub), run_time=0.25 * T)
        self.hold("c12.start")
        self.clear()

        # a ball grown from the whole leaf
        self.at("c12.whole")
        T = self.left("c12.whole")
        pv = np.array([-3.4, -0.3, 0])
        pl = np.array([3.2, -0.3, 0])
        v = Dot(pv, radius=0.09, color=INK)
        leaf = Ellipse(width=2.4, height=1.1, stroke_color=LEAF, stroke_width=3, fill_color=LEAF, fill_opacity=0.35).move_to(pl)
        t1 = tex("from one vertex", 32, DIM).move_to([pv[0], 2.3, 0])
        t2 = tex("from the whole leaf", 32, LEAF).move_to([pl[0], 2.3, 0])
        self.play(FadeIn(v), FadeIn(t1), FadeIn(leaf), FadeIn(t2), run_time=0.3 * T)
        lring = lambda r: Circle(radius=r, color=CORE, stroke_width=2).move_to(pv)
        ering = lambda d: Ellipse(width=2.4 + 2 * d, height=1.1 + 2 * d, color=CORE, stroke_width=2).move_to(pl)
        self.play(Create(lring(0.2)), Create(ering(0.35)), run_time=0.3 * T)

        self.at("c12.big")
        T = self.left("c12.big")
        many = VGroup(*[lring(0.2 + 0.18 * k) for k in range(1, 10)])
        few = VGroup(ering(0.7))
        self.play(LaggedStart(*[Create(r) for r in many], lag_ratio=0.3), Create(few[0]), run_time=0.5 * T)
        ml = tex("many blocks", 30, NEG).move_to([pv[0], -2.6, 0])
        fl_ = tex("few blocks", 30, LEAF).move_to([pl[0], -2.6, 0])
        self.play(FadeIn(ml), FadeIn(fl_), run_time=0.25 * T)

        # a wide cut: core containing the leaf, pad becomes a child
        self.at("c12.wide")
        T = self.left("c12.wide")
        s = 1.35
        o = np.array([-0.6, -0.25, 0])
        E = lambda a, b: Ellipse(width=2 * a * s, height=2 * b * s).move_to(o)
        peel = E(2.0, 1.32).set_stroke(width=0).set_fill(OUTER, 0.9)
        core = E(1.14, 0.62).set_stroke(width=0).set_fill(CORE_FILL, 1)
        skin = Difference(E(1.62, 1.03), E(1.55, 0.97), stroke_width=0, fill_color=SKIN, fill_opacity=1)
        cut = E(1.55, 0.97).set_stroke(INK, 5).set_fill(opacity=0).set_z_index(3)
        skin.set_z_index(2)
        newleaf = Ellipse(width=2 * 0.9 * s, height=2 * 0.4 * s, stroke_color=LEAF, stroke_width=3, fill_color=LEAF, fill_opacity=0.5).move_to(o)
        self.play(FadeOut(Group(*[m for m in self.mobjects if m is not leaf and not isinstance(m, ValueTracker)])), ReplacementTransform(leaf, newleaf), run_time=0.15 * T)
        newleaf.set_z_index(1)
        core.set_z_index(0.5)
        self.play(FadeIn(peel), FadeIn(core), run_time=0.15 * T)
        self.play(Create(cut), FadeIn(skin), run_time=0.15 * T)
        lp = tex("wide peel", 30, OUTER).move_to([4.3, 1.6, 0])
        lc = tex("the cut", 30).move_to([4.3, 0.55, 0])
        lk = tex(r"core: everything inside,\\ the leaf included", 28, CORE).move_to([4.3, -0.7, 0])
        ap = Arrow(lp.get_left(), o + np.array([1.85 * s, 0.55 * s, 0]), buff=0.1, color=OUTER, stroke_width=3)
        ac = Arrow(lc.get_left(), o + np.array([1.5 * s, 0.25 * s, 0]), buff=0.1, color=INK, stroke_width=3)
        ak = Arrow(lk.get_left(), o + np.array([1.0 * s, -0.25 * s, 0]), buff=0.1, color=CORE, stroke_width=3)
        self.play(FadeIn(lp), GrowArrow(ap), FadeIn(lc), GrowArrow(ac), FadeIn(lk), GrowArrow(ak), run_time=0.2 * T)
        pad = VGroup(E(1.62, 1.03).set_stroke(SKIN, 3).set_fill(CORE_FILL, 1), newleaf.copy())
        child = tex("the pad: a child of the call", 30, SKIN).move_to([4.0, -2.6, 0])
        self.play(pad.animate.scale(0.35).move_to([0.9, -2.6, 0]), FadeIn(child), run_time=0.25 * T)

        # together more than a quarter
        self.at("c12.quarter")
        T = self.left("c12.quarter")
        self.play(FadeOut(Group(*[m for m in self.mobjects if not isinstance(m, ValueTracker)])), run_time=0.1 * T)
        y = 1.3
        bar = VGroup(rect(W * 0.4, 0.7).move_to([-5.5 + W * 0.2, y, 0]), rect(W * 0.6, 0.7, LEAF, LEAF, 0.6, 2).move_to([-5.5 + W * 0.7, y, 0]))
        fbr = Brace(bar[1], UP, buff=0.1, color=LEAF)
        fat60 = tex(r"fat: $60\%$", 28, LEAF).next_to(fbr, UP, buff=0.1)
        al = math("A", 40).next_to(bar, LEFT, buff=0.25)
        self.play(FadeIn(bar), GrowFromCenter(fbr), FadeIn(fat60), FadeIn(al), run_time=0.15 * T)
        cut_part = rect(W * 0.3, 0.7, PEEL, PEEL_SOFT, 0.9, 2).move_to([-5.5 + W * 0.85, y, 0])
        cl = tex(r"removed by wide cuts: at least half of it, $30\% > \tfrac14$", 28, PEEL).next_to(bar, DOWN, buff=0.25).align_to(bar, RIGHT)
        self.play(FadeIn(cut_part), FadeIn(cl), run_time=0.25 * T)
        left = VGroup(rect(W * 0.4, 0.7).move_to([-5.5 + W * 0.2, y - 2.0, 0]), rect(W * 0.3, 0.7, LEAF, LEAF, 0.6, 2).move_to([-5.5 + W * 0.55, y - 2.0, 0]))
        again = tex("divide again on what is left", 30).next_to(left, DOWN, buff=0.35).align_to(left, LEFT)
        self.play(TransformFromCopy(VGroup(bar[0], bar[1]), left), run_time=0.25 * T)
        self.play(FadeIn(again), run_time=0.15 * T)
        self.hold("c12.quarter")
        self.clear()

    # -- Fig. 34: a geometric series of divisions --------------------------------------------
    def series(self):
        self.at("c12.geom")
        T = self.left("c12.geom")
        x0, W0 = -6.0, 10.0
        labels = ["1", r"\tfrac34", r"\tfrac{9}{16}", r"\tfrac{27}{64}", r"\tfrac{81}{256}"]
        bars = VGroup()
        for k in range(5):
            w = W0 * 0.75**k
            y = 2.5 - 0.72 * k
            keep = 0.75 * w
            body = Rectangle(width=keep, height=0.45, stroke_color=CORE, stroke_width=1.5, fill_color=CORE_FILL, fill_opacity=1).move_to([x0 + keep / 2, y, 0])
            cut = Rectangle(width=w - keep, height=0.45, stroke_color=PEEL, stroke_width=1.5, fill_color=PEEL_SOFT, fill_opacity=0.9).move_to([x0 + keep + (w - keep) / 2, y, 0])
            lab = math(labels[k], 30, INK).next_to(cut, RIGHT, buff=0.2)
            bars.add(VGroup(body, cut, lab))
        head = tex(r"the mass divided by each attempt, in units of $M$", 30, DIM).move_to([0, 3.35, 0])
        self.play(FadeIn(head), run_time=0.1 * T)
        self.play(LaggedStart(*[FadeIn(b, shift=0.1 * DOWN) for b in bars], lag_ratio=0.35), run_time=0.4 * T)
        rem = VGroup(Rectangle(width=0.3, height=0.2, stroke_color=PEEL, stroke_width=1.5, fill_color=PEEL_SOFT, fill_opacity=0.9), tex("removed by wide cuts", 26, DIM)).arrange(RIGHT, buff=0.15).move_to([4.6, 1.75, 0])
        dots = math(r"\vdots", 34, DIM).move_to([x0 + 1.0, -1.25, 0])
        self.play(FadeIn(rem), FadeIn(dots), run_time=0.1 * T)
        geo = math(r"1 + \tfrac34 + \left(\tfrac34\right)^2 + \cdots = 4", 40).move_to([3.4, 0.0, 0])
        tot = tex(r"all divisions of a call: at most $4M$", 30, HI).next_to(geo, DOWN, buff=0.35)
        self.play(Write(geo), run_time=0.2 * T)
        self.play(FadeIn(tot), run_time=0.12 * T)

        self.at("c12.attempts")
        T = self.left("c12.attempts")
        xl = x0 + W0 / 8
        line = DashedLine([xl, 2.95, 0], [xl, -1.75, 0], color=NEG, stroke_width=3, dash_length=0.1)
        ll = math(r"M/\tau", 30, NEG).next_to(line, DOWN, buff=0.1)
        self.play(Create(line), FadeIn(ll), run_time=0.3 * T)
        fin = tex(r"after at most $3\log\tau$ batches, the rule accepts", 32).move_to([0, -2.85, 0])
        self.play(FadeIn(fin, shift=0.1 * UP), run_time=0.3 * T)
        self.hold("c12.attempts")
        self.clear(0.6)
