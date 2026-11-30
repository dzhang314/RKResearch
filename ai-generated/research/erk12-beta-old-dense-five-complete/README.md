# All real seven-stage ordinary-six heads have a nonzero dense-five midpoint obstruction

A real strict seven-stage Runge–Kutta method with true ordinary order six, augmented by its honest endpoint as an eighth physical source, **never has dense B5**. This includes repeated or zero original abscissae and signed or zero ordinary output weights. More precisely, the only truthful through-five target clocks are the origin, the old interval endpoint, and the midpoint; all three are attainable as actual row functionals on the eight sources. This is an old-head result, **not** a lower bound on the full real ERK12 stage count.

The companion erk12-beta-old-dense-five-lock proves the universal midpoint primitive relation given nonzero deficiency, and eliminates the distinct raw-clock escape. The companion erk12-beta-old-dense-five-repeat-pruning removes the large repeated/zero strata. The companion erk12-beta-old-dense-five-rank-two-label eliminates all defect ranks at most two and all cases with two or more distinct quadratic-defect labels (combining its new closure and the earlier pruning). The present packet eliminates the **last** case: defect rank three and a single quadratic-defect label. In consequence there is no rank-saving real old7 dense-five head of this kind. A new width-twenty ERK12 construction has to change a different premise.

Normalize the old interval scale to one. Write \(\Phi_\tau\) for normalized original profiles and \(U_\tau=|\tau|A\Phi_\tau\). The genuine through-five defect span is
\[
 D=\operatorname{span}\{\Phi_\tau-C^{|\tau|-1}:|\tau|\le5\}.
\]
Here we work on the seven original stages, dropping the honest appended coordinate, on which every defect is zero. Dense B5 of rank \(r=3\) after the append means full rank eight there and full original V5 rank seven. Therefore
\[
 bA=b(1-C)
\]
as a physical row, from true ordinary six on every through-five tree (unary versus leaf extension). In particular any nonzero last physical weight \(b_7\) implies \(c_7=1\), and appending the faithful endpoint never adds a new scalar label (the last active weight has clock 1). A literal duplicate raw row would contradict full original rank. Dense B5 requires at least five distinct scalar sites with the appended endpoint, hence already at least five on the original stage clocks.

The actual order-six reads pay \(bD=bCD=0\). Let
\[
 \delta=U_2-C^2,\qquad
 v=U_{3,\rm chain}-C^3,\qquad w=U_{3,\rm bush}-C^3 .
\]
They pay \(bC^jv=bC^jw=0\) through \(j=2\), \(bC^j\delta=0\) through \(j=3\), \(b\delta^2=0\), and \(b\delta v=0\). The last identity follows from the actual size-six root with children of sizes 2 and 3, subtracting its pure profile and the single-defect terms. All through-four stage defects are in \(D\), as are \(v,Cv,w,Cw,\delta^2\). There is exactly one clock \(a\) at which any \(\delta\ne0\); let \(S\) be the subset of raw rows at this clock with nonzero quadratic defect. Raw 2 has \(a\ne0\) (otherwise it duplicates origin), and \(\delta_2=-a^2\) there. Lower-case \(x,y,z\) used in each calculation are actual specified later raw clocks, not interpolation parameters.

[ClockInvariant.md](ClockInvariant.md) gives the decisive general \(C\)-invariant obstruction. [OneLabel.md](OneLabel.md) treats the one-label square-independent and square-dependent cases. All roots and read equations used there are original, not assumed simplifying conditions.

## Replay

    python3 -B check.py
    sha256sum -c MANIFEST.sha256

No Lean build is required. The exact algebra checker reproduces the local identities; the companion proofs and the two mathematical documents establish the whole case split.
