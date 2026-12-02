# A true signed scalar attachment with six actual nonlinear-G rows

This extends the [exact scalar five](../dirk14-diffuse-d2-nonlinear-g-seven-scalar-five/README.md), keeping its actual nonlinear height polynomial, but **changing** the signed amplitude and the scalar rule. It gives six genuine chronological reverse rows on a fourteen-site signed real scalar rule. It does not construct the remaining rows, their forward restorations, or an ordinary order-fourteen method.

## The actual sixth compatibility equation

Write \(Y=X/\eta\), and use the exact \(g(Y)=Y m(\eta Y)/(6m(\eta))\), the four established proper head clocks and their existing five actual rows. Set \(F_5=\prod_{i=0}^4 (Y-Y_i)\), including the initial origin. The genuine scalar action polynomials for the five inputs \(Y^j\), \(0\le j\le4\), are
\[
              T_j(Y)=Y^{j+1}/(j+1)+g(Y)P_j(Y).
\]
The two established action ratios for \(g,Yg\) are \(H,S\) of degrees at most one and two. Put \(C(f)=\sum_{j=0}^4 [Y^j]f\,T_j\). Monic division gives \(g=F_5 q_0+r_0\) and \(Yg=F_5 q_1+r_1\), with \(\deg r_i<5\), and put
\[
 A_0=gH-C(r_0),\qquad A_1=gS-C(r_1).
\]
At every earlier actual clock, \(F_5\) evaluates to the zero vector on that row's donor prefix. The two original marked reads give \(A_0(Y_i)=A_1(Y_i)=0\) there. Their marked compatibility polynomial \(K=q_0 A_1-q_1 A_0\) is therefore divisible by \(F_5\) exactly. This is an ordinary polynomial division, not an evaluation on the old-only anchor or on any off-tableau pole.

The outward replay brackets a simple zero \(t\in(1.39402,1.39404)\) of \(K/F_5\). The sites remain distinct and \(q_0(t)\in(-2.11,-2.08)\). The true new unknown \(A F_5\) is fixed by its first marked equation as \(A_0(t)/q_0(t)\). Equivalently, the unknown scalar read on \(Y^5\) is
\[
               T_5(t)=A_0(t)/q_0(t)-C(F_5)(t).
\]
The second original marked equation follows from \(K(t)=0\), including its true diagonal term. The actual sixth row is the unique six-site Vandermonde row for these scalar reads. On the five proper sites the true fifth-defect ratios determine \(P_5\in P_4\); \(g\) is nonzero at all five. At the origin both sides vanish. The third marked output on \(Y^2g\) has its genuine degree-at-most-four ratio by five proper evaluations, not a claim about a future row.

## Reconstruction on a new live scalar rule

The sixth physical clock is \(x_6=\eta t\). Keeping the five fixed proper factors \(H_5\) (the old copy and the four earlier physical clocks), reconstruct the actual cofactor amplitude from the established remainder inverse \(e\):
\[
                  \Theta=-m(x_6)/e(x_6).
\]
The exact \(e(x_6)\) division is live and \(\Theta\in(-4.76,-4.73)\cdot10^{-15}\). The new proper hull \(H_5(m+\Theta e)\) has six simple real roots in its last factor, one exactly \(x_6\), and all fourteen original scalar sites have separation greater than \(0.018\). The original true cardinal weights are signed and individually nonzero. We retain, on the new rule, every original moment through degree thirteen and the exact higher scalar defect \(+\beta\|J_5\|^2>0\); the proof of that formula in the predecessor is independent of \(\Theta\).

For each of the six rows, the code assembles the original raw coefficients \(\eta w_i A_{ij}/w_j\) with these individually live weights. It then checks all 36 original scalar comparisons and the three full six-component original marked vectors on this raw triangle. The stronger nonlinear level guard persists. The previous old bank and its 72 component/200 rooted comparisons remain unchanged; the eligible new divisors for its eventual restore are separately checked at the moved physical sites. This does not assemble that restore or pay its extra old high-grade conditions.

Requires Python 3, SymPy, python-flint, and the exact scalar-five predecessor and transitive pinned source inputs.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
