# The first-ghost fifteen-live fixed-Legendre prefix

**Scoped necessary conditions.** In the original real ordinary width-twenty \(C(2)\) order-fourteen nonterminal \((e_6,e_7,e_{11})=(13,15,19)\) window, take precisely the remaining fifteen-live-label chart of the [census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md) with five literal joint-zero ghosts, no weighted cleans, singleton dirties, and the literal first row a ghost at clock zero. Let \(K_0\) be the other four genuine pure ghost axes; \(f_4=2,f_5=3\) with \(F_5\subset K_0\), and \(F_6=K_0+h\mathcal P_1,F_7=K_0+h\mathcal P_2\). The true dirty head is proportional to \(L_7/D\), where \(L_7\) is shifted Legendre and \(\deg D\le2\), \(D\) is nonzero at every actual dirty clock, and \(\gcd(D,L_7)=1\).

The physical first five proper exterior debuts have no extra retained rows between them. The first four heads are live, the fourth diagonal nonzero, and the fifth diagonal zero. If the fifth head is zero, its absolute clock is one of the seven fixed roots of \(L_7\), its first-four normalized hull is uniquely determined by that root, and the actual denominator must have degree exactly two. If the fifth head is live, the first-four normalized hull is uniquely determined by two real parameters \(d_*,\sigma\); those parameters obey a degree-seven explicit moment equation and nonvanishing guards. This is a finite algebraic reduction of the dead-fifth branch and a parameter reduction of the live-fifth branch, **not their exclusions**.

## 1. The first-five chronology is genuine and uninterrupted

The four-literal-mask principal array omits the other four ghosts \(K_0\), but retains the literal first ghost origin. It satisfies the actual degree-six scalar and head laws and the one-cut degree-five affine law in the [generic dead-fourth theorem](../dirk14-four-mask-one-cut-dead-fourth-exclusion/README.md), which therefore gives nonzero first four proper heads and forbids any repeat before the fourth. The fifteen original dirty labels are all distinct, so the sole possible extra row between fourth and fifth proper debuts is a dirty at numerical zero, different from the literal first ghost. Its head is nonzero, since \(L_7(0)=-1\) and its denominator is live.

The exclusion of an inserted numerical origin in §2 of the [old no-interposition proof](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md#2-an-inserted-numerical-origin-would-give-an-incompatible-recurrence) uses only the first-four live distinct proper heads, actual lower triangular prefix, quadratic degree-six scalar/head bands and real nonzero clock conditions. It uses the actual extra-zero tap and diagonal, then the four-node recurrence, but **no fixed numerator** from its former marked chart. All those assumptions hold here, so no such later zero can intervene before the fifth. We do not use that earlier proof's separate proper-repeat argument (which does use the Lobatto numerator); proper repeats do not exist in this particular singleton chart.

The [generic explicit-fourth stop](../dirk14-width-twenty-marked-c2-live-explicit-fourth-direct-stop/README.md) now applies on the uninterrupted first-five prefix: it requires only the true quadratic scalar/head laws, literal origin of zero head, five distinct nonzero proper debuts and first four heads live. In particular it does not require a live fifth. It excludes an explicit fourth. The one-cut commutator argument then makes the actual fifth explicit, as in the generic dead-fourth proof: on \(XV_3\mathcal P_1\) the kernel of the cut must vanish at the implicit fourth, so \(XV_4\) passes and its quadratic commutator forces the fifth diagonal to zero. No lower-degree scalar cut is assumed on an input whose actual mask evaluation has not paid it.

## 2. A dead fifth gives an explicit finite Legendre mesh

Write
\[
          L_7(X)=3432X^7-12012X^6+16632X^5-11550X^4+
                            4200X^3-756X^2+56X-1.
\]
If the fifth head is zero, its absolute proper clock \(r\) is a root of \(L_7\) (no denominator pole), so \(0<r<1\). Normalize the first four proper clocks by \(t_i=c_i/r\) and the array by \(1/r\); the fifth is at one. These are four distinct nonzero real clocks different from one.

The generic part of the [dead-fifth hypergeometric argument](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md#1-the-first-four-and-the-dead-fifth-would-force-ordinary-tdt-moments) gives that the normalized four-node sum with weights proportional to \(t_i/(h_i U'(t_i))\), where \(U\) is their monic quartic hull, has moments \(2/(j+2)\) through degree six. Its derivation uses only the actual scalar and head laws, the uninterrupted prefix and dead fifth, not its former Lobatto numerator. In particular the fourth scaled diagonal is \(1-t_4\). We use only §1 of that cited proof, not the later numerator-dependent contradiction.

These are the moments of the positive density \(2t\,dt\); hence \(U\) is orthogonal to \(\mathcal P_2\) for \(t\,dt\) on \([0,1]\). Writing its cubic coefficient \(a\), the three linear orthogonality equations give
\[
 U(X)=X^4+aX^3-\frac{120a+150}{70}X^2
               +\frac{60a+100}{70}X-\frac{8a+15}{70}.
\tag{1}
\]
The actual four-node quadrature weights for \(x\,dx\), namely half of the normalized sum's weights, are \(N(t_i)/U'(t_i)\), where
\[
 N(X)\coloneqq\int_0^1 x\,\frac{U(x)-U(X)}{x-X}\,dx
       =\frac{210X^3+(210a+140)X^2-(220a+345)X+45a+84}{420}.
\tag{2}
\]
They are nonzero by their squared-cardinal integrals of degree six against this positive density. Hence after a common nonzero head rescaling,
\[
                               h_i=\frac{t_i}{N(t_i)} .
\tag{3}
\]
The normalization can be absorbed into the denominator of the fixed-head relation; its degree is unchanged. By \(h_i D(rt_i)=L_7(rt_i)\) up to this harmless scale, the degree-at-most-two polynomial representing the rescaled denominator at the four actual donor nodes must be
\[
                      \mathcal D(X)=
                 \operatorname{rem}_U\left(\frac{N(X)L_7(rX)}{X}\right).
\tag{4}
\]
Here division means multiplication by the inverse of \(X\bmod U\), legitimate since \(U(0)\ne0\) (all four proper clocks nonzero). There is no division by the fifth head.

The exact cubic coefficient of (4), reducing the numerator with \(L_7(r)=0\), is
\[
 [X^3]\mathcal D=
 -\frac{(a+15/8)P(r)-1/2}{4(16a+30)},\qquad
 P(r)=13728r^6-44352r^5+55440r^4-33600r^3+10080r^2-1344r+52.
\tag{5}
\]
The denominator guard is just \(U(0)\ne0\), since \(16a+30=-140U(0)\). Thus the required zero cubic coefficient forces \(P(r)\ne0\) and the unique shape
\[
                           a=-\frac{15}{8}+\frac{1}{2P(r)}.
\tag{6}
\]

The remaining quadratic coefficient in (4) is nonzero at every algebraic choice of \(r\). As a compact exact proof, use the two split primes 643 and 673. At each prime the degree-seven \(L_7\) has seven distinct roots. Every \(P(r)\) and \(U(0)\) at (6) is a unit there. The exact reduced quadratic coefficients for these roles are:

| prime | roots of \(L_7\) in increasing residue order | coefficients of \(X^2\) in (4) |
|---|---|---|
| 643 | 69, 101, 265, 322, 379, 543, 575 | 263, 288, 357, 80, 578, 248, 92 |
| 673 | 122, 129, 309, 337, 365, 545, 552 | 261, 354, 557, 158, 613, 202, 132 |

These are computed by the actual monic polynomial remainder (4), with inverse of \(X\) checked, not by reducing an arbitrary real unknown. The transfer is legitimate because \(r\) is an actual root of an integer polynomial whose leading coefficient is a unit at either prime; choose any place over that prime in \(\mathbb Q(r)\). Its residue is one of the enumerated roots. Formula (6) is integral there since \(P(r)\) is a unit, and all denominators in (1)--(4) are units at the same place. Thus the characteristic-zero quadratic coefficient cannot be zero. Consequently the actual denominator has degree **two** in this dead-fifth branch. This excludes both constant and affine denominator possibilities, and reduces the normalized hull to at most seven algebraic quartics from (1), (6), rather than a free real quartic coefficient. The physical order of the four roots and the rest of the tableau have not been solved.

## 3. A live fifth has a uniquely determined quartic shape

Suppose instead the fifth head is live. Normalize by its absolute clock \(d_*\ne0\), with \(t_5=1\). The generic resonance calculation in §1 of the [explicit-fifth proof](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md#1-an-explicit-fifth-forces-the-resonance-directly) uses only the uninterrupted first-five live heads and explicit fifth and gives the two recurrence parameters. The finite moment/Rolle argument of §§1--2 of the [late silent analysis](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-late-exclusion/README.md) rules out the positive integer exceptional values, independently of the later numerator specialization. Thus there is a real parameter \(\sigma\notin\{-1,0,1,\ldots,7\}\) with normalized four-node moments
\[
                   m_j=(2)_j/(2-\sigma)_j,\quad 0\le j\le6,
\]
and actual five-node sum \(\mathcal M\) satisfying
\[
                   \mathcal M(X^j)=n_j=(2)_j/(1-\sigma)_j,
                                         \quad 0\le j\le7 .
\tag{7}
\]
Here \((a)_j\) is the rising factorial, including \((a)_0=1\). The last fifth moment is paid by the exact relation between the four and five barycentric sums, as in that proof (not an additional seventh-degree stage primitive). The four and five actual normalization denominators are nonzero by the same Vandermonde/recurrence argument. The former proofs' numerator-specific contradictions are not being transferred.

The four-node hull \(U=X^4+aX^3+bX^2+cX+g\) has the three moment orthogonality equations through \(\mathcal P_2\). Direct algebra for (7)'s four-node moments yields, with \(l=(\sigma-7)a\),
\[
 \begin{split}
 b&=\frac{12(l-10)}{(\sigma-7)(\sigma-6)},\\
 c&=\frac{12(3l-40)}{(\sigma-7)(\sigma-6)(\sigma-5)},\\
 g&=\frac{24(l-15)}{(\sigma-7)(\sigma-6)(\sigma-5)(\sigma-4)} .
 \end{split}
\tag{8}
\]
There is no positive-density premise for this formula. Its \(3\)-by-\(3\) moment matrix on degrees zero through two has determinant \(24\sigma^2(\sigma-1)/((\sigma-5)(\sigma-4)^2(\sigma-3)^3(\sigma-2)^3)\), nonzero by the earned guards. Also \(g\ne0\) because the actual four proper nodes are nonzero.

Write \(V=(X-1)U=\sum_{j=0}^5 v_jX^j\), so \(v_0\ne0\). The actual five-node weights in \(\mathcal M\) are proportional to \(t_i/(h_i V'(t_i))\). Multiplying them by either \(L_7(d_*t_i)\) or \(L_7(d_*t_i)/t_i\) gives weights proportional to \(t_i D(d_*t_i)/V'(t_i)\) or \(D(d_*t_i)/V'(t_i)\), respectively. Both sums vanish by barycentric interpolation at five nodes because the numerator degrees are at most three. Hence
\[
                \mathcal M(L_7(d_*X))=0,\qquad
                \mathcal M(L_7(d_*X)/X)=0 .
\tag{9}
\]
The first uses the paid degree-seven moment (7); the second is a genuine negative moment because \(L_7(0)=-1\). It does not assume a polynomial of degree greater than seven. All five proper nodes are nonzero, so their exact hull identity gives
\[
 \mathcal M(X^{-1})=-\frac{\sum_{j=1}^5v_j n_{j-1}}{v_0}
   =-\frac{\sigma(3a\sigma^2-34a\sigma+91a-44\sigma+196)}
               {4(\sigma-3)(a\sigma-7a-15)},
\tag{10}
\]
where (8) was used for the second equality. The denominator is nonzero by the actual \(U(0)\) guard and \(\sigma\ne3,4,5,6,7\).

Let \(H_j=[X^j]L_7\) and put \(F(d_*,\sigma)=\sum_{j=1}^7 H_j d_*^j n_{j-1}\). Since \(H_0=-1\), the second identity (9) requires \(\mathcal M(X^{-1})=F\). Substitute (10). The resulting linear equation in \(a\) has nonzero coefficient: if \(4(\sigma-3)F+\sigma(3\sigma-13)=0\), its constant term would be \(\sigma(\sigma+1)\ne0\). Thus the unique permitted quartic shape is
\[
       a=\frac{60(\sigma-3)F+\sigma(44\sigma-196)}
                    {(\sigma-7)\big(4(\sigma-3)F+\sigma(3\sigma-13)\big)}.
\tag{11}
\]
The remaining first identity of (9) is the explicit degree-seven equation
\[
                         \sum_{j=0}^7 H_j d_*^j
                                      \frac{(2)_j}{(1-\sigma)_j}=0.
\tag{12}
\]
Equations (8), (11), and (12) reduce the actual live-fifth prefix to parameters \(d_*,\sigma\) on this algebraic equation, with the earned guards, distinct real roots, and their physical ordering. No claim is made that they have no such roots or that a root lifts to an actual tableau. Higher-stage causality and the original ghost data still have to be used.

## Replay

The shared verifier pins the genuine first-five recurrence and real exceptional-parameter arguments, the new generic dead-fourth exclusion and the first-ghost fixed numerator. The compact independent exact replay verifies (1)--(6), both split-prime tables with all unit guards, and rational coefficient formulas (8), (10), (11). The live fifth uses the actual negative moment identity on the finite hull. These are scoped necessary conditions, not a native Lean completion or a new unconditional stage floor.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
