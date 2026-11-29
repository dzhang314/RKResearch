# No real Gauss contact at physical 2, 3, 9 or 10 on the mixed star front

In the ten-stage strict SDIRK8 quadratic-reverse, genuinely mixed-quintic, actual silent-eighth **star** front, none of the calibrated clocks \(c_2,c_3,c_9,c_{10}\) can be any of the four shifted Gauss nodes (roots of \(\ell_4\)). This does **not** require coprimality or preselect the physical sixth or seventh. Four physically labeled real branches, each with four genuine real clock choices, are excluded. The proof actually works over every characteristic-zero field admitting the indicated coefficients. An arbitrary non-Gauss star, the arithmetic front, and the global real ten-stage existence question are **not** excluded. The unrestricted real interval is still **10–11**.

The precise hypotheses are: physical first is the only quadratic-defective stage and is ordinarily/reversely silent, the nine later clocks are distinct, and eighth alone among them is ordinarily silent but reverse-live. The true quadratic \(T\) and mixed \(S=(X-\rho)\ell_4+\eta\ell_3\), \(\eta\ne0\), are normalized in the [paid three-head pencil](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#physical-three-head-pencil-and-linear-terminal-derivative). The [fourth](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md) and [star fifth](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-noncubic-fifth-hole/README.md) have nonzero physical amplitudes; the [existing cubic-star coverage](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-regular/CUBIC-STAR-EXACT-COVERAGE.md) closes the full cubic fifth even without a Gauss condition. Treat the remaining noncubic fifth, with \(g=\gamma\ne0\), \(A=2+2t,B=2-2t,2t^2=1\), \(a=gA=c_2,b=gB=c_3,q=gs=c_4,y=(3s-1)/2,q_5=gy=c_5\). The [true rear](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) gives \(x=c_{10}=1-g,c=c_9=x-gu,k=1+2u-u^2\ne0\), with \(u^3-4u^2-u+2=0\). Let \(K=\mathbb Q(t,u)\).

## These are real branches, not just possible finite residues

With \(G(X)=70\ell_4(X)=70X^4-140X^3+90X^2-20X+1\), the rational endpoint signs isolate one root in each of
\[
 (69,70)/1000,\quad(330,331)/1000,\quad(669,670)/1000,\quad(930,931)/1000.
\]
These four disjoint sign changes account for all four roots. Likewise the three real gap roots lie in \((-762,-761)/1000,(636,637)/1000,(4124,4125)/1000\). Thus \(A,B,1+u\) are positive for either real front orientation and all three real gap embeddings. A contact at a root \(\alpha\) fixes a genuine positive algebraic diagonal, respectively
\[
  g=\alpha/A,\qquad \alpha/B,\qquad (1-\alpha)/(1+u),\qquad 1-\alpha.
\]
No part of the proof supposes that the intermediate clocks are numerically ordered or that the ordinary weights are positive. The modular checks below transfer original algebraic necessary equations; they do not stand in for these real-root signs.

## Exact fifth row, exact minors and legal source divisions

Use rows \(0,1,2,3\) of the [three-head and signed terminal pencil](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md): the first two are the true terminal ratios, the third the signed ordinary cofactor, and the fourth the signed derivative at the terminal pair. Write \(H=H_4(s)=h_4\), \(\Delta=g^2(B-A)(s-A)(s-B)H\ne0\), \(F=\Delta T\), and \(z=F(x)/S(x)\ne0\). The columns operate on the homogeneous mixed shape in \((X\ell_4,-\ell_4,\ell_3)\). For the star fifth put \(e=(y-A)(y-B)(y-s)\). The exact [paid fifth comparison](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) gives \(E h_5=M\), where \(E=4E_A\), \(M=4(E_AH_4(y)-eP_A)\), evaluated at the actual \(y\). Add the homogeneous shape row
\[
                M F(q_5)-\Delta E S(q_5)=0.
\]
This follows by multiplying the true profile read, **without inverting the trial slope**. All five rows vanish on the same nonzero shape. Hence every three-row determinant \(m_{ijk}\) vanishes, even when a pair of terminal rows loses rank.

For reproducibility, order the source divisors as
\[
 g,\ s-A,\ s-B,\ x-a,\ x-b,\ c-a,\ c-b,\ x-q,\ c-q,\
 y-A,\ y-B,\ y-s,\ x-q_5,\ c-q_5,\ H,\ z.
\]
Every divisor actually used is the strict diagonal, a nonzero physical head, or a difference of genuinely distinct physical clocks (normalized differences are licensed by \(g\ne0\)). To form \(P_{ijk}\) from \(m_{ijk}\), divide by the indicated powers in this order:
\[
\begin{array}{c|c|c}
ijk &\text{power vector}& (\deg_g,\deg_z,\deg_s)\\\hline
024&(6,3,3,1,1,0,0,1,0,1,1,1,0,0,1,0)&(25,2,17)\\
124&(6,3,3,0,0,1,1,0,1,1,1,1,0,0,1,0)&(25,2,17)\\
012&(4,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0)&(20,3,17)\\
014&(3,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0)&(19,2,17).
\end{array}
\]
There are two exact additional projections. The first is \(\operatorname{Res}_z(P_{024},P_{124})\) (degrees \((g,s)=(92,48)\)); divide its powers \((10,4,4,1,1,1,1,1,1,0,0,0,0,0,1,0)\) to get \(H_*(g,s)\) of degrees \((76,35)\). The second is \(\operatorname{Res}_z(P_{012},P_{014})\) (degrees \((85,55)\)); divide its powers \((7,6,6,1,1,1,1,1,1,0,0,0,0,0,4,0)\) to get \(L_*(g,s)\) of degrees \((72,29)\). The full four-by-four and five-by-five Sylvester determinants are computed in the original \(K[g,s]\), not inferred from reductions. All source divisions multiply back there. At any physical candidate both \(H_*,L_*\) vanish. The exact code then compares their reductions to the original minors recomputed at every listed fiber.

## Every component of the Gauss algebra specializes

Take the simple coefficient place \((p,t,u)=(1129,203,238)\). The quadratic and cubic defining the base have coprime degrees, so this is a place of their compositum. The four distinct simple residues of the monic Gauss polynomial \(\ell_4\) are \(100,214,916,1030\); all its coefficient denominators, and \(A,B,1+u\), are units there. Any putative original \(\alpha\) is integral at every extension of this place, and its residue is on the complete list even if its minimal polynomial over \(K\) is a proper factor of \(\ell_4\). The corresponding original \(g\) is integral, with all four possible residues per physical label in the same order:

| Clock | Diagonals at the place |
|---|---|
| \(c_2\) | 805, 803, 124, 122 |
| \(c_3\) | 754, 579, 126, 78 |
| \(c_9\) | 1111, 651, 557, 76 |
| \(c_{10}\) | 1030, 916, 214, 100 |

In **all 16 components** the reductions of the two exact source parents retain degrees 35 and 29 in \(s\). A putative original \(s\) is therefore algebraic and integral over the chosen place: divide the first polynomial by its unit leading coefficient. There is no presumption that every tableau coefficient, or even the terminal ratio \(z\), has good reduction.

For each other three-row determinant \(m_I\), append \(\operatorname{Res}_z(P_{012},m_I)\). Use the fixed size three for the first polynomial and the sum of the matrix row bounds \((1,1,1,2,0)\) for the second; if a polynomial loses degree, its padded Sylvester determinant is used, including zero when both lose their top coefficients. A common **finite actual** ratio makes these original polynomials in \(s\) vanish, independently of its valuation. No inverse of \(s-A\), \(H\), a shape coordinate or another physical guard is used at the hypothesized reduced root. In particular a physical collision in the residue alone would not be an exclusion.

Let \(Q\) be a recorded finite linear combination of \(L_*\) and these padded auxiliary polynomials, reduced modulo the full-degree \(H_*\). Each possible residue of a true \(s\) is a common root of \(H_*,Q\); taking the ordinary polynomial remainder here is valid because \(H_*\) retains degree 35. At every one of the 16 components their full gcd is one. [Leading coefficients, mixture scalars, degrees and joint digest](exact-replay.txt) are printed. At \((1783,79,191)\) the four Gauss residues \(46,579,1205,1738\) give a second full 16/16 good-place witness. The exploratory place 977 left two accidental residue fibers in a raw auxiliary test; **neither such fiber is counted as an exclusion**.

Run `python3 contacts.py` with `python-flint==0.9.0` (optional `--graph PATH` locates the neighboring existing five-parameter pencil source). The exact original-field projections are rebuilt; use `--vectors` to emit the full finite arithmetic. Run `python3 independent.py` for a **separate** direct-coordinate check at 1783: it reconstructs the fifth slope by two literal predecessor tap evaluations, the signed cofactor by interpolation and differentiation, and the five rows using 31 fourth-clock and four ratio samples per case. It does not import the original graph or symbolic projection. All complete 1783 Bézout-vector digests [agree](independent-replay.txt). The [portable finite and real-sign receipt](../../lean/RKCert/ReviewedNative/SDIRK8StarFourGaussContactsFinite.lean) kernel-checks all 16 full 1129 identities and the rational endpoint sign tests on [four Lean versions](portable-replay.txt). This does not claim a complete native formalization of RK extraction, the exact symbolic projections, or the place-extension argument.
