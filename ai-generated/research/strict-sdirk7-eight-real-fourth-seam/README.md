# Exact fourth-law nonsingularity and a new scalar seam at strict SDIRK7 width eight

In the remaining all-active A/A chart, both physical banks of four stages have **four internally distinct clocks**. Neither fourth law is singular, so the two middle seed values are fixed by the three spectral variables and the end scale. We also give a new weight-free scalar equation, compatible with any stage-clock matches **across** the two banks. This does not rule out those cross-bank matches or change the unrestricted real stage interval.

Use the [pivot-free cuts](../strict-sdirk7-eight-real-visible-ghost/README.md), the nonzero middle pivot, the [exceptional-spacing exclusion](../strict-sdirk7-eight-real-exceptional-spacing/README.md), and the actual fourth-law and state separation. Here \(Q,P,T,L,M\) are the same scaled crossing moments, so \(x_4=zL/T\), \(x_5=zM/T\), \(Q=P=0\); \(u,v\notin\{0,1,2\}\) and \(z\ne0\). The exact closing of the fourth-law cases uses the preceding real nonalignment/state separation, although the polynomial computations and the new necessary seam itself use only characteristic-zero identities and the stated guards.

## A causal cut cubic in both spacings

The literal crossing polynomials have bidegrees \((3,3)\) and \((9,9)\) in \((u,v)\), after rational normalization. For either spacing variable \(s\) define \(V(s)=s^3(s-1)^2(s-2)\). The exact jets of \(P\) at \(v=0,1,2\), through respective multiplicities \(3,2,1\), are divisible by the jets of \(Q\) in the truncated polynomial quotient. More explicitly, for each fixed \(i=0,1,2\), start with no quotient coefficients and recursively divide the \(j\)-th Taylor coefficient of
\[
 P-Q\sum_{h<j} q_h(v-i)^h
\]
by the specialization \(Q|_{v=i}\) in \(\mathbb Q[u,z]\). All six remainders vanish. Hermite interpolation of these six quotient jets yields a polynomial \(H_v\) of \(v\)-degree at most five, with the identity \(P=QH_v+V(v)P_v\) and \(\deg_v P_v\le3\). Repeating the same six divisions in \(u\) on \(P_v\) gives \(P_v=QH_u+V(u)P_*\), with \(P_*\) cubic in **both** spacings. The code checks the full divisions/symmetry. No parameter-dependent divisor was discarded in evaluating a candidate: only the already nonzero \(V(u)V(v)\). Thus \(Q=P_*=0\) for every remaining method.

For the exact rational resultant, after a nonzero constant and \(z^{16}\) are stripped, \(\mathrm{Res}_v(Q,P_*)\) is the single polynomial \(K(u,z)\) of bidegree \((18,30)\). In particular no separate quartic residual from an inadmissible fixed rear spacing is required. This is a fixed-size resultant of the generic cubics, which vanishes on any common finite root even when actual leading coefficients drop.

## The three true own-bank clock hits all fail

Let \(a=x_4\). If \(a\) equals one of the first three clocks, \(q_u(a)\) is the actual nonzero seed of that predecessor, and actual state separation forces \(g_4\ne q_u(a)\). Subtract the fourth law from its factored evaluation at the predecessor; \(\ell_u(a)(g_4-q_u(a))=0\), hence \(\ell_u(a)=F_u(a)=0\). Conversely, if the fourth slope vanishes in an actual method its law gives \(F_u(a)=0\), then the cubic factorization in the preceding packet forces an own-bank hit. Thus there is no extra zero-slope case with a different clock.

The three scalar values of \(6F_u(1+ju)\) for \(j=0,1,2\) factor as
\[
 (u-2)(4u^2+u-2),\quad
 (u-1)(u^5-9u^4+14u^3+16u^2-6u-4),\quad
 (2u^3-8u^2+u+2)(4u^3-12u^2+3u+2).
\]
The exceptional spacings are absent, and the final cubic of the last product is excluded by the literal nonzero third seed (also checked directly by its scalar formula). Thus, at a hit with index \(j\), \(u\) must belong to the degree \(2,5,3\) spacing field in this order. For each \(j\), take the full \(v\)-resultant of \(Q\) with the actual equation \(zL-(1+ju)T=0\). Its raw bidegree in \((u,z)\) is \((18,29),(21,29),(21,29)\), respectively. Removable factors are exactly the indicated quotients used in the replay: \(z^{11}(u-2)^3, z^8(u-1)^3,z^8\), with all these quantities nonzero on the chart. In the respective exact (irreducible) spacing field, the resulting \(z\)-polynomial has gcd **one** with \(K(u,z)\). These are full number-field gcds, not samples or inferences from an empty residue set. The reversed all-active A/A transfer proves the rear assertion. In particular \(g_4=-F_u(a)/\ell_u(a)\), and \(g_5/\sigma=-F_v(z-x_5)/\ell_v(z-x_5)\), without a zero pivot. No cross-bank mask was assumed.

## Seam from the first seed moments, with no fourth-slope division

Write \(a'=x_5\), \(h_F=\prod_{j=0}^2(X-1-ju)\), and \(h_R=\prod_{j=0}^2(X-(z-1-jv))\), both monic in the physical variable \(X\). Put \(q_F=H_u(X)/H_u(1)\), \(q_R=H_v(z-X)/H_v(1)\) and \(C_s=s^3(s-2)(s-1)^2/(3\kappa(s)d(s))\). Define
\[
 M_F=h_F+\frac{\ell_u(a)}{C_u}q_F,\qquad
 M_R=h_R-\frac{\ell_v(z-a')}{C_v}q_R.
\]
These are monic cubics. The exact fourth-law factor and its local border case say that \(M_F\) reads \((\ell_u(a)/C_u)g\) at all four front coordinates. Since reflection of an odd monic cubic changes its leading sign, \(M_R\) similarly reads \(-\ell_v(z-a')g/(C_v\sigma)\) on all four rear coordinates. These identities also hold on the formal singular fourth slices before their exclusion: no fourth slope is divided. Because \((X-a')h_R\) clears all rear coordinates, the paid annihilation of \(b\,g\) through polynomial degree four gives \(b[(x-a')h_R(x)M_F(x)]=0\). Similarly \(b[(x-a)h_F(x)M_R(x)]=0\). The difference of the two monic/seventh-degree polynomials has degree at most six, so uniform quadrature evaluates it:
\[
 (a-a')\mathcal I_z(h_F h_R)+\frac{\ell_u(a)}{C_u}\mathcal I_z((X-a')h_R q_F)
 +\frac{\ell_v(z-a')}{C_v}\mathcal I_z((X-a)h_F q_R)=0.
\]
This uses actual support at four physical rows, not grouping or matching roots of projections. It is valid regardless of cross-bank collisions, the magnitude/sign of the end scale, or any division by an output weight. Substitute the middle reads and multiply by \(T^2\) and the explicit nonzero factors to get a polynomial in \(u,v,z\). Its primitive form has bidegree \((14,14)\) and \(z\)-degree 17; the common \(z^2\) divides it exactly. It and the doubly reduced causal pair are symmetric on exchanging \(u,v\), so can also be written in \(s=u+v, p=uv, z\). No generic feasibility conclusion is claimed from this equation alone.

Run `python3 -B check-fourth-seam.py` with Python 3, SymPy, python-flint 0.9, and the adjacent visible-ghost packet. It regenerates the causal pair, the two Hermite deflations, exact resultants, three number-field gcds, and seam polynomial, without stored resultants or coefficient files. `FourthSeamScalar.lean` checks the degree-six cancellation identity in stock module style. The native Lean certificate does not import a full tableau or wrap the HasOrder predicate.
