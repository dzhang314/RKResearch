# Real DIRK14: two paid primitive differences at the literal sixth

**Scope.** Use the full original real width-19 proper-headed M6 (2,2), twelve-head, both-live-pools, escaping-fourth chart with the retained weighted inverse carrier at raw16, as in the [literal sixth ingress](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-consecutive-sixth-ingress/README.md). In particular impose both **actual** \(A_{13,13}=0,\ A_{15,13}=0\); retain the literal raw19 and compensate only the earlier inverse pivot18. The first six nonzero weighted detections are actual \(17,16,15,14,13,12\) with distinct normalized clocks \(1,x,y,u,v,z\), all distinct from zero. The sixth diagonal \(\nu=T_{12,12}=A_{12,12}/(1-c_{17})\) is unrestricted in this proof. We obtain two new true reads and three small necessary scalar polynomials, not an exclusion or a width change.

## 1. Match all actual earlier inputs with one quartic

Let \(s\) run through the four exterior physical clocks \(1,y,u,v\). Write \(B_s=\ell R_s/\beta_s\), the actual nonzero earlier ratios; all of \(\ell,\beta_s\) are nonzero. Define \(f\) as the unique degree-at-most-four polynomial with \(f(0)=0,\ f(s)=B_s\) at these four clocks. This interpolation uses all four actual earlier exterior values including the fifth, not a fabricated value of the fifth or a chosen exterior ratio at the carrier \(x\).

For every \(Q\) in the scalar space \(\mathcal P_2\), choose the coefficient \(\kappa_Q\) of \(U\) so that
\[
                 V_Q\coloneqq\beta Qf-\ell R\,Q-\kappa_Q U
 \tag{1}
\]
vanishes on the entire actual retained prefix \(19,17,16,15,14,13\). At raw19, \(R_{19}=0\) by the [original anchored terminal read](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-repeat-formal-exclusion/README.md), and \(U_{19}=0\) as this endpoint is not the proper carrier. At each of the four earlier exterior rows, equality uses \(f(s)=B_s\). At the one remaining row raw16 the actual axis has \(U_x\ne0\), so a single \(\kappa_Q\) solves exactly that equality, regardless of the original sign of \(b_{16}\) or the compensated \(R_x/\beta_x\) value. The list is literally complete by ingress. In particular there is no earlier hidden repeated or pure raw to zero out by convention.

Before using the new sixth, use the already paid [degree-six error and genuine grade-seven advance](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations). The original inverse error \(N(bQf)-bI(Qf)\) is in \(M_7^0\) by true \(E_6\) tests and the anchored terminal test, since \(\deg(Qf)\le6\) and it is anchored. The actual compensated projection adds only a multiple of \(\pi Nd\). The advances of \(\ell R Q+\kappa_Q U\) have the same cap by actual \(N M_6\subset M_7^0\) and the same correction. Thus
\[
                 TV_Q-\beta I(Qf)\in R\mathcal P_3+\mathbb R U .
 \tag{2}
\]
These grade facts precede exterior-clock assumptions of the cited calculation; this application does **not** require that the first five avoid the carrier. The coordinate value of \(TV_Q\) is zero at every prior actual row by triangularity. At any of the four earlier exterior rows, \(U=0\), so its multiplier normalized by \(\ell R\) is \(-I(Qf)(s)/B_s\). Define \(\Psi_Q\) as the unique cubic with these four measured values. This determines only the exterior multiplier, not the actual axis amplitude.

The sixth is a new exterior with \(\beta_{12}\ne0,\ U_{12}=0\). Triangularity and the vanished **entire** prefix in (1) give \((TV_Q)_{12}=\nu(V_Q)_{12}\), with no claim that this diagonal term vanishes. With \(B_z=\ell R_{12}/\beta_{12}\), its true advance is therefore
\[
                  I(Qf)(z)+B_z\Psi_Q(z)
                       =\nu Q(z)\bigl(f(z)-B_z\bigr).
 \tag{3}
\]

## 2. Cancel the sixth diagonal twice, without higher grades

Define
\[
 W_f\coloneqq\Psi_X-X\Psi_1,\qquad
 V_f\coloneqq-\tfrac12(\Psi_{X^2}-2X\Psi_X+X^2\Psi_1).
\]
Their degrees are at most four and five. Subtract \(z\) times (3) for \(Q=1\) from (3) for \(Q=X\), and take the second finite difference in (3) for \(Q=X^2,X,1\). The primitive identities \(XI-IX=I^2\) and \(IX^2-2XIX+X^2I=2I^3\) give
\[
                    B_z W_f(z)=I^2 f(z),\qquad
                    B_z V_f(z)=I^3 f(z).
 \tag{4}
\]
Here the square input is \(X^2 f\) of degree at most six, and the factors \(z, z^2\) multiply scalar identities at the single actual sixth. Neither operation pays a degree-seven input. The two equations differentially compare genuine earlier-state measurements; we do not assume the polynomial resultants of these reads are independent.

Put \(P=X(X-1)(X-y)(X-u)(X-v)\) and \(V_P=\Psi_6+(X-x)\Psi_U\) from the already paid carrier lift. Its true degree is at most four, and the original combination is
\[
                            B_z V_P(z)=I^2P(z).
 \tag{5}
\]
At each earlier exterior \(s\), the same equalities \(B_s(W_f,V_f,V_P)(s)=(I^2f,I^3f,I^2P)(s)\) follow from the ordinary polynomial calibrations. Thus the following three exact polynomial quotients all vanish at the actual new \(z\):
\[
 \frac{I^2P\, W_f-I^2 f\,V_P}{X^2P},\qquad
 \frac{I^2P\, V_f-I^3 f\,V_P}{X^2P},\qquad
 \frac{I^2f\, V_f-I^3 f\,W_f}{X^2P}.
 \tag{6}
\]
Each numerator has the four earlier simple exterior factors and is at least triply anchored at zero. The denominator is exactly their product \(X^2P\), nonzero at the new exterior. Degrees are respectively at most \(4,5,4\); leading drops and simultaneous bracket zeros are retained, as none of the fit factors was divided away.

## 3. When this gives a genuinely finite restriction

\(V_P\) is not the zero polynomial. Otherwise \(I^2P\) would vanish at all four exterior samples by calibration, and its prior triple zero at 0 would force \(I^2P\) proportional to \(X^2P\). The coefficient ratios at degrees three and seven are \(1/6\) and \(1/42\) because \(P'(0)\ne0\) and \(P\) is monic. They disagree.

Let \(Q_P=I^2P/X^3\), an ordinary degree-four polynomial with \(Q_P(0)\ne0\), and \(H=Q_P/\gcd(Q_P,V_P)\). If both first two polynomials in (6) vanish identically, then \(H\) divides both \(I^2 f/X^3\) and \(I^3f/X^4\). Indeed the identities first give divisibility by \(H\) of the numerators \(I^2f\) and \(I^3f\), and \(H\) has no root at zero. A complex root of \(H\) of multiplicity \(m\) is a root of both \(I^3 f\) and its derivative \(I^2 f\) of multiplicity at least \(m\). It is therefore a root of \(I^3 f\) of multiplicity at least \(m+1\). Since \(f\ne0\) and \(I^3 f\) has degree at most seven and a zero of order at least four at zero, this proves the conditional bottleneck
\[
               \deg H+\deg\operatorname{rad} H\le3 .
\]
In particular, when \(Q_P,V_P\) are coprime, the first polynomial in (6) alone is nonzero: its vanishing as an identity would require the degree-four \(Q_P\) to divide the nonzero degree-at-most-three \(I^2 f/X^3\). This gives at most four distinct new sixth clocks for that fixed earlier bank. More generally if the displayed bound fails then at least one of the first two polynomials is nonzero and gives at most five distinct choices. The low-degree/repeated reduced denominator alternatives are not automatically excluded. Even at a root of the three necessary polynomials, (3) and the actual later taps remain necessary; no existence or new overall stage bound follows.

## Replay

The two standard-library modes independently assemble the quartic and the cubics (cardinals or Newton interpolation), then use either direct primitives or the expanded measurable finite-difference kernels. They check signed nonmonotone rational controls of (1), the literal triangular read, exact polynomial divisions and the degree caps. The original grade and chronology hypotheses are established by the written arguments and pinned parents, not by finite examples.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
