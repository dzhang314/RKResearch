# Every surviving live two/four clean-first inlet has seven distinct clean labels through physical 12

**Theorem.** In the real aligned strict nineteen-stage ordinary ERK12 late fifth-adjoint single-escape chart with actual full spread \((f_5,f_6)=(5,7)\), \((r_f,q)=(2,4)\), two-layer clean-first inlet and its surviving regular nonconstant affine marker, the first twelve physical stages contain exactly five distinct dirty representatives and seven **distinct** nonterminal clean labels. In particular both 11 and 12 are genuinely new nonzero clean rows, even for an active shared root. The latter shared root must be one of the five measured reverse labels. This excludes the earlier extra-dirty and unmeasured-active-shared alternatives, not the remaining seven-label chart or unrestricted nineteen stages.

With a coprime marker and with an inactive shared root this follows from the [q4 rigid-tail theorem](../erk12-nineteen-late-surplus-two-four-rigid-final-seven/README.md). The [origin](../erk12-nineteen-late-surplus-two-four-shared-origin-complete/README.md) and [both calibration anchor](../erk12-nineteen-late-surplus-two-four-shared-calibration-anchors-complete/README.md) cases have been independently excluded. Thus any remaining underfull early prefix would have a nonzero shared root \(\xi\ne2t,zt\). We exclude it by a scalar polynomial condition, without assuming the number or kind of its extra early peers.

## 1. The true q4 moment line on a six-label hull

The first ten original rows by the [regular finite inlet](../erk12-nineteen-late-surplus-two-four-q-first-finite-inlet/README.md) include the five distinct known clean labels \(0,2t,zt,rt,xt\) and the five initial dirty groups. Here \((t,z,r,x)=(c_3,c_6/t,c_8/t,c_{10}/t)\), with the original regular guards and \(M_{135}(z,r)=0\) as previously earned. Put
\[
                 B_5(X)=X(X-2t)(X-zt)(X-rt)(X-xt) .
\]
If only six distinct early clean labels occur, one additional actual abscissa \(\kappa\) is present, and the polynomial model \(P(X)=B_5(X)(X-\kappa)\) has a true prefix-zero numerical lift by clearing every dirty status group using its genuine grade-six invariant indicator. This is true even for an extra early varying dirty: scalar evaluations are constant on its status group. If there are instead just five distinct early clean labels, use \(P=B_5\).

Let \(m_j(P)=\int_0^1(1-X)^jP(X)\,dX\) and define rows
\[
               a_i=\frac{m_{2+i}(B_5)}{2+i},\qquad
               b_i=\frac{m_{3+i}(B_5)}{2+i}\quad(0\le i\le3).
\]
By the [original four-adjoint moment law](../erk12-nineteen-late-surplus-four-adjoint-moment-law/README.md), the scaled moments of every such grade-six prefix-zero pair are either zero or proportional to \((1,p,p^2,p^3)\) for the actual host p. In the six-label case the scaled moment row is \((1-\kappa)a-b\), and in the five-label case it is a. If a,b are dependent all their minors vanish. If independent these designated combinations are nonzero and so proportional to a cubic point. The pivot-free line-to-cubic determinant therefore necessarily vanishes in either case:
\[
 D=\det\begin{pmatrix}
 p_{23}&-p_{13}&p_{12}\\
 -p_{13}&p_{12}+p_{03}&-p_{02}\\
 p_{12}&-p_{02}&p_{01}
 \end{pmatrix},\qquad p_{ij}=a_ib_j-a_jb_i . 
\]
The q4 scaling here is \(2,3,4,5\), not the older q3 scaling \(1,3,8,20\). The checker constructs the exact primitive integer numerator D from the physical monic hull and beta-integral coefficients. There is no division by a potentially vanishing actual moment or assumption about which physical site carries \(\kappa\).

## 2. Exact integer jets and reduced projection, with the new moment coefficients

Use the original integer inlet polynomials \(f_r,A_2,Z_q,R_3\) pinned in the [original row-rank arithmetic](../erk12-late-surplus-two-three-z3-row-rank/check.py), with the actual root and guards already earned. All of them and D vanish as appropriate at the actual inlet. Define
\[
  K_q=\operatorname{prim}\operatorname{Res}_x(q,D),\quad
  M_q=\operatorname{Res}_r(f_r,K_q),\quad
  N=\frac{\operatorname{prim}\operatorname{Res}_r(f_r,R_3)}
                         {z^{29}(z-2)^{17}},\qquad q=A_2,Z_q .
\]
The primitive normalizations remove only nonzero rational content. All resultant implications remain necessary for actual common roots even when specialized leaders drop; the only variable factors removed from N are original forbidden clocks. Its degree profile \((149,125)\) in \(z,t\) is the known exact integer projection.

The new checker recomputes the two exact leading and collision-order losses for the changed q4 moment D, using the characteristic-zero jet certificate of the [old line-criterion arithmetic](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md) as an algorithm, not by assuming its q3 results. The resulting orders happen to coincide:

| q | \(K_q\) multidegrees in \(z,r,t\) | initial \(z\) bound on \(M_q\) | exact upper-degree loss | exact \(z-2\) multiplicity | saturated \(z\) degree |
|---|---|---:|---:|---:|---:|
| \(A_2\) | (60,36,48) | 384 | 12 | 12 | 360 |
| \(Z_q\) | (48,36,102) | 336 | 18 | 24 | 294 |

For the local expansion use \(z=2+w\); for the leading expansion reverse each input to its own actual \(z\)-degree at \(z=1/w\). In both expansions the homogeneous \(r=1+1/Y\) change has determinant \(-1\), preserving the padded resultant up to unit. The transformed degree-four \(f_r\) has a leading unit in the formal jet ring over \(\mathbb Q(t)\). The dependent input K is pseudo-reduced by it, and the four-by-four Bézout determinant evaluated in exact jets. Every coefficient below the stated order is identically zero (a whole integer polynomial in t); the coefficient at the stated order is nonzero. This checks the characteristic-zero divisions and actual upper-degree losses, not merely a drop at a prime. Thus dividing by \((z-2)^{12}\) and \((z-2)^{24}\) respectively is legitimate since \(z\ne2\). Their saturated versions \(N_A,N_Z\) retain the shown degrees at prime 109, and the eliminated r-degrees before dividing are 4,36 there. Their t-degree upper bounds 372,588 follow from the padded resultant coefficient homogeneity and are also checked. No factor that vanishes at a potentially admissible nonzero scale has been canceled.

## 3. The original shared marker condition excludes every reduced projection root

For a nonzero shared root away from the two calibration anchors, write \(D_{5,\xi}(X)=D_5(X)/(X-\xi)\) in its exact coefficient field. The original calibrated shared marker condition, after the nonzero physical factors at \(2t,zt\) and \(z-2\) are removed, is
\[
 S_*=\frac{z^2(3z^2-15z+20)D_{5,\xi}(2t)-8D_{5,\xi}(zt)}{z-2}=0 .
\]
It has z-degree three and this degree is preserved at the selected places. The [previous actual full marker guard](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md#3-certified-reduction-in-characteristic-zero), independently verified in the [shared-root replay](../erk12-late-surplus-two-three-shared-half-double-complete/check.py), uses the **uncanceled** original shared marker polynomial and N. Its t-resultant has exact degree 984 and exact t-valuation 45 in characteristic zero; both endpoint coefficients are units at 109 in the two relevant coefficient fields. Thus for every original nonzero scale \(t\), both t and \(1/t\) are integral at an extension of these 109-adic places. This pure inlet arithmetic precedes any q3 tail constraints and is unchanged in the present chart. It is the required good-reduction justification, not an assumption that all tableau coordinates are themselves integral.

Use the midpoint \(\xi=55\bmod109\), or the simple place \(\xi=71\) of the irreducible quartic \(66\xi^4-132\xi^3+84\xi^2-18\xi+1\) covering its entire characteristic-zero field. All coefficients used in the marker condition are integral. Form the three z-projections of \(S_*\) against \(N_A,N_Z,N\) at these exact places. The characteristic-zero projected degrees are preserved by the above jet and full guard checks in the eliminated variable, or bounded and padded as appropriate. The reduced t-degrees are respectively **1824,2010,765** in both fields. Their exact common monic gcd is **\(t^{36}\)**. No nonzero t-residue thus survives, and no root escaping to zero or infinity lifts because the full uncanceled characteristic-zero guard made t and its inverse integral. A real admissible solution would have yielded a common reduced root at one of these good places. Neither \(\kappa\), the measured host, nor an arbitrary original coefficient has been reduced.

This excludes both underfull counts for every nonzero off-anchor shared case. Coupled with the independently excluded anchors and origin and the actual rigid-tail census, every survivor has five individual dirties and seven distinct cleans through 12. The only active shared alternatives left have the actual anomalous shared clean among these seven labels and the shared clock among the five measured reverse labels.

Run the companion checker with SymPy and python-flint. It reconstructs the original integer inlet polynomials, the **new** q4 determinant, its exact characteristic-zero jets and both finite-field projections. The already pinned full marker unit guard is an input. No native Lean or unrestricted stage-bound improvement is claimed.
