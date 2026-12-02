# Real DIRK14 width 19: no head before the fifth in the last invisible escaping placement

Use exactly the real width-19 literal-terminal-one C(2), full-\(E_{11}\) escaping invisible \(M_5\) affine-pole chart of the [physical pole proof](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md), with \(k=1,z=2,\ f_5=4,\ F_4\ne U_f,\ d\in U_r\), and nonzero pooled \(q\). The [earlier exclusions](../dirk14-m5-invisible-later-pole-exclusion/README.md) force **both exceptional complementary classes after the sixth** weighted nonzero clean class in reverse-last order for this chart. Here we prove that there is **no** off-pole head class before the fifth such weighted clean. Heads between the fifth and sixth, both exceptional classes after the sixth, and the invariant invisible chart are not eliminated by this note. In particular this is not a new unrestricted stage bound.

The true matrix \(N'=\pi N E\) is triangular in reverse-last class order; \(\pi\) sums covectors over literal classes and \(E\) inserts at their last physical reverse representative, with \(N\) the actual reversed transpose. This is the [true signed class quotient](../dirk14-m5-invisible-class-reflected-contacts/README.md), not a replacement of the original stage weights or an assertion of exact all-tree order for \(N'\). Write \(\beta=\pi b\) in reverse indices and \(W=\pi q\); the underlying head may be signed. Use reflected clock \(y=1-c\). The first six weighted nonzero clean sites are the six interior Lobatto roots, and the clean class of the actual forward origin has reflected \(y=1\) and is last. All nonterminal clean sites have \(\beta\ne0,\ W\ne0\); all off-pole head classes have ordinary pool zero and \(W\ne0\); the literal terminal has nonzero \(\beta\) but \(W=0\), and the \(h\)-mask is silent in both. There are no \(\tau\) classes before the sixth by hypothesis.

## 1. Genuine mixed prefix guards; three and two early heads

Let \(X_4=(r_1,\ldots,r_4)\) be the first four interior clean clocks in this order, \(e=r_5\), \(X_5=X_4\cup\{e\}\), and write \(F_j(y)=\prod_{r\in X_j}(y-r)\), \(p_j=yF_j\), \(I_j=Jp_j\) with \(Jf(y)=\int_0^y f\). Let \(\rho_r=\beta_r/W(r)\) at clean \(r\). The genuine projected errors of \(p_4,p_5\) are respectively \(-W R_3\), \(-W R_4\), where \(\deg R_j\le j\); these are actual reflected grade six and seven. No extra factor \(\lambda-y\) is assumed or used in either error. By the exact lower-triangular cutoff of the weighted nodal inputs,
\[
              R_3(r)=\rho_r I_4(r)\quad(r\in X_4),\qquad
              R_4(r)=\rho_r I_5(r)\quad(r\in X_5).
\]
A head before the fifth is a common root of \(R_3,R_4\): its weighted input prefix is zero for both tests and it has its own ordinary pool zero, while its class \(W\) is nonzero. Fixed guard \(I_4(r)\ne0\) on \(X_4\) and \(I_5(r)\ne0\) on \(X_5\) is tested in the replay, and every \(\rho_r\ne0\). Thus \(R_3\ne0\) and there are at most three early heads to consider. None share a weighted clock in \(X_5\) since \(R_4(r)\ne0\) there.

For all uses of a mixed prefix below: actual \(N'(W f)\) for \(\deg f\le2\) lies in \(W\mathcal P_3\), and for \(\deg f\le3\) lies in \(W\mathcal P_4\). These are the real \(M_5\to M_6\) or \(M_6\to M_7^0\) advances of true \(q f\); the signed repeated-class insertion correction is a vector of \(U_r\) whose advance is in \(M_4\), so it does not enlarge the projected cap. For actual scalar \(p\) of degree at most five, \(N'(\beta p)-\beta Jp\in W\mathcal P_3\), including the same kind of correction. If \(W f\) and \(\beta p\) match on the physical class prefix through the fifth, the difference
\[
           Z=N'(W f)-\big(N'(\beta p)-\beta Jp\big)
\]
has clean values \(\beta Jp\) there and value zero at any earlier head. That difference belongs to \(W\) times a polynomial of degree at most three for \(\deg f\le2\) and at most four for \(\deg f\le3\). Matching at the actual terminal uses \(p(0)=0\), not a false vanishing of its ordinary weight. All iterations below use this same actual triangular \(N'\).

If three heads are before the fifth, \(R_3\) has exact degree three and \(R_4/R_3\) is affine, since their three distinct common roots exhaust \(R_3\). On the four early weighted rows we obtain \(I_5=(u+v y)I_4\) after cancelling the true \(\rho_r\). The fixed four-row determinant with columns \(I_5,yI_5,I_4,yI_4\) is nonzero for every ordered tuple, contradiction.

Suppose two heads are early. If \(\deg R_3=2\), the ratio \(R_4/R_3\) is at most quadratic, and the fixed four columns \(I_5,I_4,yI_4,y^2I_4\) exclude it. If \(\deg R_3=3\) but \(\deg R_4\le3\), cancel their two common roots to give \((y-\xi)I_5=(u+v y)I_4\) on \(X_4\), also excluded by the first four-column determinant. Thus their degrees are exactly three and four. Write
\[
                  R_3=(y-\xi)M,\qquad R_4=Q_2 M
\]
with \(M\) a nonzero multiple of the true quadratic early-head hull and \(Q_2\) quadratic. On \(X_4\) the identity \((r-\xi)I_5(r)=Q_2(r) I_4(r)\) determines the actual missing root \(\xi\) and all three coefficients of \(Q_2\) by the second fixed nonsingular \(4\times4\) matrix. No physical donor, \(\tau\), or \(P\) enters. The checked \(r-\xi\) for \(r\in X_4\) and \(Q_2(e)\) are nonzero (also follows from the actual factorization and nonzero \(R_3(r),R_4(e)\)).

Take \(f=M\) and anchor the scalar \(p\) of degree at most five with
\[
 p(r)=I_4(r)/(r-\xi)\ \ (r\in X_4),\qquad
 p(e)=I_5(e)/Q_2(e).
\]
By the true weighted reads these are exactly \(M(r)/\rho_r\) at all five weighted sites, and \(f\) vanishes at both actual early heads, so the two inputs match through fifth. The actual difference \(Z/W\) described above is degree at most three, divisible by \(M\), and at the five weighted sites its values divided by \(M\) are \(Jp(r)/p(r)\). Thus those five *fixed* numerical values must be affine. The modular replay rejects this at every true ordered tuple by fixed \(3\times3\) determinants. This excludes two and three early heads without using any affine pole factor or any sign of individual weights.

## 2. One early head: five exact homogeneous tests

If exactly one off-pole head \(\xi\) precedes the fifth, let
\[
               M(y)=y-\xi,\qquad R_3=M Q_2,\qquad R_4=M Q_3
\]
with degree caps two and three on the quotients \(Q_2,Q_3\). We now treat the coefficients of \(Q_2\) as a projective vector in three coordinates (it is nonzero from its actual first-four values). On \(X_4\),
\(Q_3(r)=Q_2(r)I_5(r)/I_4(r)\), which fixes \(Q_3\) linearly by four-point cubic interpolation. The following five linear forms in those projective coordinates, indexed in order by \(r\in X_5\), give the reciprocal primitive input values:
\[
       \ell_r=Q_2(r)/I_4(r)\quad(r\in X_4),
       \qquad \ell_e=Q_3(e)/I_5(e).
\]
All five are nonzero at the true vector, since \(\ell_r=\rho_r/M(r)\). No direction is discarded because of a potentially vanishing leading coefficient of \(Q_2\).

For \(k=0,1,2\) take \(f_k=y^k M(y)\), \(p_k(0)=0,\ p_k(r)=r^k/\ell_r\) at each \(r\in X_5\), with \(\deg p_k\le5\). This matches the two inputs through the fifth exactly, because the only early unweighted live head is \(\xi\), and both exceptional classes are later. By the genuine grades in §1, \(Z/W\) is divisible by \(M\), with quotient cap two for \(k=0,1\) and cap three for \(k=2\). Its normalized weighted values are \(\ell_r Jp_k(r)\) (no extra \(r^k\) on the output side). Therefore
\[
       \sum_{r\in X_5} \frac{r^m\ell_r Jp_k(r)}{F_5'(r)}=0,
       \qquad (k,m)=(0,0),(0,1),(1,0),(1,1),(2,0).
\]
Let \(C_j\) be the anchored cardinal at \(j\) on \(\{0\}\cup X_5\), and \(\Pi=\prod_{r\in X_5}\ell_r\). Clearing this **nonzero** product converts the five tests into genuine homogeneous quintics \(G_{k,m}\) in the three coefficients of \(Q_2\):
\[
 G_{k,m}=\sum_{i,j\in X_5}
       \frac{i^m J C_j(i)j^k}{F_5'(i)}\,\ell_i \prod_{r\in X_5\setminus\{j\}}\ell_r .
                                                               \tag{*}
\]
These formulas are unaffected by the unknown head clock, pole, or physical duplicate. At the actual projective fit all five quintics must vanish, with \(\Pi\ne0\).

## 3. Eleven exact projective vanishing points and a full rank in degree eight

The five fixed lines \(\ell_r=0\) have no triple intersection, by the checked three-line determinants. Their ten pairwise projective intersection points are therefore distinct. Each displayed term of (*) vanishes at each of these points since its product retains at least one of the two zero factors.

There is an **additional, exactly identified** point \(E\) given by \(\ell_e=0,\ Q_2(e)=0\). The fixed determinants show that these two lines are independent and \(E\) avoids each of the four other reciprocal lines: it is distinct from all ten pair intersections. At \(E\) only source terms \(j=e\) could remain in (*). The anchored cardinal there is
\[
       C_e(y)=y F_4(y)/(eF_4(e)),\qquad J C_e(i)=I_4(i)/p_4(e).
\]
For \(i\in X_4\), \(\ell_i J C_e(i)=Q_2(i)/p_4(e)\); at \(i=e\) both \(\ell_e\) and \(Q_2(e)\) are zero. Thus the coefficient of the source \(j=e\) in (*) is a multiple of the highest divided difference on the five fixed knots of \(y^m Q_2(y)\), which is identically zero for \(m\le1\) because the degree is at most three. Hence **all five quintics vanish at the eleven fixed points in characteristic zero**, not just in the modular computation.

Evaluation on those eleven points gives eleven independent linear conditions on homogeneous polynomials of degree eight in three variables. To see it, for a pair \((i,j)\) use \(\prod_{r\notin\{i,j\}}\ell_r\), which vanishes on the other nine pair points and not the chosen one (the absence of triple intersection). Multiply up to degree eight by a coordinate nonzero at the chosen point. For \(E\), the product of the four first-line \(\ell_r\) vanishes at *all* pair points and is nonzero at \(E\); multiply to degree eight by a coordinate nonzero there. This gives the required independent rows of evaluation. Thus the simultaneous vanishing subspace has exact dimension \(45-11=34\).

All degree-eight monomial multiples of the five quintics belong to this subspace. The replay computes rank **34** for their fixed coefficient row matrix over each split prime, for all \(30\) choices of the unordered four-node set \(X_4\) and the fifth node \(e\) outside it. These are sufficient because this case's polynomials use the unordered first-four set and the identity of the fifth, not the order of its first four. Hence the same row span in characteristic zero has dimension at least 34 and, by the exact eleven vanishing points, at most 34. It equals the entire true vanishing subspace. In particular it contains \(\Pi\ell_{r_1}^3\) of degree eight, which vanishes at all eleven points (including the extra point's \(\ell_e=0\)). At a purported actual fit the quintic multiples would all vanish, but \(\Pi\ell_{r_1}^3\ne0\), a contradiction. This is an exact **dimension comparison** to an explicit vanishing space, not inference of characteristic-zero saturation from modular ideal membership.

This proves the one-head exclusion, and together with the two and three head cases all off-pole head classes must follow the fifth weighted clean class in the remaining both-after-sixth invisible escaping chart. The no-early-head chart remains open.

## Replay

Run `python3 -B replay.py`, `lean -j1 PrefixRatios.lean`, and `sha256sum -c SHA256SUMS`. The finite replay uses all 720 first-five orders for the two-/three-head test and 30 unordered quadruple + fifth choices for the one-head degree-eight rank, at both distinctly splitting primes. It preserves all denominators and exact evaluation-independence guards. The module-style scalar Lean lemmas check only actual model equalities/cross-ratios used above, not the whole physical proof or the finite census.

The two-/three-head products (two fixed \(4\times4\) determinants, then the three affine-test minors) are \((43423,867,94146,94146,175632)\) modulo \(202751\) and \((156085,65024,150549,150549,133420)\) modulo \(202987\). In the one-head proof the products of the three-line guards, the extra-point guards, and the rank pivot products are \((38209,196467,186541)\) and \((140121,87483,149838)\), respectively.
