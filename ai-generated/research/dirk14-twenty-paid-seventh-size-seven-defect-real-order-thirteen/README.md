# A seventh terminal-side site at a nonzero output weight, with a new order-seven stage vector

There exist two real 20-stage DIRK tableaux of classical order exactly 13 with all of the following properties. The seventh terminal-side abscissa dictated by the [Pearson compatibility](../dirk14-seventh-rough-pearson-reduction-and-real-contact/README.md) occurs at a physical stage with nonzero output weight. All nine forward and nine adjoint equations below hold on the actual tableau. The fifth early rough stage contributes a new, nonzero size-seven defect. The outgoing weights of both signs allow the quadratic moment of this defect to vanish. The two tables give **no change** to the unrestricted order-fourteen stage bound.

## Make room for the seventh site without adding a stage

Use the nine-node scalar quadrature and the [preceding marked moment construction](../dirk14-singular-tilt-independent-poles-real-order-thirteen/README.md). Of the seven scalar interior nodes in increasing order, the first, second, fourth and fifth are the four virtual roots of the monic quartic $P$; the other three are measured. Call an output stage *rough* here if the mark $g$ is nonzero there. The physical order of the new twenty rows is: $0$, a hidden zero-weight stage, five rough stages, a measured stage $s$, two other rough stages, a measured stage $n$, the prescribed seventh terminal-side stage, a measured stage $m$, the six remaining terminal-side stages, and $1$. Thus there are five measured stages including the endpoints and fourteen physically distinct rough output stages. There is no auxiliary sixth early rough stage in this tableau.

The 18-dimensional contracting system in **physjoint.py** supplies two admissible scalar and reversed geometries, including a real seventh reverse coordinate from the Pearson relation. Denote its physical abscissa by $c_*$. The last equation of the starting system says that $c_*$ belongs to the three remaining compensating roots at the initial auxiliary geometry. The useful change now is to keep $c_*$ fixed, move the normalized fifth rough abscissa $w$, and solve explicitly for the forward pole $\eta$. Thus we need not constrain this fifth row to the original two size-seven profiles.

Write $B_5$ for the new five-rough hull, $y=(1-t)/d$ for the reverse coordinate, $\zeta$ for the prescribed reverse pole in physical coordinates, and $\omega_t$ for the virtual-node quadrature weight. Write $K,w_R,u_R$ for the previously determined reverse polynomial and fifth and sixth reverse coordinates. Substituting the reverse cubic interpolation rule into the compensator condition gives
$$
 \sum_{P(t)=0}(t-\eta)e_t=0,\qquad
 e_t=\frac{(t-\zeta)K(y)}
 {\omega_t P'(t)^2 B_5(t)(t-c_*)y(y-w_R)(y-u_R)}.
$$
The sum of the $e_t$ is nonzero. Taking their weighted mean of $t$ as $\eta$ enforces the compensator condition exactly. The cubic which prescribes three reverse coordinates has three simple real roots. The compensating cubic now has $c_*$ as a root; its remaining quadratic has two simple real roots. Signs isolate these roots throughout the final parameter intervals.

With $Q(X)=(X-\eta)/\lambda$, let $f=\lambda P$, $g=P/Q$ on rough output stages and $f=g=0$ on measured stages. Thus $f=(c-\eta)g$; the hidden component is specified separately by the inlet. For the fourteen rough abscissae with monic hull $G$, the output formula is
$$
 b_i=\frac{\kappa Q(c_i)^2(c_i-\zeta)}{P(c_i)G'(c_i)}.
$$
The four prescribed virtual residues guarantee the scalar moments through degree thirteen. The same polynomial numerators as in the linked construction give its scalar and marked cancellation identities.

## The missing forward equation gives a new degree of freedom

Use normalized coordinates $x=c/\ell$, $\widehat A=A/\ell$, and normalized marks $\widehat f=f/\ell^4$, $\widehat g=g/\ell^3$. The stage-order grading used here is total tree size minus one, so a defect of grade six first appears in a tree of size seven. Products and powers of stage vectors below are entrywise. Fix the two cubics $U,V$ by matching the four earliest rough stages in
$$
 \widehat A x^{\odot5}=x^{\odot6}/6+\widehat g\,U(x)+\rho\delta,\qquad
 \widehat A(x\widehat f)=\widehat g\,V(x)+\delta .
$$
The two formulas are stated away from the hidden component; as for the other forward equations, a multiple of the genuine hidden vector is added there. The ratio of the two fifth-stage residuals determines $\rho$, with $\delta$ nonzero at this stage. For the measured row $s$ impose the seven lower equations and the one linear combination of the displayed equations that eliminates $\delta$. They uniquely determine this eight-entry row and hence $\delta_s$.

The first six physical components of $\delta$ are zero. After its next two components have been fixed, the remaining twelve are determined by twelve independent linear equations. In moment notation their ranges are
$$
 \sum_i b_i\delta_i c_i^j=0\ (0\le j\le6),\qquad
 \sum_i b_i g_i\delta_i c_i^j=0\ (0\le j\le3),\qquad
 \sum_i b_i g_i\delta_i/(c_i-\zeta)=0.
$$
The last condition must not be replaced by another polynomial moment: it comes from the actual affine denominator of the reversed degree-six adjoint. Impose one more scalar equation, $\sum b_i\delta_i^2=0$, by varying $w$. **varfull.py** brackets a sign change at each of $w\approx0.07293568579087707$ and $w\approx0.05783973500895279$ for the respective scalar geometries. All root and nonzero-denominator enclosures in the final brackets are uniform. Therefore continuity proves existence of an exact real solution in each bracket, without treating a residual enclosure containing zero as proof of equality.

The nine forward inputs are scalar powers through degree five, the hidden vector, $\widehat f$ and $x\widehat f$. Their targets are the seven previous low targets together with the two new targets above. After the first eight rows the nine input columns have an invertible nine-row restriction. Complete the rows by this restriction, then apply the correction supported in the last nine rows that enforces the nine actual reverse equations. Their left sides are the six scalar rows of degrees zero through five and the three marked rows of degrees zero through two. The new $\delta$ terms do not change compatibility: both adjoint sides are paired with $\delta$ only within the twelve linear cancellations above. As in the predecessor, the cardinal identities kill the remaining compatibility discrepancies, and the eight reversed terminal rows enforce the entries required to be zero by lower triangularity. The replay independently checks all entries of both full systems, the two square correction pivots and the triangular shape.

## Why these equations prove all ordinary conditions through order thirteen

Use the [filtered rooted-tree induction](../dirk14-singular-tilt-independent-poles-real-order-thirteen/README.md), keeping track of occurrences of the new vector instead of silently discarding them. Terms not involving $\delta$ undergo the same reductions as there: the actual first forward mark has cost four, the cost-five terms use $f$ times affine polynomials, and at cost six the old part is $g$ times cubics. Their outputs have the same scalar and marked cancellation identities. The only changed reductions produce $\delta$ at cost six. A tree of size at most thirteen has total cost at most twelve, so each such occurrence is paired with a one-input tree context of remaining cost at most six.

For clarity, these contexts can be bounded directly. Begin at the output row $\mathbf b^\top$. Moving toward its placeholder either multiplies the row entrywise by an extended sibling's weight vector or multiplies the row on the right by $A$. At cost $j\le5$ all resulting rows lie in $\mathbf b P_j+\mathbf b gP_{j-3}$, with negative degree denoting zero. At cost six they lie in
$$
 \mathbf b P_6+\mathbf b gP_3+\mathbb R\,\mathbf b g/(c-\zeta)+\mathbb R\,\mathbf b\delta .
$$
Here juxtaposition in the row spaces means an entrywise product; $P_j$ denotes polynomial evaluations of degree at most $j$, not the quartic $P$. To see the assertion, the induction starts with the constant row. The hidden component is killed by every weighted row. In the sibling operation the first new forward mark has cost four and the first marked row has cost three, so they cannot occur together at cost six. At cost six a sibling can itself contribute $\delta$, giving exactly the last summand. The extension operation up to cost six uses just the specified six scalar and three marked left sides; its last two right sides contain a quartic divided by $c-\zeta$, which is a cubic plus a multiple of $(c-\zeta)^{-1}$. This proves the row-space bound. Pairing it with $\delta$ gives zero by the twelve linear equations and the signed-square equation. This is an exact argument on the defining real solution; the independent direct evaluation of all 20,299 trees is an additional check.

## What obstructs order fourteen at these two points

The polynomial $U-\rho V$ has nonzero value at the normalized pole $\eta/\ell$ at both representatives. This matters because the true zero-model grade-six vector $\widehat g(U-\rho V)$ comes from subtracting $\rho$ times the second displayed forward formula from the first and its scalar model (and removing the hidden correction). The already available zero-model vectors include $\widehat f P_2$. Division by $x-\eta/\ell$ now recovers $\widehat g$ itself, hence $\widehat gP_3$, and then $\delta$, as genuine zero-model vectors of grade at most six. “Zero-model” means a formal linear combination of stage weight vectors whose scalar continuous-stage polynomial is zero. The hidden correction is a genuine earlier zero-model vector as well.

If these equations extended to order fourteen, multiplication by scalar powers would require $\sum b_i\delta_i c_i^j=0$ through $j=7$; multiplying the genuine $\delta$ by the already available $gP_3$ and its one further clock multiple would require $\sum b_i\delta_i g_i c_i^j=0$ through $j=4$. Together with the **imposed** pole cancellation above, these are fourteen independent linear equations on the fourteen possible nonzero coordinates of $\delta$. Indeed a dependence before weighting has the form $p(c)+g(k(c)+z/(c-\zeta))=0$, with $\deg p\le7$, $\deg k\le4$. Four measured nodes are roots of $p$. On ten distinct rough nodes this equation, after multiplication by $Q(c)(c-\zeta)$, gives a polynomial of degree at most nine with ten roots. It therefore vanishes identically. Evaluation at $\zeta$ gives $z=0$; coprimality of $P,Q$ gives $P\mid p$. The four virtual roots and four measured roots are distinct, hence $p=0$, then $k=0$. All fourteen individual weights are nonzero. This would force $\delta=0$, contrary to its fifth-rough component. Both the span pivot and this weighted fourteen-coordinate determinant are independently enclosed away from zero.

This obstruction uses the stated chronology, mark and pole identities, nonzero span pivot, genuine measured and rough nodes, and support of $\delta$. It is **not** an exclusion of all twenty-stage tableaux. A potentially different case is $U(\eta/\ell)-\rho V(\eta/\ell)=0$, for which the argument separating $g$ and $\delta$ does not apply.

## Verification

Run **python -B replay.py** for the two real existence arguments, the physical row systems, and the all-tree checks; **python -B physjoint.py** for the starting real contractions; and **python -B export.py** for the two ordinary lower-triangular tableaux. The exact coefficients are defined by the construction and root brackets, not by the rounded output file. The root-14 residual $\mathbf b^\top C^6 A\mathbf c^{\odot6}-1/98$ is approximately $-2.02321738574\cdot10^{-9}$ and $-1.82226882533\cdot10^{-8}$ respectively; both are strictly nonzero. Requires Python 3 and python-flint 0.9.0. This is a mathematical and exact-arithmetic certificate, not a Lean-native theorem.
