# Three arbitrary coordinate deletions preserve all cubic models

**Theorem.** Let a strictly lower triangular Runge–Kutta tableau over a
field of characteristic zero have ordinary rooted order at least twelve.
Remove an optional initial block of stages of clock zero and an optional
final block of stages of clock one, then up to three arbitrary stage
coordinates. On the remaining coordinates \(N\),
\[
             \dim(E_3|_N)-\dim(F_3|_N)=4.                 \tag{1}
\]
Here restriction acts only on columns of stage values, not on the tableau.
There are no conditions on stage count, weights, repeated clocks, ranks
or terminal markers. The final block may in fact also include arbitrary
stages with zero output weight.

Here \(E_j\) is the span of Butcher weight vectors for trees with at most
\(j+1\) vertices. The space \(F_j\) is spanned by the differences of
weight vectors for trees of equal size, each multiplied by its tree factorial.
Thus \(E_3=F_3+P_3(\mathbf c)\),
where \(P_d\) denotes polynomials of degree at most \(d\).
Equivalently, if
\[
 \mathbf g\coloneqq u(\mathbf c)-\mathbf v,\qquad
                  0\ne u\in P_3,\quad\mathbf v\in F_3,
                                                        \tag{2}
\]
then at least four physical entries of \(\mathbf g\) outside the
endpoint blocks are nonzero. In particular **any** polynomial fit
of a true grade-three defect to sixteen out of nineteen positions
fails, even before excluding endpoint blocks. With clocks zero and
one at the first and last positions, a fit on fourteen out of the
seventeen middle positions is already impossible. This counts
individual positions, including zero-weight donors; a fit on just
the living positions does not qualify.

A lower-degree consequence is useful. For \(0\le d\le3\), erase the
same optional endpoint blocks, all stages at any \(3-d\) chosen numerical
clocks, and up to three further coordinate positions. On the remaining
indices the rank difference \(\dim(E_d|_N)-\dim(F_d|_N)\) is \(d+1\).
Indeed, a putative polynomial fit of degree at most \(d\) can be
multiplied by the monic hull of the erased clocks. Multiplication by
this hull sends \(F_d\) into \(F_3\), produces a nonzero polynomial of
degree at most three, and clears the erased clocks even if they are
repeated. This would violate (1). In particular the degree-\(d\) rank
difference survives any \(6-d\) middle-coordinate deletions: choose
the clocks of up to \(3-d\) of those coordinates and erase the other
three individually. The respective minimum support counts outside the endpoint
blocks are \(7,6,5,4\).

## Why three cuts suffice

Suppose instead the middle part of (2) is supported on at most three
positions. Mark them in physical order, with clocks \(x,y,z\) (write
\(r_1=x,r_2=y,r_3=z\)). If necessary add formal marks of no mass at
the end of the middle part, without changing any stage. Put
\[
 \lambda_i\coloneqq b_i g_i,\quad
 B_k(X)\coloneqq X\prod_{j<k}(X-r_j),\qquad
 L_k(X)\coloneqq(1-X)\prod_{j>k}(X-r_j)
             \quad(1\le k\le3).                         \tag{3}
\]
Before mark \(k\), \(B_k(C)\mathbf g\) is zero; after it the row
\((\lambda_i L_k(c_i))_i\) is zero. Thus strict triangularity makes
their pairing across \(A\) zero. These are the precise support
requirements: before the mark use literal values \(g_i\), not \(b_i g_i\).
At a formal mark the two supports are separated by a gap, which also
suffices. More generally the proof needs just these two vanishing
conditions at each of the three cuts and the pooled support condition
below. In particular the prefix may also contain any entries with
\(g_i=0\), and the suffix any entries with \(b_i g_i=0\).

For \(J\) the formal primitive from zero, the order conditions give
\[
 \sum_i\lambda_i Q(c_i)=\int_0^1uQ\quad(Q\in P_8),\qquad
 \sum_i\lambda_i L_k(c_i) J[B_ku](c_i)=0\quad(k=1,2,3).   \tag{4}
\]
The first identity uses \(3+8=11\). For the second,
\(A B_k(C)\mathbf g-J[B_ku](\mathbf c)\in F_{4+k}\);
the multiplier \(L_k(C)\mathbf g\) has grade at most \(7-k\).
Their entrywise product belongs to \(F_{11}\), hence has zero
elementary weight. This is precisely what permits the substitution
in the vanishing pairing. No pointwise exactness was assumed. The
grade rules follow from extension and rooted sum, or from
\(A\mathbf c^{\odot j}-\mathbf c^{\odot(j+1)}/(j+1)\in F_{j+1}\)
and the same operations on differences.

Keep the distinct clocks \(t\notin\{0,1\}\) with
\[
 \alpha_t\coloneqq(1-t)\sum_{c_i=t}\lambda_i\ne0
\]
in a set \(S\). The hypothesis gives \(S\subseteq\{x,y,z\}\).
Only these clocks contribute to (4)'s cuts since \(J[B_ku](0)=0\)
and \(L_k(1)=0\). Also
\[
 \sum_{t\in S}t\alpha_t Q(t)=\int_0^1 X(1-X)uQ\quad(Q\in P_6).
                                                               \tag{5}
\]
Write \(H\coloneqq\prod_{t\in S}(X-t)\). Hence \(Hu\) is orthogonal
to \(P_{6-|S|}\) for \(X(1-X)\,dX\). The ordinary moment matrices
of this weight are nonsingular over every characteristic-zero
field: they are rational positive definite matrices over the reals.
Consequently \(|S|\ge2\). The two monic-up-to-scale orthogonal
polynomials needed below are
\[
 D_4\coloneqq42X^4-84X^3+56X^2-14X+1,\qquad
 D_5\coloneqq132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
For any given \(S,u\), (5) fixes
\[
 \alpha_t=\frac{\int_0^1X(1-X)u(X)
                    \prod_{r\in S\setminus\{t\}}(X-r)\,dX}
                   {t\prod_{r\in S\setminus\{t\}}(t-r)} .       \tag{6}
\]

## Three effective inner clocks

Now \(x,y,z\) are distinct off both endpoints. Write
\[
 I_j\coloneqq J[X^j u],\qquad E\coloneqq I_2-xI_1,\qquad
 K\coloneqq I_3-(x+y)I_2+xyI_1 .
\]
The three cuts are precisely
\[
 I_1(x)=0,\qquad
 \alpha_x(x-z)E(x)+\alpha_y(y-z)E(y)=0,\qquad
 \sum_{t\in S}\alpha_t K(t)=0 .                             \tag{7}
\]
The first follows after cancelling the nonzero first coefficient.
A key point is that the **scalar** polynomial \(F\coloneqq XD_5\)
supplies the other two equations without an actual terminal marker.
Indeed (5) with \(D_5\) and \(XD_5\) gives
\[
 \sum_{t\in S}\alpha_t F(t)=\sum_{t\in S}t\alpha_t F(t)=0
\]
by orthogonality of \(D_5\) to \(u,Xu\). Thus either all three
\(F(t)\) vanish or none do.

If none vanish, the second cut gives \(F(x)E(y)=F(y)E(x)\),
since the same equation of (7) holds with \(F\) in place of \(E\).
The last cut puts \(K\) in the span of \(F,XF\) on these three
points; those columns are independent. Together with
\(Hu\perp P_3\), these are exactly the algebraic hypotheses of the
[shared Hankel calculation](../erk12-nineteen-aligned-earlier-localized-reconstruction/README.md#a-shared-moment-calculation-for-the-quadratic-and-cubic-fits)
and its §13 last determinant. That calculation, over characteristic
zero, rules out cubic \(u\) and also quadratic \(u\): in the latter
case \(Hu=aD_5+bD_4\) with \(a\ne0\), so \(D_4(x)D_5(x)\ne0\).
The fit may always be made monic since all cut equations are
homogeneous. If \(u\) is linear, \(Hu\) is proportional to \(D_4\);
the first cut makes the root of \(u\) equal to \(2x/3\), impossible
since \(D_4(X),81D_4(2X/3)\) have resultant \(-28898320752\).
A constant \(u\) is excluded by \(Hu\perp P_3\).

If all three \(F(t)\) vanish, let \(h\) be the monic quadratic with
the remaining two roots of \(D_5\). The space of degree at most six
orthogonal to \(P_3\) has basis \(D_4,D_5,XD_5\); \(D_4,D_5\)
are coprime, so \(u\in hP_1\). Write \(H_j\coloneqq J[X^jh](x)\).
The exact checks below give \(H_1\ne0\). Thus the first cut fixes
\(u\propto h(H_1X-H_2)\), and the second cut fails by the same checks.

## Two effective inner clocks, including collisions

Write \(a,b\) for the two distinct members of \(S\). Then
\(Hu\perp P_4\) forces \(Hu\propto D_5\); make \(u\) the monic
cubic with the remaining three roots. For this paragraph put
\[
 E_a\coloneqq I_2-aI_1,\qquad T_a\coloneqq I_3-aI_2,\qquad
 U(P)\coloneqq\alpha_a P(a)+\alpha_b P(b).
\]
For all ordered pairs of distinct roots \(a,b\), the exact checks give
\[
 I_1(a)\ne0,\quad E_a(a)\ne0,\quad E_a(b)\ne0,\quad
 I_1(a) U(T_a)-I_2(a) U(E_a)\ne0.                       \tag{8}
\]
There are only two cases for the **physical** first mark:

* If \(x\in S\), name it \(a\). Unless \(a\) recurs among \(y,z\),
  the first cut forces \(I_1(a)=0\), since \(b\) occurs among \(y,z\).
  If it recurs the list is \(a,a,b\) or \(a,b,a\).
  The second cut then forces \(E_a(a)=0\) or \(E_a(b)=0\), respectively.
* If \(x\notin S\), name \(y=a,z=b\). The second cut gives
  \(I_2(a)-xI_1(a)=0\). The third gives \(U(T_a)-xU(E_a)=0\),
  contradicting (8). This includes an arbitrary zero-output
  predecessor, an endpoint, and any ineffective first mark.

No pooling has reordered the marks. In particular a cancelling
clock never has to be assumed absent as a donor.

## A sufficient subset of the order equations

The proof uses only
294 distinct rooted-tree order equations. Let \(S_j\) denote the
bushy tree with \(j\) leaves joined to its root (\(S_0=\bullet\)).
For \(t,w\) among the eight rooted trees of order at most four, the
following list suffices:
\[
 \begin{array}{ll}
  t\#S_j, &0\le j\le8,\\
  t\#S_j\#[w\#S_k],&1\le k\le3,\quad 0\le j\le4-k .
 \end{array}
\]
Indeed the first family gives (4)'s quadrature and evaluates
\(L_k J[B_ku]\), of degree at most eight. The second family
evaluates the corresponding actual pairing since \(B_k(0)=0\).
To see equality term by term, the scalar polynomial associated to a
weight vector for \(t\) is \((|t|/t!) X^{|t|-1}\);
extension integrates it and rooted sum multiplies it. The elementary
weight prescribed by the order equation is its integral over
\([0,1]\). Thus both reads of the pairing are the same integral.
The two families have 40 and 268 distinct trees, 294 in union.
Each tree has at most two nonleaf children at its root and at most
one at every other vertex. The test is not claimed minimal.

### A five-state test family

The erasure theorem still holds if the tableau has order twelve only
on the **output component** of the following test problems. Start
at time zero with zero initial values. Use four upstream states
with triangular affine-linear equations
\(y_i'=a_{i0}(x)+\sum_{j<i}a_{ij}(x)y_j\), where the time polynomials
have degree at most six. The output derivative is a time monomial
of degree at most eleven times \(1\), one upstream state, or the
product of two upstream states. The output does not feed back.

For a tree \(\tau\) in the sufficient list, make one state for each
distinct nonleaf subtree hanging from a nonroot vertex, and use the
root as output.
For each such subtree \(v\), and for \(v=\tau\), set
\[
       y_v'(x)=x^{\ell(v)}
                 \prod_{\substack{w\text{ child of }v\\w\ne\bullet}}
                         y_w(x),                         \tag{9}
\]
where \(\ell(v)\) is the number of leaf children, and repeated
children are counted with multiplicity. The upstream equations
are affine-linear because each nonroot vertex has at most one
nonleaf child. In the second family of trees the two arms have at
most two and three nonleaf vertices, respectively. If both maxima
occur, \(t,w\) are both four-vertex chains. Their arms share the two
innermost nonleaf subtrees, of sizes two and three, so only three
upstream states are needed in that case. Otherwise at most four
are needed. The first family has at most two. Only the root of
\(w\) can acquire extra leaves upstream, at most three in addition
to its original three, giving the bound six; the output bound
eleven follows from the order cap.

At the RK stage times \(h\mathbf c\), with \(\mathbf c=A\mathbf1\),
induction on the subtree size gives the actual derivative vector
\(h^{|v|-1}\boldsymbol{\Phi}_v(A)\) in (9): a nonleaf child
contributes its stage value \(h^{|w|}A\boldsymbol{\Phi}_w(A)\),
and a leaf contributes \(h\mathbf c\). Identical subtrees thus have
identical numerical stage values and can use a shared state. The
numerical output is exactly \(h^{|\tau|}\mathbf b^{\mathsf T}\!\boldsymbol{\Phi}_\tau(A)\).
Formal integration of (9) gives \(h^{|\tau|}/\tau!\). A one-step
output error divisible by \(h^{13}\) therefore gives the individual
order equation, without mixing coefficients from different trees. All 294 equations follow over any characteristic-zero field.
Five is a sufficient dimension, not a lower bound.

## Exact arithmetic and scope

Run the existing §12–13 replay and the supplementary check:

    python -B ../erk12-nineteen-aligned-earlier-localized-reconstruction/rk17_cubic_elimination.py
    python -B exceptions.py

The second tests all ordered pairs and triples in the split reduction
of \(D_5\) modulo 113. The products in the order of (8), followed by
\(H_1\) and the second-cut left side for \(h(H_1X-H_2)\), are
\(6,106,15,79,15,57\), respectively. The roots reduce to
\(7,21,57,93,107\). The leading coefficient of \(D_5\), root
differences, roots, and all integration denominators are units there.
Thus the checks cover every characteristic-zero assignment: take a
place above 113 in the splitting field, or use symmetry of each
product over all distinct assignments. The same replay checks state
counts and the exact numerical step identity for all 294 test problems
at a rational tableau. The sufficient list includes nonlinear trees,
not just linear order conditions. This is a
written proof with exact arithmetic, not a new unrestricted stage floor
or a Lean certificate.
