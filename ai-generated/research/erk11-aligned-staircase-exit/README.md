# The first twelve rows already exclude an ordinary finish of the aligned staircase

The [real-algebraic 14/15/16 staircase](../erk11-fifteen-aligned-pair/README.md) is an exact positive weighted result. Its **first twelve** strict rows cannot be the first twelve of an ordinary seventeen-stage, order-eleven method, however the remaining five rows are chosen. We derive an explicit nominal polynomial responsibility for this fact. A separate theorem below excludes a regular four-terminal-coordinate alignment pattern, not just a particular realization. Neither result excludes all ordinary seventeen-stage methods.

Write \(\ell_k f=\int_0^1(1-X)^k f(X)\,dX/k!\), \(C=\operatorname{diag}(A\mathbf1)\), \(Y=I-C\). On the standard tree normalization the nominal derivative is \(f_t=X^{|t|-1}\); budding one root leaf multiplies by \(C\), and a new unary root over a size-\(d\) child gives \(dA\Phi_t\). In particular right multiplication by \(A\) sends an exact \(\ell_k\) read to an \(\ell_{k+1}\) read one grade lower.

## A concrete rank ten and its unique nominal alias

Use \(q_1,\ldots,q_4,\theta\) and the actual fourteen-row array of the linked construction. That proof gives \(q_1,q_2,q_3\) through eight, \(q_4=q_3Y/4\) through seven, \(\theta\) null through seven, and \(\theta_{13}=0,\ \theta_{14}=1\). The last two clocks are \(u=1,v\ne1\). For \(m=2,3,4\), the literal rows \(r_m=q_m-q_m(v)\theta\) therefore have support on the first twelve and read exactly \(\ell_m\) through seven. Also \(r_4A\) reads \(\ell_5\) through six on these twelve.

Two null rows through six on that same prefix are
\[
        \Lambda=\theta(C-vI),\qquad D=r_4Y-5r_4A .
\]
For \(\Lambda\), use the tree itself and its one-leaf graft, both of size at most seven. For \(D\), the leaf and unary operations on the exact \(r_4\) yield the same \(5\ell_5\) read. Both rows vanish in coordinates thirteen and fourteen by the displayed supports and clocks. On physical coordinates 10 and 12 their determinant is in \((-0.06128,-0.06127)\). A distinct ten-by-ten physical minor on the first ten stages is nonzero. Hence the full first-twelve physical rank through six is **exactly ten**. The rigorous interval pivots over the original defining root, with catalog indices for reproduction, are in [physical.py](physical.py).

The rank of the **joint** map
\[
 \sum_t a_t t\longmapsto
 \big(\sum_t a_t\Phi_t|_{1:12},\ \sum_t a_tX^{|t|-1}\big)
\]
is exactly **eleven**. Its projection to the second factor surjects onto all six monomials by the six bushes; the kernel in the joint image consists of the pure physical differences. On the original seven rough coordinates those differences span dimension five, as computed symbolically in the [seven-head verifier](../erk11-fifteen-aligned-pair/head_verify.py). They cannot gain any further dimension: through grade six each new high pure coordinate is a scalar multiple of the same fixed functional \(E\) of the old pure coordinates. This is the original literal head and leakage identity, not an inference from a numerical rank deficiency. Projection of this eleven-dimensional joint image to the ten-dimensional physical image now has a **one-dimensional kernel**. Its second components are precisely the nominal polynomials of tree combinations whose first twelve physical entries vanish.

Such a polynomial \(f\) satisfies \(f(0)=0\) by the true first stage. It satisfies \(\ell_2 f=\ell_3 f=\ell_4 f=\ell_5 f=0\) by the four actual first-twelve readouts above. Write \(f=XP\) with \(\deg P\le4\). These are exactly orthogonality to all polynomials through degree three with weight \(X(1-X)^2\): the four powers \(1,(1-X),(1-X)^2,(1-X)^3\) span that test space. The resulting Gram form on cubics is positive definite on \([0,1]\). A nonzero \(P\) therefore has degree four, and is unique upon making it monic. Explicitly,
\[
 f=X(66X^4-120X^3+72X^2-16X+1)/66,\qquad
             \ell_1 f=1/13860 .
\]
[scalar.py](scalar.py) verifies these five integrals exactly. So the first twelve cannot read \(\ell_1\) through six. The [positive-shift prefix theorem](../erk11-fourteen-dense-second-beta/POSITIVE-SHIFTS.md) requires the first twelve of an ordinary 17/11 method to read **all** \(\ell_1,\ldots,\ell_5\) through six, without a generic-tail assumption. This proves the claimed exclusion.

### A separate direct check at the opposite end

Keep all sixteen published rows and suppose one arbitrary seventeenth stage of clock \(x\) and ordinary output \(b\) attain eleven. If \(x\ne1\), the first-sixteen rows \(bA\) and \(b(C-xI)\) would pay, through ten, respectively \(\ell_1\) and \((1-x)\ell_0-\ell_1\); hence they would pay \(\ell_0\) there. In fact this prefix cannot pay ordinary size nine. The differences between a tree with children each of size \(\le3\) (through size eight) and its same-size bush vanish at all eight scalar sites and their clones. On rows 2–7 six such differences have full rank, verified in [physical.py](physical.py). An ordinary row through even size eight must therefore kill those six coordinates. It would have to integrate degree eight on the eight scalar sites to attain size nine. For their nodal polynomial \(N\), however, \(\int_0^1N=\ell_1(N/(1-X))=-q_1(u)N'(u)\ne0\); the quotient has degree seven and \(u=1\) is a simple, live site.

If \(x=1\), \(bY\) on the first sixteen would be an \(\ell_1\) read through ten with zero weight at the old stage sixteen, whose clock is also one. The physical grade-ten rank on the first sixteen is sixteen by an independent interval minor. The unique \(\ell_1\) is thus the literal published output, with nonzero sixteenth coordinate \(q_3(v)/(1-v)\). This too is impossible. This argument is only a second check for the fixed sixteen-stage prefix.

## A general two-null theorem on the four terminal coordinates

Let \(A\) be any strictly explicit \(n\)-row real tableau with \(n\ge4,p\ge3\). Let \(q_1,q_2,q_3\) pay \(\ell_1,\ell_2,\ell_3\) on actual trees through \(p\). Suppose:
1. The first \(n-1\) physical stages have full rank on all trees through \(p-1\). It is **not** necessary that already the flat trees have that rank.
2. The four final physical coordinates, in chronological order \(s,t,u,v\), have distinct clocks and live \(q_1\) masses.
3. On those four physical coordinates only, \(q_2=q_1Y/2,\ q_3=q_1Y^2/6\). No alignment, liveness, or clock uniqueness is required earlier.

Then the first \(n-2\) have rank **at most \(n-4\)** on the actual profiles through \(p-2\). The algebraic rank bound is also valid over any characteristic-zero field. The distinctness and mass hypotheses here concern slots, not pooled weights.

Set \(q_4=q_3Y/4\), which pays through \(p-1\). Each \(d_m=q_{m+1}-q_mA,\ m=1,2,3\), kills that grade. By the first assumption a null row is identified by its final coordinate. The [penultimate finite difference](../erk-aligned-adjoint-endpoint/README.md) uses pointwise alignment only in the last **two** coordinates, so it puts \(u=1,\ v\ne1,\ a_{v,u}=0\), and gives \(\theta_u=0,\theta_v=1,\ d_m=q_{m+1}(v)\theta\) for a single null row \(\theta\). Put \(V=1-v\), define \(z_j=(1-c_j)/V,\ R_j=q_1(v)\theta_j/q_1(j)\), and for future slots \(T_{ij}=q_1(i)a_{ij}/(q_1(j)V)\); these expressions are used only on the four live terminal slots. There \(z_u=0,z_v=1,\ R_u=0,R_v=1\). At any of the other terminal donors the three adjoints give
\[
  \sum_{i>j} T_{ij} z_i^l=(z_j^{l+1}-R_j)/(l+2),\qquad l=0,1,2.
\]
Writing \(w=z_t\ne0,1\) and using the two futures of \(t\) shows
\[
       R_t=w^2(4-3w),\qquad T_{vt}=w^2(w-1)\ne0 .
\]
All of \(\Lambda=\theta(C-vI),\ \theta A,\ D=r_4Y-5r_4A\) (with \(r_4=q_4-q_4(v)\theta\)) are first-\((n-2)\) row nulls through \(p-2\). This follows by strictness, \(a_{v,u}=0\), and the unary/leaf readouts as above. Suppose for contradiction the null space has dimension at most one.

**Regular branch \(\Lambda\ne0\).** Then \(\theta A=\beta\Lambda\). Its \(t\) component is nonzero, so \(R_t\ne0,\ B=4-3w\ne0\). Evaluating at \(t\) gives \(\beta=-1/B\). Also \(D\) is a multiple of \(\Lambda\). As \(\theta Y=V\theta-\Lambda\), expansion gives
\[
    q_4A=q_5-q_5(v)\theta+\eta\Lambda,\qquad q_5=q_4Y/5,
\]
for some \(\eta\); no full-precision exactness of \(q_5\) is assumed. In normalized units this gives
\[
 \sum T_{ij}z_i^3=(z_j^4-R_j)/5+\nu(1-z_j)R_j,\qquad
                 \nu=(w-1)/(5B)
\]
where the second equality is its value at donor \(t\). At the fourth-from-final donor put \(X=z_s,\ R=R_s\). On its three futures \(0,w,1\), the interpolant of \(R_i\) is \((1-3w)z^2+3wz\). Substitution in \(\sum T_{is}R_i=\beta(1-X)R\) gives
\[
 g=(4X+w-3w^2)R-BX^2((1-3w)X+4w)=0 .
\]
The cubic recurrence \(z^3=(1+w)z^2-wz\) on the three futures and the fourth moment give
\[
 h=15B(1+w)(X^3-R)-20Bw(X^2-R)-12B(X^4-R)-12(w-1)(1-X)R=0 .
\]
Yet \(\mathrm{Res}_R(g,h)=48X^2(X-w)^2(3w-4)(X-1)\ne0\). No division by an unknown \(R\) or by \(4X+w-3w^2\) is used. All other denominators have been accounted for.

**Singular branch \(\Lambda=0\).** This is possible a priori if an earlier clock repeats \(v\); we did not assume otherwise. Then \(\theta\) is supported at clock \(v\), \(R_s=R_t=0\), and \(w=4/3\). The nonzero \(t\) component of \(\theta A\) forces \(\theta A\) to span the putative single null. Hence \(D\) is a multiple of \(\theta A\). As \(\theta Y=V\theta\), we now get \(q_4A=q_5-q_5(v)\theta+\kappa\theta A\). The fourth moment is
\[
      \sum T_{ij}z_i^3=(z_j^4-R_j)/5+\mu\sum T_{ij}R_i .
\]
At \(t\), both sums equal \(T_{vt}=16/27\), giving \(\mu=-1/15\). At \(s\), use \(R=0\), the interpolant \(-3z^2+4z\), and the same cubic recurrence. The left side minus the right is precisely \(-X^2(3X-4)^2/45\ne0\). Thus both purported dimension-zero/one branches fail. [scalar.py](scalar.py) recomputes both branch polynomials and their factors.

For \(n=14,p=8\), if the joint physical/model rank on the first twelve through six is at least eleven, the two-null theorem forces a nonzero nominal alias by projection. The first-twelve \(\ell_1,\ldots,\ell_5\) reads required for ordinary 17/11 are then impossible: the alias is \(XP\) with \(\deg P\le4\), and those five moments test all of \(P_4\) against the positive weight \(X(1-X)\), including \(P\) itself. Dimension eleven is a **separate** premise, met by a five-dimensional pure defect space plus the six bushes. Without that premise a physical rank at most ten need not contradict all five reads. Lost first-\((n-1)\) rank, any dead terminal mass, collisions among the four terminal physical labels, or nonalignment among them are left open. An earlier dead mass or collision alone does **not** affect the general inference.

## Why another leakage on the same eight supported coordinates is not the generic cure

Suppose three size-eight outputs are supported on the same eight distinct physical scalar sites including the true origin. They are the unique interpolatory quadratures \(q_k\) there for \(\ell_k\) through degree seven. No restriction on the other (unused) physical coordinates, stage order of the seven sites, or rank-one representation of their errors is needed. Put \(N=\prod(X-c_i)\) on these sites, \(\omega_i=1/N'(c_i)\). Either \(\ell_1N=\ell_2N=0\), giving \(q_2=q_1Y/2,\ q_3=q_2Y/3\) on all the support, **or all eight sites are pointwise honest through size six**.

Indeed \(q_kY-(k+1)q_{k+1}=(\ell_kN)\omega\) for \(k=1,2\): compare moments through six and on the monic \(X^7\). For any one tree of size at most six let \(E\) be its vector of errors on the eight sites. That tree and its first two leaf increments give \(q_k C^jE=0\), \(j=0,1,2,\ k=1,2,3\). If either coefficient \(\ell_kN\ne0\), it follows that \(\omega E=\omega CE=0\). The polynomial \(H\) of degree at most seven interpolating \(E\) then has degree at most five by its leading two coefficients, and \(H(0)=0\). As each \(X^jH\) has degree at most seven, the same quadratures imply \(\ell_1(HP)=0\) for all \(P\) in the span of \(X^j(1-X)^a,\ 0\le j,a\le2\), i.e. all of \(P_4\). Take \(P=H/X\); positivity of \(X(1-X)\) proves \(H=0\). Apply this to each tree separately. The argument uses the actual single coordinate at every supported scalar site: extra physical signed outputs on equal clocks need not be interpolatory individually; a ninth distinct scalar site also escapes this dichotomy.

## Replay and boundaries

Run *from this directory* (next to the original 14/15/16 packet): \`python3 -B scalar.py\`, \`python3 -B physical.py\`, and \`sha256sum -c manifest.sha256\`. Symbolic scalar equalities, exact prior tableau identities, and rigorous interval signs play different roles. This packet proves exclusions, not an improved ordinary upper or lower endpoint.
