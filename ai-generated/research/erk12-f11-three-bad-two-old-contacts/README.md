# Two retained old clocks cannot complete the three-bad eleven-row dense-six inlet

Take the physical [movable five-evaluation dense-six head](../erk12-f11-movable-three-bad-two-mode-head), with truthful sites \(0,y\), three bad sites \(a,b,c\) and pairwise independent two-mode primitive responses. The eleven old rows have physical rank eleven through size six and the safe size-seven discrepancies span \(K P_1\), where \(K\) is the monic polynomial of the five evaluated sites and \(P_j\) denotes polynomials of degree at most j. Append eight strict raw rows with the standard continuous primitive minus earlier raw evaluations plus the two actual primitive actuators. Assume distinct raw clocks and individually nonzero raw weights, and that exactly **two** raw clocks are old evaluation sites. Both of these raw rows are genuinely retained, meaning their padded rows differ from the corresponding old rows. Then **order twelve is impossible**, whether either old site is truthful or bad and in every chronological placement. No claim is made for a dead ordinary raw weight, repeated raw clocks, or different attachments.

The proof has two possible final mechanisms. In one, three successive centered primitive rows on a reduced strict block already contradict two final columns. In the other, genuine order forces all four nonzero old sites to be the roots of the monic quartic orthogonal for \(X(1-X)\) on \([0,1]\). The latter condition is incompatible with the physical moving inlet, by the existing exact 24-assignment audit; it is impossible for any head if one of those old sites is 1. The proof below does not identify a retained and an old row merely because their scalar clocks coincide.

## Algebra shared by the three chronological cases

Write \(O\) for the off-site raw slots under consideration, \(\lambda\) for the true raw weights, \(C\) for clock multiplication, \(T=1-C\), \(B\) for the strict raw block, and
\[
                         d_j=\lambda T^jB-\lambda T^{j+1}/(j+1).
\]
A profile is the ordinary rooted stage vector on these raw rows minus the evaluation of its old decoded polynomial at those same raw clocks. Its cumulative linear span through size n is denoted by \(S_n\), with the projection to the specified slots made before taking the span.

The [original covariance tests](../erk12-f11-three-bad-retained-live-closure) apply with both retained sites. Their arguments use neither avoidance nor independent scalar weights at clock coincidences: the true old rank and the safe rooted profiles give output support at the five old sites, and the bush conditions give exact scalar quadrature through degree eleven. At each shared site the scalar cardinal mass is the sum of its two physical masses, whereas the six pure actuator moments still use the actual row weights and actuator entries. There are eleven distinct potential scalar labels (five old and six off-site); degree at most ten fixes the signed cardinal masses. The larger degree-eleven identity is an additional condition and remains available in the proof.

The \(d_j\) annihilate actual profiles through size \(11-j\), and adding a leaf at the root gives \(C S_n\subseteq S_{n+1}\) for \(n\ge7\). Extending a rooted input differs from applying B to that input's profile by a column in \(S_7\): it is the evaluation of a polynomial of degree at most six with the genuine old primitive response values, plus the two corresponding actuator columns. It belongs to \(S_7\) by its two safe and two modal generators. On any retained site u, every safe size-seven profile is zero and the actual zero-mark vector is \(M_u=U_u+\mu_u\), where \(\mu_u=0\) at a truthful site. If \(M_u=0\), extending an input gives there exactly the actual raw row \(B_u\) applied to the input profile. A zero \(B_u\) then makes the original raw row literally equal to its old row.

Six off-site nodes and the safe \(K P_5\) test imply that \(d_0\) is supported on the two shared sites. The analogous \(K P_4\) tests give, on all six off-site slots,
\[
                      d_{1,i}=p/[K(c_i)N'(c_i)]
\]
with p constant and N their monic nodal polynomial. If one of those slots is terminal, its live weight and the previous \(d_0\) identity give terminal clock 1; hence p vanishes. Throughout, whenever a covector supported on the two retained sites kills profiles through size n, multiplication by C shows that a profile of size at most \(n-1\) vanishes at each of those sites whose coefficient is nonzero. This is the two-point Vandermonde test, not a pooling of physical modes.

### Ranks with compensated contacts

Use \(K=X(X-y)L,\ L=(X-a)(X-b)(X-c)\). On the six off-site stages, if both shared sites are compensated in one particular mode then the six pure equations for that mode express \(\lambda_iU_i\) by cardinal interpolation of the three old bad sources. At a retained bad site the source uses the pooled mass \(W_s\) because \(U_s=-\mu_s\) in this mode; at a truthful compensated site there is no source. In particular the polynomial \(P\) of degree at most two determined by
\[
 P(c_i)=L(c_i)\lambda_iN'(c_i)U_i,\qquad
 P(s)=-W_s\mu_s L'(s)N(s)\quad(s=a,b,c)
\]
uses the original pure conditions, even when some \(W_s=0\).

A **blind combination** means a nonzero combination of the two genuine modes whose corrected seventh profile lies in the safe \(K P_1\) on the specified off-site slots. Subtract the old degree-four cardinal lift: the actuator on those slots is then \(X(X-y)R\) with \(\deg R\le4\) and \(R(s)=-\mu_s/[s(s-y)]\) at a,b,c. On all six off-site slots the integrated Bezout interpolation of P has kernel \(K(X)[R(Y)N(X)-R(X)N(Y)]/(X-Y)\), of degree at most five in Y. Its top three vanished coefficients give \(R\perp K P_2\); evaluating at each bad site by its true signed cardinal mass gives \(R\perp K/(X-s)\). The six tests span \(X(X-y)P_5\). Testing by \((X-y)R\) and positivity of X exclude the blind mode. The two bad-site mode values at a,b ensure it could not give \(R=0\).

When the terminal is off-site at 1 and omitted from the donors under test, the same proof on the **five** remaining off-site donors uses their nodal polynomial and weight \(K(X)(X-1)\) in that integral. Its top two coefficients and three bad cardinals give \(R\perp X(X-y)(1-X)P_4\); thus \((X-y)R\) must be proportional to the single monic quintic for weight \(X(1-X)\). This prohibits two independent blind combinations. In particular the seventh-size rank is at least three on those five slots. Both arguments allow compensation of only the particular mode being tested.

For a terminal retained r=1 with the other shared site compensated, the six earlier off-site slots likewise have rank at least three, with no assumption on \(U_r\). If r is bad, the pure numerator still has degree at most two but no own-site residue equation at r may be assumed. The three highest coefficients and the **other two** bad-site substitutions give \(R\perp X(X-y)(X-1)P_4\); two independent blind modes would again be multiples of the same quintic, incompatible with their response values at the other two bad sites. If r is truthful then y=1 and there is a fourth pure source \(-\lambda_r U_r\) at r. Use denominator \((X-1)LN'\), numerator degree at most three, and the Bezout polynomial \(V=(X-1)R\), of degree at most five. Its top two coefficients and three bad substitutions give \(V\perp X(X-1)P_4\), so testing with \(R\) rules out even one blind combination by the positive weight \(X(1-X)^2\).

In these statements, growth under C of a proper space containing a full-support vector on distinct slots is strict: otherwise it is diagonal-invariant and contains all those coordinate axes, by cardinal interpolation. This applies inside the off-site coordinate subspace using K, and on a larger set containing a shared site as soon as there is a profile nonzero at that site as well.

### The common six-donor reduction

We will encounter a nonterminal shared row r, always physically penultimate to clock 1, whose own profiles vanish through ten and whose actual \(B_r\ne0\) annihilates the size-nine space of the **six** earlier donors. The ranks on those donors will be exactly 3,4,5 in sizes 7,8,9. The safe tests imply support of \(B_r\) on at least five of the donors in both applications below; hence the three annihilators are precisely \(B_rP_2(C),B_rP_1(C),B_rP_0(C)\).

Drop the last two coordinates for this calculation only. On the six earlier physical donors \(d_1\) vanishes. Thus in their strict block, conjugated by the actual raw weights, the first noncanonical row is \(e_i=-\lambda_rT_r(B_r)_i/\lambda_i\), up to the common scaling of T. The next two deviations after removing the r contribution lie in the respective constant and affine multiples of e: use \(d_2,d_3\) on the size-nine and size-eight spaces, where the r profile vanishes and the terminal coefficients vanish. Further \(B_r B_{\rm six}\) kills size eight and \(B_r TB_{\rm six}\) kills size seven, by the extension correction in \(S_7\) and the C-filtration. After scaling last T to 1, the earlier [four-slot theorem](../erk12-f12-live-four-slot-reverse-rigidity), including the [zero-entry audit](../erk12-f11-three-bad-retained-live-closure), applies. It forces \(e\propto T\) or \(e\propto T^2\) with nonzero constants. The quadratic alternative is impossible because the multiplier in the \(t^2M\) row is constant: its values in the last two columns would have to be \(2t/3\) at two distinct nonzero t. Thus \(e\propto T\).

If all six earlier donors are off-site, the safe \(K P_3\) tests express \((B_r)_i=g(c_i)/(K(c_i)N'(c_i))\) with g affine on them. This result makes their true scalar numerators \(G_i=\lambda_iK(c_i)N'(c_i)\) satisfy \(G_i T_i\propto g(c_i)\). If just five earlier donors are off-site and one is the other shared site, the safe tests on the five give a constant numerator instead. For these five use \(N_5=N/(X-1)\) and \(G_i=\lambda_iK(c_i)(c_i-1)N_5'(c_i)\); now \(G_i\) itself is constant on the five. In the latter case support at the shared site alone is excluded by a size-nine profile nonzero there. In either case barycentric interpolation of degrees at most three and the actual scalar quadrature give
\[
       \int_0^1 K(X)(1-X)F(X)\,dX=0\quad(\deg F\le3).
\]
The scalar evaluations at every old site vanish by K and an off-site terminal at 1 gives zero as well. This is the condition \(K/X=J_4\) for the positive weight \(X(1-X)\).

## Case 1: the terminal is off-site

The terminal clock is 1, \(d_1\) is supported on the two shared sites, and its nonzero penultimate coefficient forces the penultimate site r to be shared. Write s for the other shared site.

If s or r has a nonzero profile through size nine, the two-point covariance test forces \(d_1\) to be supported entirely at r. Hence r actually vanishes through size ten and is compensated, and s is the site with a nonzero profile. On the six earlier donors (five off-site and s), rank through seven is at least three: if \(M_s\ne0\), use the two safe directions and that marker; otherwise use the compensated five-site argument. Since \(B_r\) kills size nine, rank there is at most five (or r is a duplicate). A plateau of rank at most four is impossible, as the safe K would generate the five off-site coordinate axes. A plateau of rank five continuing to grade nine would also be impossible: once s has a nonzero profile, the space contains a full-support vector. Thus the six-donor reduction gives \(K/X=J_4\). For the nonsingular movable physical head the [quartic audit](../erk12-f11-three-bad-penultimate-quartic-exclusion) excludes all 24 assignments of its four simple roots.

Otherwise both shared profiles vanish through size nine and both shared sites are compensated. On the five nonterminal off-site slots \(S_7\) has rank at least three and \(S_9\) is full by clock growth. Both shared rows restricted to these off-site slots annihilate \(S_8\), since extension of any input through size eight vanishes at each shared site. If \(S_8\) is full, both restricted rows vanish; then the off-site \(d_1=0\) means the normalized strict five-slot block M obeys \(tM=t^2/2\), impossible at the last nonzero t.

Otherwise \(S_8\) has rank four, so both restricted rows lie in one annihilator line. Here \(d_2\) vanishes on the five slots since it annihilates \(S_9\); \(d_3\) restricted to those slots is in the same annihilator line for \(S_8\). Removing the two shared rows and the off-site terminal from the weighted primitive sums, then conjugating by the five actual weights and normalizing the last T to one, gives
\[
  tM=t^2/2+e,\qquad t^2M=t^3/3+A e,\qquad t^3M=t^4/4+B_0 e
\]
with constants \(A,B_0\). The last column of the first row gives nonzero e and fixes \(A=2/3,B_0=1/2\) by the next two rows. In the second-last column with clock u there is a single downstream tap, so eliminating it and \(e_u\) gives \(u^2(u-1)^2=0\), impossible. This obstruction uses actual strict chronology, not a free rank count.

## Case 2: the terminal is shared at r different from 1

The coefficient \(d_{0,r}=-\lambda_r(1-r)\) is nonzero. If \(d_{0,s}\ne0\) as well, both retained profiles vanish through ten by the two-point covariance test. Both are compensated, the six off-site rank-seven space has rank four, and by grade nine its clock multiples already fill those six coordinates. The earlier shared row \(B_s\) must annihilate them, so it is a literal duplicate.

If \(d_{0,s}=0\), the r profile vanishes through eleven and r is compensated. On the seven earlier donors the grade-seven rank is at least four: a rank loss would give a blind mode, including at s, so it would compensate s **in that mode**, and the positive six-site argument rules it out. If \(M_s\ne0\), there is a full-support vector and size ten fills all seven coordinates, forcing \(B_r=0\). If \(M_s=0\), the clock multiples of \(S_7\) already fill the six off-site coordinates by size nine. If s has a nonzero profile by size ten, that space again fills all seven, forcing \(B_r=0\). Otherwise extension at s forces its \(B_s=0\). In all these cases at least one shared stage is a literal duplicate.

## Case 3: the terminal is shared at r=1

Keep the already proved constant numerator p for \(d_1\) on the six off-site sites. Suppose first \(p\ne0\). If \(M_s=0\), the grade-seven space on those six sites has rank at least three by the compensated or fourth-source proofs above, and all six off-site directions are generated through grade ten by clock multiples with zero s component. The nonzero entries of \(d_1\) cannot annihilate them. If \(M_s\ne0\), the seven-donor grade-seven space before the terminal has rank at least three and contains a full-support vector. Since \(d_1\) kills through ten, grades 7,8,9,10 have exact ranks 3,4,5,6. The respective annihilators are \(d_1 P_3(C),d_1P_2(C),d_1P_1(C),d_1P_0(C)\) by its six nonzero off-site components. The same four-slot theorem now directly gives \(d_{1,i}/\lambda_i\propto T_i^\ell\), with \(\ell=1\) or 2. Hence \(G_iT_i^\ell\) is constant on the six off-site slots. Using \(F=K/X\), degree four, scalar quadrature and the six-node leading-coefficient sum give
\[
       0=\int_0^1 K(X)(1-X)^\ell F(X)\,dX
        =\int_0^1 X(1-X)^\ell F(X)^2\,dX>0 .
\]
No own-site primitive assumption was needed for r=1.

Thus \(p=0\), and strictness forces the penultimate s to be shared, where \(d_1\) is nonzero. Its own profile vanishes through ten and \(M_s=0\). The six earlier off-site slots have rank at least three through seven, hence ranks at least 3,4,5 through 7,8,9. The actual \(B_s\) kills size nine; if it is nonzero, these ranks must be exact. The common six-donor reduction now gives \(K/X=J_4\), impossible because 1 is a root of \(K/X\) but not of \(J_4\). If \(B_s=0\), s is a literal duplicate. This finishes all placements.

The proof does not involve a numerical exploration, a Lean theorem, or any new unrestricted stage-count bound. The original physical contribution of a retained row was kept through every rank reduction; no equality of rows has been inferred from equality of scalar clocks.

## Replay

The exact coefficient-rank and primitive-row identities, positivity controls,
Jacobi endpoint, and prerequisite four-slot and 24-assignment checks replay
over rational arithmetic. Set RK_RESEARCH_DIR to a research directory with
the prerequisite packets, or supply the prior unpublished packets as siblings.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
