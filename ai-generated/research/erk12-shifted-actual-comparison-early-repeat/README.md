# The shifted three-profile obstruction tolerates earlier actual old mates

This extends the [shifted actual comparison obstruction](../erk12-shifted-actual-comparison-plain-fifth) to **two possible earlier repeats**, of two distinct nonzero original old comparison labels. A repeat here means a genuine scalar row sharing an older history's clock, not equality of their rooted profiles or of their normalization ratios. We prove equality of the ratios at any repeat that could interrupt the first six distinct comparisons. The argument uses the original primitive on the true earlier histories. It does not posit a repeated-node quadrature weight, or fuse the output weights at these rows.

## Precise actual hypotheses

Use all actual hypotheses of the shifted comparison lemma except its first-six distinctness guard. There are at most two effective nonorigin old histories included as comparisons, both before the scalar receivers; their labels are distinct and nonzero. Every other old nonorigin read is removed by a genuine old correction. The scalar labels are distinct; a repeated label in the comparison list can therefore occur only when an actual scalar mate matches one of those older clocks. Each such nonzero label can repeat at most once. There is only one possible compared zero. The actual terminal spike and discarded endpoint remain excluded from the comparison list. In particular at least six distinct labels remain and the true primitive is strict.

On each participating history \(i\), \(\gamma_i\) is its live ratio, actual scalar or genuine old comparison. On the **same true input vectors** \(R_j\) for \(j=0,1,2\) and the four pure columns, the values are
\[
             R_j(i)=Y_i^j/\gamma_i,\qquad (Y^k)_i=Y_i^k,
                  \quad 1\le k\le4 .
\]
The actual \(\gamma_i(LR_j)_i\) and the actual
\(\gamma_i((LY^k)_i-Y_i^{k+1}/(k+1))\) are evaluations of common polynomials of degree at most three. The corrections for omitted effective old nonorigin histories similarly have genuine primitives with plain cubic cofactor, and both returned and original values are as in the shifted lemma. They vanish on compared histories, with any terminal-only value immaterial. All these inputs vanish on literal old origins. These conditions do not assume any additional actual stage-order property at a repeated comparison.

## Genuine difference at the first unequal ratio

Remove any previous repeats whose ratios agree: each tested input (including the actual old corrections) has the same value on that pair, so its earlier coefficient sum is assigned to the strictly older representative. This reindexing of tested reads preserves strictness and does not delete the actual scalar row from its quadrature.

Let a later comparison \(i\) have the same nonzero label \(r\) as earlier representative \(i_0\), with a different live ratio. For each tested input \(W\), use the exact difference
\[
 D(W)=\frac{\gamma_i(LW)_i-\gamma_{i_0}(LW)_{i_0}}
                   {\gamma_i-\gamma_{i_0}}.
\]
Equality of the original cofactor polynomial at that one label gives
\[
 D(R_j)=0,\qquad D(Z)=0\text{ for every omitted-old correction }Z,\qquad
                     D(Y^k)=r^{k+1}/(k+1).
\tag{1}
\]
The earlier actual coefficient support is strictly before \(i\). The correction tests kill the omitted old coefficients, and the literal old-origin values contribute zero. Thus with at most three earlier distinct compared histories, the three reciprocal tests force all its coefficients on them to vanish by evaluation of \(1,Y,Y^2\). This contradicts \(D(Y)=r^2/2\ne0\).

The input profile at the repeated row itself, on the whole tested frame, is the sum of \(\gamma_{i_0}/\gamma_i\) times the older profile and \(1-\gamma_{i_0}/\gamma_i\) times the **formal honest** profile at \(r\). That last profile has \(Y^k=r^k\), \(R_j=0\) and zero old corrections. This exact rewriting of earlier input columns does not add a physical stage or assign this profile a quadrature weight.

## First unequal repeat after four distinct comparisons

Write \(E_4\) for the earlier four distinct labels' nodal and
\[
                  N_j=\sum_{p=1}^4 \gamma_pY_p^{j+1}/E_4'(Y_p).
\]
The three equations for \(R_j\) in (1) now give the actual coefficients of \(D\) on those histories as \(\lambda\gamma_p/E_4'(Y_p)\). Since \(D(Y)\ne0\), \(\lambda\ne0\). Put \(\nu=1/\lambda\). The four exact pure tests in (1) give
\[
                  N_{k-1}=\nu r^{k+1}/(k+1),\quad 1\le k\le4.
\tag{2}
\]
If a second unequal repeat with label \(s\ne r\) occurs before the next distinct comparison, its (1) now has the first four representatives plus the extra honest-profile column at \(r\). Its pure equations would be
\[
            s^{k+1}/(k+1)=aN_{k-1}+b r^k .
\]
By (2), the values \(s(s/r)^k\) for \(k=1,\ldots,4\) would be affine in \(k\). Their second difference is \(s(s/r)^k(s/r-1)^2\ne0\). Hence any intervening second mate has equal ratio and is rerouted to its older representative.

Take the first new distinct clock \(y\) after these rows. Write \(E_5=(Y-y)E_4\) for the actual first five distinct representatives and \(M_j=\sum_5\gamma_iY_i^{j+1}/E_5'(Y_i)\). Use their actual leading cofactor covector through the primitive. The correction tests kill omitted old coefficients. The true \(R_j\) tests leave on the first four representatives only \(\alpha\gamma_p/E_4'(Y_p)\), plus a coefficient \(\beta\) on the honest profile at \(r\). Strict support stops before \(y\). By (2) the true pure reads give
\[
 \frac{M_k}{k+1}=\alpha N_{k-1}+\beta r^k,\qquad
 M_k=r^k(A+(k+1)\beta),\quad A=\alpha\nu r,\quad 1\le k\le4 .
\]
The nodal identity \(M_{k+1}-yM_k=N_k\) then gives, for \(n=k+2\) with \(k=1,2,3\),
\[
  n\big[(r-y)A+(nr-(n-1)y)\beta\big]=\nu r^2 .
\]
This is a polynomial of degree at most two in \(n\) equated to a nonzero constant, with zero constant on its left, at three distinct values. Its difference from the right cannot vanish at all three. This excludes the first unequal repeat after four distinct comparisons, including \(y=0\) and signed masses.

## First unequal repeat after five distinct comparisons

The first five representatives already existed before this repeat; any earlier repeats have equal ratios and can be rerouted. Let \(x\) be the fifth **distinct** label. As in the original five-row leading comparison, strictness and the actual three \(R_j\) force
\[
        M_k=(k+1)\lambda(M_k-xM_{k-1}),\quad 1\le k\le4 .
\tag{3}
\]
By (1), a mismatch at old \(r\ne0\) would also give
\[
              r^{k+1}/(k+1)=a M_{k-1}+bM_k,\quad 1\le k\le4,
\tag{4}
\]
since the general \(R_j\)-annihilator on five distinct points has normalized affine numerator. The old \(r\) belongs to the first two representatives, so \(x\ne r\).

If \(x=0\), at most one of \(M_1,\ldots,M_4\) can be nonzero by (3), leaving an adjacent pair of those four zero in (4). If \(x\ne0,\lambda=0\), use \(M_1=M_2=0\). At \(\lambda=1/3,1/4,1/5\), the singular (3) followed by its earlier equations gives \(M_0=M_1=0\). Each branch contradicts (4). For \(\lambda=1/2\), the genuine moments are \(M_0=0\) and \(M_1=C,M_2=3xC,M_3=6x^2 C\). Equations (4) successively give \(bC=r^2/2,\ aC=r^3/3-3xr^2/2\), and require \(r^2((r-2x)^2+2x^2)/4=0\). This is impossible over the reals.

In every other case all the moments are live by (3) and (4). For \(n=k+1\), put \(L(n)=(a+bx)\lambda n-a\). Then \(M_{n-1}L(n)=\lambda x r^n\). Comparing successive equations gives
\[
 n\lambda L(n)=(r/x)(n\lambda-1)L(n-1)\quad(n=3,4,5).
\]
The difference is quadratic at most, so it is identically zero. Its constant term forces the constant and linear coefficients of \(L\) to coincide. This common coefficient is nonzero by the live right hand side. The leading term forces \(r/x=1\), contrary to \(x\ne r\). Thus this repeat too must have equal ratios.

## Finish by the same true quadrature

The first six distinct representatives now have strictly causal tested reads, with previous equal-ratio repeats assigned to their earlier representatives. Thus the original first-five/six nodal proof applies. The branches leading to inverse-square, inverse-clock and affine-over-clock ratios propagate as in that proof along the **full** actual chronological comparison list. At a first proposed new deviation, all prior histories, including the repeats with equal ratios, meet the older pure/reciprocal identity. Establish the primitive polynomial on four already known distinct nonzero representatives. This is enough to exclude a deviation regardless of whether its label is new. No later repeat is inserted into a distinct-node Vandermonde argument.

All actual scalar ratios except the single last contact obey the propagated profiles (at every nonzero site). No scalar weight is merged or altered. Their true terminal-spike-safe polynomial test \(T^3(T-1)(T-k)^2\) is zero by the original nodal sum but has strictly negative continuous integral. Therefore permitting earlier actual old mates cannot rescue this reciprocal through-five branch. The proof does not apply to more than two included old labels, a repeat of the fifth distinct label, or absence of the three true profiles.

## Replay

Python 3 and SymPy. The script checks the full-support nullspace dimensions, exact new-site and real half-case equations, recurrence polynomial, and strict terminal-safe integral. The evaluations for the six-distinct remainder are in the original shifted packet.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
