# The first response pool must be nonconstant on the regular dormant-eight chart

**Result.** In the guarded, all-live seventeen-stage ordinary ERK11 equality chart with two half-clock carriers, both genuine seventh boundaries, unequal nonendpoint widths, ten active labels and twelve active noncarrier rows, both full plateau pairs, dormant physical row 8 sharing the clock of active 9, and distinct interior nonendpoint row 10, the true first-response-pool polynomial has **degree exactly one**. The constant-pool branch allowed by the [general two-pair reconstruction](../ERK11-NONZERO-TEN-TWELVE-ACTIVE-TWO-PAIR-GATES.md) cannot occur here. In particular the next unpaid clock moment of this response is nonzero. The argument uses the [regular dormant-eight width atlas](../erk11-dormant8-regular-finite/ERK11-NONZERO-TEN-TWELVE-DORMANT8-REGULAR-FINITE.md) and signed ordinary plateau identities, not reverse ordinary order eleven. It does not rule out the affine-nonconstant chart or improve the unrestricted ERK11 interval of 17–18.

## 1. Two slope equations from the tableau

Write \(a,b\) for the left/right widths, \(d=1-b\); \(s=c_8=c_9\), \(z=c_{10}\). The second-pool line is represented by the regular cofactor polynomial \(Q\) of degree at most four. Use the left coordinate \(Y=X\) with \(w=a\), or the right coordinate \(Y=1-X\) with \(w=b\); write \(Q_w(Y)=Q(Y)\) or \(Q(1-Y)\) respectively. The true nonzero first-pool line in each own coordinate is measured up to a nonzero common response-unit conversion: physically \(P_R(1-X)=P_L(X)/\kappa\). Thus the physical pool is constant **if and only if both own-coordinate slopes vanish**. Merely requiring projective equality of the fitted lines would lose this second condition precisely when the two slopes are zero.

Here are the numerators explicitly. Let \(m=w/2\), let \(\sigma_0,\sigma_1\) be the two geometric derivative pairings on this side, and let \(q_i=[Y^i]Q_w\). Put \(K=w^3\sigma_0\sigma_1\) and
\[
 U=8\sigma_0\sigma_1 Q_w(m),\quad W=Kq_4,\quad
 T=2\big(\sigma_0Q_w(w)+\sigma_1q_0\big),\quad
 B_0=-2w\sigma_1q_0,
\]
\[
 A_0=K(q_3+3wq_4/2)+U+(\sigma_0-\sigma_1)T,\qquad Z=TA_0-WB_0 .
\]
The [sparse calibration inverse](../erk11-dormant8-neighbor-slope-atlas/ERK11-NONZERO-TEN-TWELVE-DORMANT8-NEIGHBOR-SLOPE-ATLAS.md) gives the true own line as
\[
 P_w(Y)=\frac{w}{KB_0}\big(UB_0+(Y-m) Z\big).
\]
For instance, divide \(Q_w-(U/K)Y^2(w-Y)\) by \(Y-m\); subtract the affine factor \((T Y+B_0)/K\) times \(w\sigma_0-(\sigma_0-\sigma_1)Y\). The remaining multiple of \(Y(Y-w)\) has quotient \((A_0+WY)/K\), which is the sparse inverse above. The divisor \(KB_0/w\) is nonzero from the live widths, derivative pairings, and the actual own-origin \(Q_w(0)\). This derivation does not divide by a first-pool slope, by the quartic leading coefficient, or by an unknown plateau response.

In each orientation remove the common *polynomial* content of the two coefficients \((UB_0-mZ,Z)\). This content is nonzero at every true width pair: otherwise both raw coefficients would vanish there, contradicting the measured nonzero first-pool line with live scale. Let \(A(a,b),B(a,b)\) be the two resulting slope entries, not the two intercepts. Their exact bidegrees are \((51,41),(47,43)\). A candidate with constant first pool therefore satisfies both \(A=B=0\). Everything from now on uses original, separate left and right data.

## 2. Characteristic-zero projection, including degree losses

The primitive integral \(b\)-resultant has degree 4042, below its bound \(51\cdot43+47\cdot41=4120\). It was reconstructed by deterministic CRT, **348 primes** and a 20,881-bit modulus against the 20,826-bit coefficient bound from the input coefficient one-norms. A second FLINT multivariate resultant independently checks one modular image. The exact irreducible inventory, degree raised to multiplicity, is
\[
 1^{144},\quad 4^2,4^2,\quad 8^{169},\quad 11^3,\quad
 12^2,12^2,12^{12},\quad 15^2,\quad 57^9,\quad 1762 .
\]
The factorization is checked by multiplying back to the exact resultant. Any common finite root forces the original Sylvester determinant to vanish, even if a leading coefficient vanishes there. The linear factor is \(a\), already forbidden. The eight small nontrivial fields are accounted for below. Tags distinguish repeated degree/multiplicity labels by the next monic coefficient.

| Left-width field | Removed from \(A\) over the exact field | Exact \(b\)-degrees of \(A,B\) | Simple place \((p,a)\) | Retained reduced \(b\)-degrees |
|---|---|---:|---:|---:|
| 4, tag \(-2\) | none | 40, 41 | 23, 4 | 40, 41 |
| 4, tag \(-8/5\) | \(b\) twice | 41, 43 | 17, 16 | 39, 43 |
| 8 | \(H\), thirteen times | 41, 43 | 17, 8 | 28, 42 |
| 11 | none | 39, 42 | 41, 36 | 39, 42 |
| 12, tag \(-1442/275\) | \(S=Hs\) | 41, 43 | 29, 19 | 40, 43 |
| 12, tag \(-1244/275\) | \(J_0\) | 41, 43 | 37, 7 | 40, 43 |
| 12, multiplicity 12 | \(z_D\), three times | 41, 43 | 23, 8 | 38, 43 |
| 15 | \(S-aH\) | 41, 43 | 23, 18 | 40, 43 |

Each removal means an exact monic linear gcd with the named nonzero geometric guard, after specializing over \(\mathbb Q[a]/F\) first. The definitions and nonvanishing of \(H,J_0,z_D,S,S-aH\) are in the [mixed-clock atlas](../erk11-dormant8-neighbor-slope-atlas/ERK11-NONZERO-TEN-TWELVE-DORMANT8-NEIGHBOR-SLOPE-ATLAS.md#1-earn-the-mixed-clocks-and-keep-the-actual-dormant-weight). Each retained anchor preserves its exact degree, and its whole residue gcd with the opposing polynomial is one. A chosen simple full-degree place embeds the exact \(a\)-field in \(\mathbb Q_p\). Every prospective \(b\) is integral at an extension of this place because the *retained anchor* has integral coefficients and unit leading coefficient there. A residue root in any algebraic extension would contradict the unit gcd. This accounts in particular for both exact degree losses and the opposing extra degree loss in the degree-eight row.

## 3. The degree-57 field: a full triple residue disk

Let \(F\) be the degree-57 factor and \(E=r_0\) the previously proved **nonzero geometric** first right derivative pairing (not a primitive affine intercept). For \(j=0,1,2\) the exact \(b\)-resultants \(\operatorname{Res}_b(\partial_b^j A,E)\) have degrees **768, 764, 760**, respectively. Each is exactly divisible by the whole irreducible \(F\). At the full simple \(a\)-place \((p,a)=(19,10)\) the \(b\)-degrees of \(A,B,E\) are \(41,43,6\), also giving full degrees for the differentiated anchors. In residue the entire primary gcd is \((b-3)^3\), all three complete auxiliary gcds are exactly \(b-3\), and both \(E'(3)\) and \(\partial_b^3 A(3)\) are nonzero.

These are not derivative conclusions from a coincidental modular triple point. Over the exact \(a\)-field the whole-degree norm divisibilities ensure an actual common root of \(\partial_b^j A,E\) for each \(j\). Those roots are integral and all reduce to 3. The \(E\)-root in that disk is unique since \(E'(3)\) is a local unit, hence they are the **same** exact root \(\beta\). Thus \((b-\beta)^3\mid A\) in characteristic zero. In the valuation ring the cofactor after monic division is integral, and it is a unit at every point reducing to 3 since the reduced anchor has multiplicity exactly three there. Any primary common root is integral by \(A\), reduces to 3 by the whole primary gcd, and must therefore equal \(\beta\). This forces the forbidden *exact* \(E=0\), excluding the full degree-57 branch.

## 4. The remaining degree-1762 field fails the two ordinary laws

At \((p,a,b)=(17,14,15)\) the integral degree-1762 factor retains its full degree and has a simple \(a\)-root. The genuine primitive slope polynomials keep degrees 41 and 43, and their entire reduced gcd is \(b-15\). Every candidate over this field must therefore enter this residue disk. The [ordinary plateau laws](../erk11-dormant-eight-opposite-affinity/README.md) are \(\lambda N_x=T_x\) at \(x=a,d\). They use the actual dormant mass and ordinary two-state pairings and do not divide by the slope of \(P\). The reconstructed data are
\[
 Q=(9,15,15,11,2),\quad (s,z,\rho,\eta,D_8)=(2,8,13,16,6),
 \qquad (\kappa,\lambda,\Gamma)=(10,15,8).
\]
Each division used in their evaluation has unit denominator (the source performs the divisions in the finite field). Both measured own lines are indeed nonzero constants there and both calibrated polynomial factorizations are checked. The exact necessary score pairs reduce to
\[
 (N_a,T_a,\lambda N_a-T_a)=(6,10,\mathbf{12}),\qquad
 (N_d,T_d,\lambda N_d-T_d)=(4,15,\mathbf{11})\pmod {17}.
\]
One nonzero score suffices. The earlier regular-finiteness proof used this point only for nondivisibility on the whole first-pool projectivity. Here the **complete width-field ingress** excludes every characteristic-zero candidate on the degree-1762 factor, not only this one residue. Together the three parts exhaust all factors.

## 5. A concrete next-order consequence

Let \(D\) be the monic degree-ten hull of the distinct active labels. Write \(P=P_0+P_1X\) and \(\sum_{i\text{ active},\ c_i=x} b_i F_i=\gamma P(x)/D'(x)\) with \(\gamma\ne0\) in the chosen normalization. The two half-clock carriers cancel even in this next clock moment: their actual responses agree and their ordinary weights are opposite, both facts already earned at low grade. The other inactive rows have zero response. Thus leading-coefficient Lagrange interpolation on the ten active sites gives the literal reading
\[
 \sum_{i=1}^{17} b_i c_i^8 F_i
 =\gamma\sum_{D(x)=0}\frac{x^8P(x)}{D'(x)}
 =\gamma [X^9](X^8P)=\gamma P_1\ne0 .
\]
Here \(F\) is the physical pure grade-three forward response, so this is a concrete grade-eleven stage moment (an order-twelve output test). It is *not* claimed to be paid by order eleven. Also the finite-root, coprime \(P,Q\) alternative of the general two-pair reconstruction now applies unconditionally on this chart. Other equality chronologies are untouched.

**Reproduce.** From this directory run `python3 -B replay.py` with python-flint 0.9.0 and its bundled FLINT. The script calls the repository's calibrated width/model routines by relative path and rebuilds the resultants and factorization from scratch. The neighboring stock-Lean file checks scalar slope clearing, the reflection sign, the triple-unit cofactor argument, the top moment transfer conditional on the barycentric reads, and the numerical ledger and regular obstructions. The width geometry, coefficient field transfers and characteristic-zero exclusion are mathematical with exact arithmetic replay, **not** an end-to-end Lean stage-bound theorem.

**Stronger native residue receipt.** `ERK11Dormant8PoolFibre.lean` additionally checks the five *actual* local Bézout identities: the whole primary fibre at 17, the triple primary fibre at 19 and the three auxiliary derivative fibres there. It checks bounded carry-free base-65536 encodings of the coefficientwise identities; all eleven closed statements pass the Lean kernel without axioms on each of the four stock versions. `python3 -B emit_native.py` regenerates the literal coefficients from the same width polynomials. These Bézout upper bounds do not replace the characteristic-zero auxiliary resultant proof in §3.
