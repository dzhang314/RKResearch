# The second response pool cannot drop below degree four

**Result.** On the guarded all-live 17-stage ordinary ERK11 chart with both genuine seventh boundaries, two half-clock carriers, unequal nonendpoint widths, ten active labels and twelve active noncarrier rows, both plateau pairs full, dormant physical 8 sharing \(s\) with active 9, and active 10 at the distinct interior nonendpoint \(z\), the original second-response polynomial has **degree exactly four**. This is not the observation that \(q_4\ne0\) *if one affine calibration factor is constant*: here neither \(X_L'\) nor \(X_R'\) is set to zero. The proof does not assume the new [nonconstant-first-pool exclusion](../erk11-dormant8-nonconstant-first-pool/README.md) and does not use reverse ordinary order eleven. Together the two results force two specific next unpaid clock moments to be nonzero. The overall 17–18 interval does not change.

The regularity here includes the true geometric derivative and reciprocal ports, the live temporal/cofactor reconstruction and the already established nonzero endpoint and plateau second-pool reads. No sign is assumed for the individual ordinary weights.

## 1. Exact projection from the actual tableau

Let \(D\) be the monic hull of the ten distinct active labels. In a common nonzero normalization \(\gamma\) the original first two response measures at \(x\) are \(\gamma P(x)/D'(x)\) and \(\gamma Q(x)/D'(x)\), with \(\deg P\le1\), \(\deg Q\le4\). The [regular width atlas](../erk11-dormant8-regular-finite/ERK11-NONZERO-TEN-TWELVE-DORMANT8-REGULAR-FINITE.md) measures the actual second pool, up to a nonzero scalar, by the simultaneous cofactor vector \((q_0,\dots,q_4)\) of its three corrected scalar moments and true same-clock temporal row. It also derives the original first-pool comparison \(\Pi\) by reflecting the right fitted line into physical coordinates. Therefore any actual lower-degree second pool requires
\[
          A(a,b):=q_4(a,b)=0,\qquad \Pi(a,b)=0.
\]
The clock reflection \(Y=1-X\) does not alter the degree-four coefficient. There are **no new factor divisions from either anchor**. The raw cofactor normalization and the fitted first-pool lines use only their already live common scales. The bounds and subsequent computation therefore include cubic **and lower** specializations and allow a constant first pool.

Here \(A,\Pi\) have bidegrees \((29,25),(98,84)\). The primitive integral \(b\)-resultant has degree 4784 against its bound 4886. The exact CRT calculation uses 412 primes, with 24,721 modulus bits against the 24,671-bit coefficient bound. One modular image is independently verified by multivariate FLINT resultant, and the integer factorization is multiplied back. Its complete irreducible degree/multiplicity ledger is
\[
 1^{192},\quad 4^3,\quad 8^{208},\quad 11^4,11^4,\quad
 12^3,12^3,12^{14},\quad 15^3,\quad 18^2,\quad 36^2,
 \quad 57^{12},\quad 1751 .
\]
The original Sylvester determinant vanishes at any common affine width, whether or not a leading degree drops. The sole linear factor is the already forbidden left width \(a=0\).

## 2. Exact small fibres

In the following rows specialize *first* over the number field of the indicated monic irreducible factor, then remove from the first anchor the listed powers of exact linear gcds with a known live guard. The shared table tags are the next monic coefficient, not just a modular identifier. The guards are exactly the previously established mixed \(H, S=Hs, J_0,z_D\), \(S-aH\), and the nonzero width \(b\).

| Field | Exact removals | Exact \(b\)-degrees \(A,\Pi\) | Simple \((p,a)\) | Retained reduced degrees |
|---|---|---:|---:|---:|
| 4 | none | 24, 81 | 23, 4 | 24, 81 |
| 8 | \(H\), eight times | 25, 84 | 19, 13 | 17, 83 |
| 11, tag \(-1403/330\) | \(b\) | 25, 84 | 17, 1 | 24, 84 |
| 11, tag \(-71/14\) | none | 24, 81 | 41, 36 | 24, 81 |
| 12, tag \(-1442/275\) | \(S\) | 25, 84 | 29, 19 | 24, 84 |
| 12, tag \(-1244/275\) | \(J_0\) | 25, 84 | 37, 7 | 24, 84 |
| 12, mult. 14 | \(z_D\) twice | 25, 84 | 23, 8 | 23, 84 |
| 15 | \(S-aH\) | 25, 84 | 23, 18 | 24, 84 |

At each simple \(a\)-place the retained first polynomial keeps its exact degree, so its leading coefficient is a local unit and **all** possible \(b\) roots are integral in an extension. The whole retained reduced gcd is 1, ruling out residue roots even over an extension field. In particular the first anchor, not the dropped opposing degree, is used for integrality in the degree-eight row. No inference is made from the incidental residue \(a=1\) in the first degree-eleven row.

## 3. Three complete migrations to earlier forbidden geometric slopes

Let \(\ell_0,\ell_1,r_0\) denote the actual geometric derivative pairings, all previously proved live, not intercepts of affine fits. For each row the full width-field factor divides the **exact auxiliary resultant** of \(A\) and the stated guard. On the last row it also divides the auxiliary resultant of \(\partial_b A\) and the same guard.

| Exact \(a\)-degree | Forbidden guard | Auxiliary resultant degree(s) | Full \((p,a,b)\) | Whole primary multiplicity in \(b\) |
|---:|---|---:|---:|---:|
| 18 | \(\ell_0\) | 518 | 29, 12, 3 | 1 |
| 36 | \(\ell_1\) | 590 | 17, 16, 3 | 1 |
| 57 | \(r_0\) | 456, 452 | 17, 6, 4 | 2 |

The primary \(b\)-degrees are 25 and 84; the guard degrees are 9, 9 and 6. Each is preserved. At each simple \(a\)-place the *entire* primary gcd is the named linear factor raised to precisely the displayed power; the *entire* relevant auxiliary gcd(s) are that linear factor. For the first two rows the anchor is simple in the disk. An actual auxiliary common root exists by exact resultant divisibility with preserved leading degrees; like any primary root it must lie in the unique integral anchor disk, so the same root makes the guard zero.

For the last row the derivative of the *guard* at the residue root is a unit. Consequently the exact common roots supplied for \(A,r_0\) and \(\partial_b A,r_0\) coincide there, giving an exact double root of \(A\). The reduced \(\partial_b^2A\) is 10 at that point in the unscaled width normalization. Hence after division by the square of the monic exact factor, the cofactor is a unit everywhere in that disk: every primary root must equal the exact forbidden \(r_0\)-root. This accounts for the whole degree-57 field without inferring a multiple characteristic-zero root from modular multiplicity alone.

## 4. A regular degree-1751 fibre fails two ordinary tests

The remaining irreducible factor has a full simple place \((p,a)=(41,20)\). The entire \(A,\Pi\) residue gcd is \(b-4\), with full anchor degrees \(25,84\). Every exact candidate over that field is integral there and forced into the specified \(b\)-disk. The reconstructed physical second-pool cofactor is \(Q=(6,11,8,19,0)\) in increasing degree, and the original affine first-pool lines and calibrated cubic identities are checked directly in residue. The two widths force
\[
 (\kappa,\lambda,\Gamma,s,z,\eta)=(12,30,15,5,25,37)\pmod {41}.
\]
The [ordinary compensated two-state laws](../erk11-dormant-eight-opposite-affinity/README.md) use neither an inverse of \(q_4\) nor a guessed dormant weight. The replay checks \(\rho=-\Omega(s)/D_8\) and \(\rho Q(s)=-\int\Omega Q\) directly. With the true reconstruction, the two ordinary readings \((N_x,T_x,\lambda N_x-T_x)\) are
\[
   (22,38,\mathbf 7)\quad\hbox{and}\quad(27,11,\mathbf{20})\pmod {41}.
\]
All divisions in those readings have unit denominators. Since each exact candidate reduces to that fibre, the whole regular characteristic-zero field is excluded, not just one finite-field width. No reality inference is needed. The factor ledger is exhausted.

## 5. Consequence for the literal squared-response moment

The two half-clock carriers have equal response and opposite scalar weights, so they cancel in every clock-weighted squared-response sum; other inactive rows contribute zero. With the true \(\gamma,D\) of §1, the leading-coefficient identity on the ten distinct active sites gives
\[
 \sum_{i=1}^{17} b_i c_i^5 F_i^2
 =\gamma\sum_{D(x)=0}\frac{x^5Q(x)}{D'(x)}
 =\gamma[X^9](X^5Q)=\gamma q_4\ne0.
\]
This is a concrete grade-eleven stage moment, an order-twelve output condition for the pure grade-three forward response \(F\), not an obligation of order eleven. Together with the separate nonzero \(\sum b_ic_i^8 F_i\), it prescribes two nonvanishing clock-moment defects on this chart; no algebraic independence of the defects is asserted.

There is also a structural payoff at the eight active singletons. With \(P=p_1(X-\xi)\), the [general two-pair identity](../ERK11-NONZERO-TEN-TWELVE-ACTIVE-TWO-PAIR-GATES.md) gives \(Q(\xi)\ne0\): \(\xi\) is not a singleton and \(PB-Q^2\) is a nonzero multiple of their monic hull. Division now writes the physical singleton response as
\[
 F_x=C_3(x)+\frac{Q(\xi)}{p_1(x-\xi)},\qquad [X^3]C_3=q_4/p_1\ne0.
\]
Both the simple pole and the degree-three polynomial part are genuine. In particular any five distinct singleton clocks have the nonzero fourth divided difference
\[
 F[x_0,x_1,x_2,x_3,x_4]=\frac{Q(\xi)}{p_1\prod_{j=0}^4(x_j-\xi)}.
\]
This follows by the divided-difference recursion for the reciprocal; the cubic part contributes zero. It gives a direct interpolation test on singleton responses without solving for any plateau weights.

**Verification.** Run `python3 -B replay.py` (python-flint 0.9.0 and its bundled FLINT). The script rebuilds all factors without cached literals and uses the repository's existing width/chart routines by relative path. The portable Lean scalar file checks the top moment transfer, degree ledger and regular scores. `emit_native.py` regenerates `ERK11Dormant8QuarticFibre.lean`: eight complete local polynomial Bézout identities for all four nonsmall fields, checked by bounded, carry-free coefficient encodings. The exact tableau and number-field bridges are mathematical with exact arithmetic replay, not an end-to-end native stage exclusion.
