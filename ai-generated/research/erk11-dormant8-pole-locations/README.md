# The true response pole avoids the active clocks, scalar endpoints and carrier

**Result.** In the guarded both-new, all-live, ordinary seventeen-stage ERK11 chart with two half-clock carriers, ten active labels and twelve active noncarrier rows, two full plateau pairs, dormant physical **8** sharing \(s\) with active 9, and distinct nonendpoint outer row 10, let \(P=p_0+p_1X\) and \(Q\) be the actual common-normalized response pools. The genuine pole \(\xi=-p_0/p_1\) avoids all ten distinct active labels, both scalar endpoints, and the physical carrier clock \(1/2\). This rule excludes five actual coincidence branches, not a presumption that the clock order is monotone. It preserves the actual *original* plateau data in both orientations; no reverse order eleven is used. The overall real interval remains 17–18.

## 1. The physical pole and two independent anchors

The [nonconstant-first-pool proof](../erk11-dormant8-nonconstant-first-pool/README.md) makes \(p_1\ne0\); the [two-pair identity](../ERK11-NONZERO-TEN-TWELVE-ACTIVE-TWO-PAIR-GATES.md) makes \(Q(\xi)\ne0\). The eight singletons already have live \(P\) at their labels. The only active clocks still allowed to be poles by that identity are the plateaus \(a,d=1-b\), even after \(Q(a),Q(d)\ne0\) is known. The half-clock \(1/2\) is distinct from every active clock on this regular chart by the [central/plateau half-clock](../erk11-q10-dormant8-half-clock-aliases/ERK11-NONZERO-TEN-TWELVE-DORMANT8-HALF-CLOCK-ALIASES.md) and [calibrated singleton half-clock](../erk11-q10-dormant8-calibrated-carrier-clock/ERK11-NONZERO-TEN-TWELVE-DORMANT8-CALIBRATED-CARRIER-CLOCK.md) exits. The present argument rules out a **pole** at each of these three clocks and at both scalar endpoints \(0,1\). In particular it does not reuse an active-clock alias exit as a pole exit.

Keep the live primitive cofactor vector and the two actual calibrated affine first-pool lines of the [regular atlas](../erk11-dormant8-regular-finite/ERK11-NONZERO-TEN-TWELVE-DORMANT8-REGULAR-FINITE.md). Write their polynomial coefficient pairs as \((L_0,L_1)\) in \(X\) and \((R_0,R_1)\) in \(Y=1-X\). Their common content divisions are legitimate because the unprimitive pair is a live scalar times a nonzero actual affine line. The actual response-unit conversion is nonzero, so \(\xi=x\) requires the **two** simultaneous width equations
\[
                 L_0+x L_1=0,qquad R_0+(1-x)R_1=0.
\]
The associated projectivity alone would not record a fixed pole. For \(x=a\) only the right anchor has further common factors of earlier live guards, namely a \((3,2)\) part of \(S-aH\) and a \((10,7)\) part of the actual left derivative pairing \(\ell_1\). For \(x=d\) only the left anchor loses factors, once from width \(b\) and then the \((11,10)\) right derivative pairing \(r_1\). For \(x=1/2\) neither loses a factor. The two scalar endpoint anchors and their complete field checks are given in §5. The replay checks these exact polynomial divisions in their true normalizations. In particular no ordinary weight, plateau \(P\), or first-pool slope is divided out to obtain these equations.

## 2. Full characteristic-zero width projections

Call the surviving left/right anchor polynomials \(X_0,Y_0\). The replay computes each primitive integer \(b\)-resultant by deterministic CRT with a Sylvester-row one-norm height bound. One modular image is independently checked with a multivariate resultant. The entire irreducible factorization is multiplied back to the reconstructed integer determinant. Any actual common affine width is a root of that determinant even if \(b\)-leading degrees drop.

| Proposed pole | Bidegrees \(X_0,Y_0\) | Exact degree, bound | Height bits; CRT primes, modulus bits |
|---|---|---:|---:|
| \(a\) | \((52,41),(35,34)\) | 3155, 3203 | 16218; 271, 16261 |
| \(d\) | \((40,31),(47,44)\) | 3175, 3217 | 16088; 269, 16141 |
| \(1/2\) | \((51,41),(47,43)\) | 4054, 4120 | 20705; 346, 20761 |

The factor degree/multiplicity inventories are
\[
\begin{aligned}
 a: &1^{108},4^2,4^2,8^{130},11^2,12,12,12^9,15,57^6,1480,\\
 d: &1^{96},4^2,4^2,8^{130},11,12^2,12^2,12^{12},15^2,57^6,1448,\\
 1/2: &1^{144},4^2,4^2,8^{169},11^2,12^2,12^2,12^{12},15^2,57^9,1785.
\end{aligned}
\]
The linear factor is the forbidden left width \(a=0\) throughout. For each row below, specialize first over **the exact** left-width number field and remove only the listed exact linear factors of the live guard from \(X_0\). Here \(S=Hs\), and the nonzero \(H,J_0,z_D,S,S-aH\) are the [mixed-clock values](../erk11-dormant8-neighbor-slope-atlas/ERK11-NONZERO-TEN-TWELVE-DORMANT8-NEIGHBOR-SLOPE-ATLAS.md). Tags distinguish small factors of equal degree by their next monic coefficient.

| Proposed pole | Field degree (tag if needed) | Guard removals | Exact \(b\)-degrees | Simple \((p,a)\) | Retained reduced degrees |
|---|---|---|---:|---:|---:|
| \(a\) | 4, \(-2\) | none | 40,32 | 23,4 | 40,32 |
| \(a\) | 4, \(-8/5\) | \(b\) twice | 41,34 | 17,16 | 39,34 |
| \(a\) | 8 | \(H\) 13 times | 41,34 | 17,8 | 28,34 |
| \(a\) | 11 | none | 39,33 | 41,36 | 39,32 |
| \(a\) | 12, \(-1442/275\) | \(S\) | 41,34 | 29,19 | 40,34 |
| \(a\) | 12, \(-1244/275\) | \(J_0\) | 41,34 | 37,7 | 40,34 |
| \(a\) | 12, multiplicity 9 | \(z_D\) three times | 41,34 | 23,8 | 38,34 |
| \(a\) | 15 | \(S-aH\) | 41,34 | 23,18 | 40,34 |
| \(d\) | 4, \(-2\) | none | 30,42 | 29,8 | 30,42 |
| \(d\) | 4, \(-8/5\) | \(b\) twice | 31,44 | 17,16 | 29,44 |
| \(d\) | 8 | \(H\) ten times | 31,44 | 17,8 | 21,43 |
| \(d\) | 11 | none | 30,43 | 41,36 | 30,43 |
| \(d\) | 12, \(-1442/275\) | \(S\) | 31,44 | 29,19 | 30,44 |
| \(d\) | 12, \(-1244/275\) | \(J_0\) | 31,44 | 37,7 | 30,44 |
| \(d\) | 12, multiplicity 12 | \(z_D\) three times | 31,44 | 23,8 | 28,44 |
| \(d\) | 15 | \(S-aH\) | 31,44 | 23,18 | 30,44 |
| \(1/2\) | 4, \(-2\) | none | 40,41 | 23,4 | 40,41 |
| \(1/2\) | 4, \(-8/5\) | \(b\) twice | 41,43 | 17,16 | 39,43 |
| \(1/2\) | 8 | \(H\) 13 times | 41,43 | 17,8 | 28,43 |
| \(1/2\) | 11 | none | 39,42 | 41,36 | 39,42 |
| \(1/2\) | 12, \(-1442/275\) | \(S\) | 41,43 | 29,19 | 40,43 |
| \(1/2\) | 12, \(-1244/275\) | \(J_0\) | 41,43 | 37,7 | 40,43 |
| \(1/2\) | 12, multiplicity 12 | \(z_D\) three times | 41,43 | 23,8 | 38,43 |
| \(1/2\) | 15 | \(S-aH\) | 41,43 | 37,8 | 40,43 |

The complete retained residue gcd is **1** at each place, not just missing a chosen linear root. The retained first anchor preserves its exact degree and has integral coefficients there; hence all prospective right widths are integral and cannot escape to another residue extension. Any opposing further degree drop is retained. The rows with “none” are genuine exact leading drops, not artificial specialization assumptions.

## 3. The three degree-57 fibres are not inferred from modular multiplicity

All use the full simple place \((p,a,b)=(17,6,4)\). Select the stated anchor \(A\in\{X_0,Y_0\}\) and forbidden geometric guard \(E\). Over the exact \(a\)-field each of the resultant degrees in the table corresponds to \(\operatorname{Res}_b(\partial_b^j A,E)\), in order beginning at \(j=0\). Every one is divisible by the **whole irreducible degree-57 factor** of that branch.

| Pole | Selected \(A\) | Forbidden \(E\) | Auxiliary degrees | Whole primary gcd power | Selected anchor multiplicity | \(E'(4),\partial_b^mA(4)\) |
|---|---|---|---|---:|---:|---:|
| \(a\) | \(Y_0\) | \(r_0\) | 600, 596 | 2 | 2 | 11,9 |
| \(d\) | \(Y_0\) | \(r_0\) | 786, 782, 776 | 2 | 3 | 11,15 |
| \(1/2\) | \(X_0\) | \(\ell_0\) | 880, 873, 874 | 3 | 3 | 9,4 |

The primary gcd is exactly the displayed power of \(b-4\); each whole auxiliary gcd is exactly \(b-4\). The degrees of both original anchors and of the guard (6 for \(r_0\), 9 for \(\ell_0\)) are preserved. This earns the exact derivative degrees in characteristic zero. In the first row the degree-34 leading coefficient is multiplied by 34 on differentiation and drops modulo 17; this causes no loss, because the guard retains its degree and makes every auxiliary root integral. The exact degrees and divisibility of the exact auxiliary resultants give an actual characteristic-zero common root for each derivative and guard. All those roots are integral and in the same residue disk; the guard is simple there, so all are one and the same exact root \(\beta\). Consequently the exact selected anchor contains \((b-\beta)^m\) for the stated **selected** multiplicity \(m\). It is three rather than two in the \(d\)-row, even though the primary gcd has power two. Dividing out this exact monic power leaves an integral cofactor with unit value throughout the residue disk. Thus every primary common root, being forced to that disk, equals \(\beta\), where the already-live geometric guard is zero. This is an exact transfer, not an inference of characteristic-zero multiplicity from a residue zero.

## 4. The surviving large fields fail genuine ordinary marks

The final place in each branch has full \(a\)-factor degree, simple \(a\)-root, both full \(b\)-degrees and the **whole** primary gcd \(b-b_0\). Thus one integral residue disk contains every possible right width over that embedded exact left-width field. The true [signed ordinary two-state tests](../erk11-dormant-eight-opposite-affinity/README.md) are \(\lambda N_x=T_x\) at each original \(x=a,d\). They are evaluated with the actual dormant diagonal, true point moments and calibrated factorization. Neither dividing by \(P(a)\) or \(P(d)\), nor dividing by an individual pair weight, is necessary.

| Pole | Entire field degree | \((p,a,b)\) | True \(Q\) ascending coefficients | \((\lambda,N_a,T_a,N_d,T_d)\) | Original left/right residuals |
|---|---:|---:|---|---|---|
| \(a\) | 1480 | 29,13,8 | 3,18,15,24,19 | 16,13,5,2,26 | \(0,\mathbf6\) |
| \(d\) | 1448 | 67,52,2 | 57,30,39,31,31 | 39,18,27,12,66 | \(\mathbf5,0\) |
| \(1/2\) | 1785 | 41,4,15 | 10,3,19,8,12 | 19,36,36,33,36 | \(\mathbf{33},\mathbf{17}\) |

The replay checks \(P\) is linear, vanishes at the proposed pole, and \(Q\) there is nonzero. It independently computes the literal \(\rho=-\Omega(s)/D_8\), verifies \(\rho Q(s)=-\int\Omega Q\), and evaluates the normalized cubic factorizations and width scales. Every denominator used for the displayed mark is a local unit. The first case has an opposing anchor derivative zero in residue; no inference requires its derivative. The second has \(b=2\) in residue, so a calibrated midpoint is at an opposite scalar endpoint there. The genuine compensated ordinary scores use no inverse of the singleton hull at either scalar endpoint and are valid through this place; they do not infer an exact endpoint alias. It is specifically the **opposite** actual ordinary mark that rejects each plateau-pole branch. Both marks work at the half-clock place. The residues reject the entire fields, not just those three numerical width samples.

## 5. The two genuine scalar endpoint poles

These are **first-pool** endpoint zeros, not the previously excluded second-pool or affine-correction endpoint zeros. At 0 the two raw equations are \(L_0=0,,R_0+R_1=0\); as right-anchor factors remove a \((2,2)\) part of \(S\) and an \((8,7)\) part of \(\ell_0\). At 1 the equations are \(L_0+L_1=0,,R_0=0\); from the left anchor remove \(b\) once and \(r_0\) of bidegree \((11,6)\). These exact factor removals use only nonzero geometric quantities.

| Proposed pole | Bidegrees \(X_0,Y_0\) | Exact degree, bound | Height bits; CRT primes, modulus bits |
|---|---|---:|---:|
| \(0\) | \((51,41),(37,34)\) | 3203, 3251 | 16355; 273, 16381 |
| \(1\) | \((40,33),(47,43)\) | 3229, 3271 | 16500; 276, 16561 |

The zero-endpoint inventory is the same as for pole \(a\) except for degree **1528** in place of 1480. The one-endpoint inventory is the same as for pole \(d\) except for degree **1502** in place of 1448. In both cases the linear factor is again \(a=0\). For pole 0 the complete small-factor table is exactly the same as the pole-\(a\) table except that the degree-11 row gives *retained* degrees \((39,33)\), with no residue drop. For pole 1 the exact small-factor table reads:

| Field degree (tag if needed) | Guard removals | Exact \(b\)-degrees | Simple \((p,a)\) | Retained reduced degrees |
|---|---|---:|---:|---:|
| 4, \(-2\) | none | 32,41 | 23,4 | 32,41 |
| 4, \(-8/5\) | \(b\) twice | 33,43 | 17,16 | 31,43 |
| 8 | \(H\) ten times | 33,43 | 17,8 | 23,43 |
| 11 | none | 32,42 | 41,36 | 32,42 |
| 12, \(-1442/275\) | \(S\) | 33,43 | 29,19 | 32,43 |
| 12, \(-1244/275\) | \(J_0\) | 33,43 | 37,7 | 32,43 |
| 12, mult. 12 | \(z_D\) three times | 33,43 | 23,8 | 30,43 |
| 15 | \(S-aH\) | 33,43 | 23,18 | 32,43 |

Again the whole retained gcd is 1 with preserved exact anchor degree. The two degree-57 fields have complete primary gcd \((b-4)^2\) at \((17,6,4)\), and the selected anchor has multiplicity exactly two there. For pole 0 choose \(Y_0\), guard \(r_0\); the two exact auxiliary degrees are **612, 608**, and \(\partial_b^2 Y_0(4)=14\) in residue. For pole 1 choose \(X_0\), the same guard; the exact degrees are **618, 614**, and \(\partial_b^2 X_0(4)=7\). Each whole auxiliary gcd from the selected anchor or its first derivative is \(b-4\), the relevant exact width factor divides both auxiliary resultants, and the guard derivative is 11. The pole-0 derivative leading coefficient drops modulo 17 just as for pole \(a\); the intact guard handles integrality as in §3.

The two remaining whole fields have full degrees and a simple \(a\)-root at the following complete places. Their entire primary gcd is the indicated linear root. The true \(P\) there is linear and actually vanishes at the named endpoint, with \(Q\) there nonzero. No endpoint \(P\) is inverted.

| Pole | Entire field degree | \((p,a,b)\) | True \(Q\) ascending coefficients | \((\lambda,N_a,T_a,N_d,T_d)\) | Original left/right residuals |
|---|---:|---|---|---|---|
| \(0\) | 1528 | 41,31,39 | 12,11,40,3,3 | 25,21,8,11,0 | \(\mathbf{25},\mathbf{29}\) |
| \(1\) | 1502 | 47,15,36 | 33,23,11,25,26 | 30,8,18,24,35 | \(\mathbf{34},\mathbf{27}\) |

## 6. Ordered chart conclusion

All five factor ledgers are exhausted. In particular both pooled signed carrier feeds at the physical plateaus are nonzero, and the relative location of the first-pool pole with respect to physical \(0,1/2,1\) is strict. The [causal carrier read](../erk11-dormant8-carrier-shear/README.md) gives a finite real signature atlas: for a fixed clock ordering, the pole must lie in one of the open consecutive intervals cut out by the ten active labels and physical \(0,1/2,1\), including the two unbounded intervals. This is at most fourteen charts for each ordering. The actual late-minus-early signed feed determines the unique active-clock gap by its only possible break in alternation (the normalized last-site sign distinguishes the two exteriors). The physical thresholds further cut that gap. The remaining open intervals are neither asserted to have solutions nor excluded.

### An open ordered sign gate at each literal plateau

Let \(D_s\) be the monic hull of the eight singleton labels, and \(B_{\rm pool}\) the third-response profile in the same normalization \(\gamma\) as \(P,Q\). The true two-state identity is
\[
 PB_{\rm pool}-Q^2=\lambda_0 D_s,\qquad
 \lambda_0 D_s(\xi)=-Q(\xi)^2 .
\]
At a full plateau label \(x\), write \(i,j\) for its two physical stages and \(f=F_i\), \(g=F_j\). Then, by the actual weighted determinant,
\[
 b_i b_j f g\,D'(x)^2(f-g)^2=\gamma^2\lambda_0 D_s(x).
\]
The [true carrier-row difference](../erk11-dormant8-carrier-shear/README.md) has \(A_{16,i}=\alpha b_i f,\ A_{16,j}=\alpha b_j g\) with nonzero \(\alpha\); row 2 contributes neither coefficient. Thus the completely cleared magnitude identity is
\[
 A_{16,i} A_{16,j}\,D'(x)^2(f-g)^2 D_s(\xi)
 = -(\alpha\gamma Q(\xi))^2 D_s(x).
\]
All squared factors shown here are strictly positive in the ordered chart. Therefore the two **separate** late-carrier inputs from the pair at \(x\) have the **same sign exactly when an odd number of the eight singleton clocks lies strictly between \(x\) and \(\xi\)**. This condition on individual feeds is stronger than alternation of the pooled signed row. If the number of singleton clocks between \(a,d\) is odd, exactly one plateau's inputs have the same sign and the other has opposite signs. If that count is even, the two plateau sign patterns must agree (both same-sign or both opposite-sign). These are genuine open sign exclusions over an ordered field, with no use of monotone physical chronology or of positive weights. They are invariant under the carrier shear, since it scales both inputs by the same nonzero factor.

**Replay.** `python3 -B replay.py` rebuilds all five integer determinants without saved factors and verifies every width branch, with `--side L`, `--side R`, `--side H`, `--side 0`, and `--side 1` for individual runs. Requires python-flint 0.9.0. The stock Lean core checks the paired-root algebra, exact degree ledgers and ordinary residues; `emit_native.py` regenerates 22 complete local polynomial Bézout identities, checked by carry-free integer encodings. The actual tableau and characteristic-zero transfers are mathematical with exact computational certificates.
