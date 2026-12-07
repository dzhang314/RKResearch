# Same-stage exact order-three repair in finite radix

Status: independently audited written proofs and exact arithmetic replay (PASS); not a native Lean result. All three-stage tableaux below are explicit and use their row-sum abscissae. No ODE solves or new application count.

The preceding same-support order-two result concerns binary formats. Exact order three is impossible with binary coefficients even if the support and stage count are unrestricted, since the chain target is \(1/6\). Asking for exact order-three repair therefore requires a different radix. The smallest admissible integer radix is six.

The conclusion is that the order-two density result does **not** extend: even when every needed denominator is invertible in the radix ring, exact same-support repairs can remain a fixed positive distance away. In other sparse supports repairs are dense but can require very many digits. The obstruction is a combination of a unique longest chain and arithmetic constraints on units, rather than a large real Jacobian condition number.

## 1. Minimal-stage parameterization and fixed-format unit bound

For integer \(B\ge2\), let
\[
 R_B=\mathbb Z[1/B],\quad {\cal F}_{B,q}
 =\{mB^e:m,e\in\mathbb Z,\ |m|<B^q\},\quad u=B^{-q}.
\]
There are no exponent limits. A nonzero element of \(R_B\) is a unit iff its reduced numerator and denominator have prime factors only among the primes dividing \(B\). Write \(B=\prod_{\ell\in S}\ell^{\omega_\ell}\) and \(B_I=\prod_{\ell\in I}\ell^{\omega_\ell}\).

Write the three-stage strict entries as \(a=a_{21},d=a_{31},e=a_{32}\), and let \(c=d+e\) (the third row sum). Exact order three is precisely
\[
 b_1+b_2+b_3=1,\qquad b_2a+b_3c=1/2,\qquad
 b_2a^2+b_3c^2=1/3,\qquad b_3ea=1/6.
 \tag{1}
\]
These force \(a,e,b_3\ne0\), and three stages cannot have order four. If \(6\) is a unit, (1) is equivalent to
\[
 b_3=\frac1{6ae},\qquad c(c-a)=ae(2-3a),\qquad
 b_2=\frac{1/2-b_3c}{a},\qquad b_1=1-b_2-b_3,\quad d=c-e.
 \tag{2}
\]
In particular, every order-three tableau over \(R_B\) requires the three longest-chain factors to be units. Conversely, for a **rational** order-three tableau, if \(a,e\) are units of \(R_B\), the monic quadratic in (2) forces \(c\in R_B\): a prime outside \(S\) in the reduced denominator of \(c\) could not divide the numerator of the cleared monic relation. The other coefficients then belong to \(R_B\) by (2). Thus a rational three-stage order-three tableau is representable in \(R_B\) iff its first two strict subdiagonal entries are units. Equations (2) provide an exact finite search: enumerate admissible unit pairs and test the two quadratic roots and each coefficient's format membership.

Here is a useful quantitative fact for any fixed product of \(r\ge2\) nonzero factors. Suppose \(x_1,\ldots,x_r\in{\cal F}_{B,q}\), their magnitudes lie in a fixed compact subinterval of \((0,\infty)\), and their product is a fixed unit \(L\) in \(R_B\). Define the radix constant
\[
 Q_r(B)=\max_{I\subseteq S}\min\{B_I,(B/B_I)^{r-1}\}
 \le B^{(r-1)/r}<B.                                             \tag{3}
\]
Then each reduced denominator satisfies \(D(x_j)\le C Q_r(B)^q\), with \(C\) independent of \(q\). To see this, write each \(x_j\) as a signed product of the primes in \(S\) with integer exponents \(k_{j\ell}\). Its least nonnegative radix denominator exponent \(N_j\) satisfies \(N_j\le q+C_0\): if \(N_j>0\), the integer \(B^{N_j}x_j\) is the minimal-denominator numerator, hence is bounded in magnitude by the available \(q\)-digit integer. Thus \(k_{j\ell}\ge-\omega_\ell q-C_1\). The fixed product gives \(k_{j\ell}\le(r-1)\omega_\ell q+C_2\). For \(I\) the negative-exponent primes of \(x_j\), its reduced denominator is at most \(C B_I^q\), while its numerator is at most \(C(B/B_I)^{(r-1)q}\). Its magnitude bounded away from zero also bounds its denominator by a constant times its numerator. This proves (3), including empty/full \(I\).

If \(x_0\) is rational and not a unit of \(R_B\), every such admissible nearby factor differs from \(x_0\); clearing the reduced denominators gives
\[
                       |x_j-x_0|\ge c_0 Q_r(B)^{-q}.             \tag{4}
\]
Consequently:

* For any fixed rational three-stage order-three tableau and \(6\mid B\), either it already belongs to \(R_B\), in which case all its coefficients belong to the format for sufficiently large \(q\), or **every** exact three-stage same-format repair has distance \(\Omega(Q_3(B)^{-q})\). This is strictly larger than \(O(u)\). Distant repairs also satisfy the asymptotic lower bound; a nonexistent repair has distance \(+\infty\). The lower bound holds even without requiring the original zero support or signs.
* For \(B=6\), \(Q_3(6)=3\) and \(Q_2(6)=2\). Thus the first lower bound is \(\Omega(3^{-q})\), and in a product-two chart below it improves to \(\Omega(2^{-q})\). Neither is asserted to be a sharp asymptotic approximation rate.
* The difference between distance measured from the exact nominal tableau and from its independently rounded version is \(O(u)\), so these lower bounds also apply to actual repair after rounding.
* The product lemma also applies to the unique longest chain in a minimal stage-equals-order ERK, or to the two-stage order-two product \(a_{21}b_2=1/2\). In a radix with at least two distinct prime factors and \(2\mid B\), this latter chart has dense radix-ring unit pairs (unless \(b_1=0\), when it is already fixed), but a rational nonunit pair still cannot be repaired in \(O(u)\) at fixed precision. This is a nonbinary counterpart of the binary two-stage unit obstruction, not an order-existence theorem.

Over the reals the original tableau is always an \(O(u)\) correction to its rounded coefficients. The quantitative obstruction here is exclusively storage in one fixed mantissa format.

## 2. Complete radix-six classification of the sparse three-stage supports

We now take \(R_6\). At least one of the optional entries \(d,b_1,b_2\) is zero in a proper sparse support; \(a,e,b_3\) are mandatory. The following self-contained classification covers every such support, including signed coefficients and repeated or zero third clocks. No claim is made about the closure of the full-support chart.

### 2.1 Strict serial chain: \(d=0\)

Then \(e=c\ne0\) and (2) gives
\[
 e=3a(1-a),\qquad
 b_2=\frac{3a-1}{6a^2},\qquad b_3=\frac1{18a^2(1-a)},\qquad
 b_1=1-b_2-b_3.                                                 \tag{5}
\]
Since \(a,e\) must be units, \(a,1-a\) are both \(2,3\)-units. Conversely that condition suffices for (5) to be in \(R_6\).

The complete list of such \(a\) has 21 elements: the orbits of \(1/2,1/3,1/4,1/9\) under the six maps \(x,1-x,1/x,1/(1-x),x/(x-1),(x-1)/x\). For completeness, clear denominators in \(a+(1-a)=1\), then divide out the common integer gcd. The three integers are pairwise coprime, \(2,3\)-smooth up to sign, and one absolute value is the sum of the other two. If only one absolute value exceeds one, the triple is \((1,1,2)\). Otherwise the two nontrivial terms must use disjoint primes, thus are a power of two and a power of three differing by one. The equation \(3^v=2^w+1\) has \(w=1,v=1\), or \(w\ge2\) forces \(v\) even by reduction modulo four; \((3^{v/2}-1)(3^{v/2}+1)=2^w\) then forces the two factors \(2,4\), giving \(8,9\). For \(2^w=3^v+1\), \(w\ge2\) forces \(v\) odd modulo four, hence reduction modulo eight forces \(w=2\), giving \(3,4\). There are exactly these four primitive triples. Taking their signed placements gives exactly the stated orbits.

Thus all same-chain-support exact \(R_6\) tableaux belong to a finite list. They are closed even in the unrestricted-mantissa limit. The nonnegative cases are precisely
\(a\in\{1/3,1/2,2/3,3/4,8/9\}\); the first has \(b_2=0\), and the other four have all three weights positive. Their clocks lie in \([0,1]\). All 21 are finite-digit (for some \(q\)).

A concrete positive bounded-clock example, exactly of order three over the reals, is
\[
 a=3/5,\quad d=0,\quad e=18/25,\quad
 (b_1,b_2,b_3)=(79/324,10/27,125/324).                         \tag{6}
\]
It is not in \(R_6\). The closest allowed \(a\) from the list is \(2/3\) at distance \(1/15\), giving a lower bound on the maximum absolute coefficient change for every same-support radix-six repair. That bound is attained by \(a=e=2/3,d=0,b=(1/4,3/8,3/8)\): all other absolute coefficient differences are smaller. These coefficients fit three base-six significant digits. **The exact minimum nominal absolute distance is \(1/15\) for every \(q\ge3\)**, with no convergence even as \(q\to\infty\). Sign restrictions are unnecessary for the lower bound, and the attaining repair preserves them.

### 2.2 Zero first output: \(b_1=0\)

Here both other outputs are nonzero. The first three moment equations require
\[
 t=2a-1\ne0,\quad c=\frac12-\frac1{6t},\quad
 b_3=\frac{3t^2}{1+3t^2},\quad b_2=\frac1{1+3t^2}.               \tag{7}
\]
For example, integrate \((x-a)(x-c)\) exactly using the two output nodes to obtain the expression for \(c\); coincident nodes would contradict the second moment. Formula (7) shows \(t\) is a unit, and so is \(1+t=2a\). Since \(b_3\) is a unit, \(1+3t^2\) must also be a unit. Hence \(-t\) is in the preceding 21-element list, with one additional test on \(1+3t^2\). Checking those rational values leaves exactly \(t\in\{1,1/3,-1/3\}\). The corresponding triples \((a,c,e)\) are \((1,1/3,2/9),(2/3,0,1),(1/3,1,2)\), with \(d=c-e\), outputs given by (7). All have \(d\ne0\); the first is the only all-nonnegative one. There is no same-support density here either beyond the three listed tableaux.

### 2.3 Zero middle output: \(b_2=0\), \(d\ne0\)

Now the moment equations force \(c=2/3,b=(1/4,0,3/4)\), and the remaining condition is merely
\[
                 ae=2/9,\qquad d=2/3-e.                        \tag{8}
\]
Any nonzero real \(a\ne1/3\) parametrizes such a fixed-support real tableau. Every unit \(a\) of \(R_6\) gives an exact \(R_6\) tableau by (8). The positive units \(2^m3^n\) are dense in \((0,\infty)\): the ratio \(\log 2/\log 3\) is irrational by unique factorization, and the additive group generated by these logarithms has arbitrarily small positive elements by the pigeonhole principle. Integer multiples of such elements approximate any real logarithm. Negative signs are obtained by reflection. The map (8) is continuous away from zero, so the exact \(R_6\) tableaux are dense in this entire real support chart, preserving the nonzero signs for close approximations. Interior positive bounded-clock constraints are preserved too. Since each radix-ring approximant has finitely many digits and formats are nested, the minimum same-format distance tends to zero. There is no asserted exponential convergence; (4) now applies with \(r=2\).

If \(d=0\) is also imposed, only \(a=1/3\) remains, already included in (5). The case \(b_1=b_2=0\) is impossible by (1). These observations complete the proper-support classification.

## 3. Precision sparsity, exact finite-format example, and generic rates

The density in §2.3 is not a usual small-ulp approximation guarantee. Take a fixed bounded magnitude interval away from zero and \(k=|S|\) distinct radix primes. The number of \(q\)-digit units in this interval is \(O(q^{k-1})\). Indeed each negative exponent is \(O(q)\) by the least-denominator argument in §1, and each positive exponent is also \(O(q)\) since the total logarithm of the magnitude stays bounded. Once the exponents for \(k-1\) primes are fixed, the remaining exponent lies in an interval of bounded length (from the two magnitude bounds). This count uses distinct rational values, not their redundant mantissa/exponent representations.

Therefore in a compact bounded three-stage coefficient box with the mandatory factors away from zero, (2) allows at most \(O(q^{2(k-1)})\) exact three-stage \(q\)-digit tableaux. Each unit pair determines at most two roots, hence at most two tableaux. In the zero-middle-output chart the count is only \(O(q^{k-1})\). The counts are upper bounds; no full-support density or sufficient rate follows from them.

For any nondegenerate two-parameter real chart containing a positive-area region in the \((a,e)\)-plane (or nonempty interval of \(a\) in (8)), these counts imply the following necessary approximation rates. A union of boxes of radius \(\epsilon\) about the possible unit parameters covers area at most \(C q^{2(k-1)}\epsilon^2\) (length at most \(C q^{k-1}\epsilon\)). Distance in those parameters is a lower bound for the full coefficient distance. A sufficiently enlarged compact box contains all close repairs, while repairs outside already have a fixed positive distance. Thus the worst-case minimum coefficient distance on the region is at least \(c q^{-(k-1)}\) at every sufficiently large \(q\). Moreover for any \(\eta>0\), take \(q_j=2^j\) and neighborhoods of radius \(q_j^{-(k-1)-\eta}\). Their measures are summable, so almost every parameter is eventually outside them, by the elementary summable-measure lemma. The format sets are nested; for \(q_{j-1}\le q\le q_j\), the distance at \(q\) is no smaller than at \(q_j\). Hence almost every parameter has minimum distance \(\Omega(q^{-(k-1)-\eta})\) for sufficiently large \(q\). This is a measure-theoretic lower bound, **not** a lower bound for every rational parameter, nor a matching upper bound. In radix six the worst-case lower is inverse-linear in the number of digits, despite the exponentially small unit roundoff.

A positive rational target within the dense chart, with clocks strictly between zero and one except the first, is
\[
         a_0=5/12,\quad e_0=8/15,\quad d_0=2/15,\quad
         b=(1/4,0,3/4).                                        \tag{9}
\]
Neither \(a_0\) nor \(e_0\) is a unit. An exact finite-format minimum of the maximum absolute coefficient distance can be computed without floating arithmetic. For \(q\ge2\), the candidate \(a=1/2,e=4/9,d=2/9\) fits the format and has distance \(4/45\). Every better candidate has \(a,e>1/6\) and \(d>0\), and its maximal distance is \(\max(|a-a_0|,|e-e_0|)\), since \(d-d_0=-(e-e_0)\). If \(a=2^m3^n\), the least radix denominator exponents of both \(a,e\) are \(\le q\). By (8), \(e=2^{1-m}3^{-2-n}\), so necessarily
\[
                    -q\le m\le q+1,\qquad -q\le n\le q-2 .
\]
Enumerate this finite integer box, testing \(a,e,d\) for actual \(q\)-digit membership and retaining the least exact distance. This proves the finite minima in the replay, not merely a heuristic unit search. The range of \(a\) confines the successful \(n\) for each \(m\) to length \(O(1)\).
Also, in this positive region \(a>1/3\); if its reduced denominator is a power of two it is \(\le2^q\), and if a power of three it is \(2^m/a\le6\cdot 2^q\). A denominator using both primes would force \(a\le1/6\). Hence the nonunit rational \(a_0\) gives the explicit lower \(\delta_q\ge 2^{-q}/72\) (the initial radius also exceeds this lower bound for distant repairs).

The replay obtains these exact minima at selected digit counts:
| \(q\) | nominal absolute minimum | closest \(a\) |
|---:|---:|---:|
| 2,3 | \(1/30\) | \(4/9\) |
| 4,5 | \(7/240\) | \(32/81\) |
| 6,8 | \(8/1215\) | \(27/64\) |
| 12,16,24,32,48,64 | \(37/61440\) | \(8192/19683\) |
| 96,128 | \(22669238058443520664/44314690598262505479645\) | \(984770902183611232881/2361183241434822606848\) |

The last distance is approximately \(5.12\cdot10^{-4}\), still very large relative to \(6^{-128}\). The finite plateau and analytic density are compatible and no asymptotic rate for this particular rational target is inferred from the table.

## Scope of the accuracy conclusion

The same-format obstruction can be completely independent of roundoff conditioning over the reals. Restoring a real nominal method changes rounded coefficients by \(O(B^{-q})\), yet exact finite-radix repairs may cost a much larger amount, or never approach that method. Here even small, positive, bounded three-stage tableaux exhibit both phenomena. Neither classification nor finite-format distance claims anything about the actual error of an approximate stored tableau, arithmetic execution, or generic higher-stage methods. The full-support closure is not settled by this argument. The mechanism is a single exact product/order condition combined with the remaining low-order moment equations, and complements rather than duplicates the unrestricted-stage radix ceiling and added-stage correction library.

## Exact replay

Run `node verify.js > actual.json && cmp actual.json expected.json`. The standalone integer/rational replay checks all four order equations; the finite unit-equation sweep is a check on the separate analytical classification, not its completeness proof. It verifies 33,282 signed unit pairs, all 21 serial and three zero-first-output cases, 882 zero-middle-output unit examples, 26,244 unit-pair quadratic discriminants (1,625 rational roots), exact fixed-product denominator inequalities in seven radices, and the two nominal distance examples including all 14 finite-format minima. The counts in the general-radix replay are not a census of practical tableaux. No floating-point arithmetic is used for decisions.
