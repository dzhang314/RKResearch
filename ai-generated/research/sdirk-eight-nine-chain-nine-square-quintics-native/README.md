# Neither accelerated head can be lost on an active nine-edge chain

**Native theorem.** Let \(A,b\) be an order-eight Runge–Kutta tableau over a characteristic-zero field, with at most ten stages, lower-triangular \(A\), and all diagonal entries equal to a nonzero \(g\). If a nine-edge strictly increasing path of nonzero coefficients ends at an individually nonzero weight, then the actual forward and reverse accelerated quadratic heads are both nonzero at local height three. Their three-edge coupling is nonzero as well. The theorem does **not** exclude the chain when both heads are nonzero, any eight-edge case, or any further tableau. It assumes neither positive nor everywhere nonzero weights.

The [original-row statement](../../lean/RKCert/ReviewedNative/SDIRK8NineOriginalHeadsLive.lean) uses the forward shift \(t\) and the signed reverse shift \(u\) from the actual chain. In its ordering \(0,\ldots,9\) the two head entries are at stages 3 and 6. Only the consecutive path between those two stages contributes to their three-edge coupling. No equality between raw forward and reverse weights is used.

## Two polynomials evaluated at the actual free parameter

The [physical affine theorem](../sdirk-eight-nine-chain-nine-affine-calibration-native/README.md) applies to a missing ordinary head, or to a missing reverse head **if the original pointwise vector \(b\odot D_2\) is nonzero**. Its four cases use the true local shift \(g\) or \(2g\) and the degree-three or degree-twelve diagonal equation. A quadratic opposite coordinate is left unselected on the cubic fibers; no numerical root, real embedding, or reduction modulo a prime is used. At the end, the [signed-undetected theorem](../sdirk-eight-nine-chain-signed-undetected-native/README.md) supplies the detection premise from the loss of the reverse head itself. It is not inferred for arbitrary tableaux.

On each original fiber, retain the nine distinct clocks \(c_i\); \(a\) is the site at which two original rows have been pooled. Write \(U=\{4,5,6,7,8\}\) for the five late singletons. The affine theorem recovers all nine masses \(w_i\) and weighted marks \(h_i\) as affine functions of
\[
 \theta \coloneqq \sum_i w_i c_i^8-\tfrac19 .
\]
Degree-eight quadrature exactness is **not** assumed. At an early singleton \(e_i\) is the true opening mark. For \(k=0,1\) the following physical sum vanishes at the actual \(\theta\):
\[
 \sum_{i\notin U}(c_i-c_a)c_i^k e_i^2 w_i\prod_{j\in U}w_j
 +\sum_{i\in U}(c_i-c_a)c_i^k h_i^2\prod_{j\in U\setminus\{i\}}w_j .
\]
The repeated site is removed by \(c_i-c_a\), not by equating its original marks. Each late term uses the singleton equality between the squared weighted mark and mass times weighted square. The formula never divides by an individual or pooled mass. A third centered equation at \(k=2\) is available but not needed.

Treat the discrepancy first as an indeterminate \(T\). Each term has six affine factors, so each resulting polynomial has degree at most six before any cancellation. [Seven distinct integer samples](../../lean/RKCert/ReviewedNative/MarkedNineSixSlots.lean) identify it with the archived quintic \(q_k(T)\) for every field value. The source then checks
\[
 B_0(T)q_0(T)+B_1(T)q_1(T)=1 .
\]
Both cofactors have degree at most four. [Ten distinct integer samples](../../lean/RKCert/ReviewedNative/QuinticCofactorSamples.lean) suffice for this identity of degree at most nine. Characteristic zero makes each sample grid injective. The actual \(\theta\) need not be a sample: evaluate the two polynomial identities at \(\theta\). The centered equations give \(q_0(\theta)=q_1(\theta)=0\), contradicting the unit identity.

## Original coefficient arithmetic and replay

For \(D_i=\prod_{j\ne i}(c_i-c_j)\), set \(G=\prod_{i\in U}D_i\). The [archived original square/cofactor witness](../sdirk-eight-nine-chain-lost-nine-pooled-squares/README.md) is converted to the affine-mass convention by dividing its two quintics by \(G\) and multiplying its two cofactors by \(G\). The factors of \(G\) are actual clock differences, all certified units in the [complete original clock fibers](../sdirk-eight-nine-chain-lost-physical-clocks-native/README.md). This is not a quotient by any unknown mass or by the repeated original-site gap.

The finite source generator checks 18 literal clock/mark multipliers, 14 full original square sums, and ten unit samples per fiber. The independent standard-library comparator instead expands all seven coefficients of each square directly from the true singleton formulas. It checks the vanishing sixth coefficient, both nonzero quintic leading coefficients, all ten coefficients of the unit identity, and all 22 normalized quintic/cofactor constants against the unselected original archive. Neither procedure uses a selected root or assumes that a modular calculation lifts.

Python 3.11+; the first two generation checks use python-flint 0.9.0. Run from this directory:

~~~sh
python3 -B generate.py | cmp - generator-exact.txt
python3 -B collect.py | cmp - collector-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B replay.py plan | cmp - closure.txt
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

The Lean 4.36.0 plan starts from a fresh thirteen-theorem consumer. The cold build directory must be empty, and the Mathlib path may not contain project artifacts. Earlier pinned diagnostics are retained in the transcript; none of this packet's new files requires an axiom beyond the standard Lean axioms.
