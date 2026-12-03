# The actual pooled masses and quadratic marks on the nine-clock fibers

**Native result.** Under the [physical nine-clock theorem](../sdirk-eight-nine-chain-lost-physical-clocks-native/README.md), a lost forward accelerated head forces all **nine pooled weights** and all **nine pooled first weighted marks** to lie on one explicit affine family over the corresponding exact scalar fiber. Its parameter is not an arbitrary formal variable substituted for an order condition: it is the actual eighth quadrature discrepancy. The reflected conclusion holds if the rear head is lost **and the original vector \(b\odot D_2\) is nonzero**. Three centered, weight-cleared square identities hold on each of these actual families. No individual or pooled weight is divided out.

The [public endpoint](../../lean/RKCert/ReviewedNative/SDIRK8NineOriginalAffineFit.lean) assumes order eight over a characteristic-zero field, lower triangularity, common nonzero diagonal, at most ten stages, and a nine-edge path ending at a nonzero weight. It makes no existence assertion on a fiber and does not itself exclude either head loss. The [written square-resultant exclusion](../sdirk-eight-nine-chain-lost-nine-pooled-squares/README.md) is separate: its two quintics and Bézout coefficients are not checked by this native packet.

## Why there is only one parameter

Write \(c_i\) for the nine distinct retained abscissae. At the repeated abscissa \(a\), pool the two original masses, weighted marks and weighted squares separately; elsewhere each pooled quantity is its singleton value. Call the resulting vectors \(w,h,v\). The known ordinary moments run through degree seven only. Define
\[
 \theta \coloneqq \sum_i w_i c_i^8-\frac{1}{9}.
\]
On each original algebra, the finite arithmetic certifies two nine-vectors \(u,d\). Their moments through degree eight are \(1/(k+1)\) and \(\mathbf 1_{k=8}\), respectively. Thus \(w\) and \(u+\theta d\) have all nine moments equal. The retained clocks are distinct, so the cardinal polynomial at each one recovers its mass. This proves \(w=u+\theta d\) without assuming exactness in degree eight.

Among the four positions of the opening block, three are singletons. At such a position \(i\), the true original read gives
\[
  h_i=e_iw_i,\qquad e_i=g^2+i\,t(2g-t).
\]
In the ordinary orientation this comes from \(D_2=2Ac-c^2\); in the signed orientation it is an equality of weighted original stage entries. It is not simplified by cancelling \(w_i\). Two more exact vectors \(m,n\) have six zero moments each and agree with \(e_i u_i,e_i d_i\) at these three positions. Consequently, \(h-(m+\theta n)\) is supported on at most six known labels and annihilates all monomials through degree five. The six cardinal tests give \(h=m+\theta n\).

## The squares that are paid

For each of the five late singleton labels, \(w_i v_i=h_i^2\), even when \(w_i=0\). At each of the three early singletons, one also has \(v_i=e_i^2w_i\). No such formula is asserted for the doubled label. For \(k=0,1,2\), center the true weighted-square moment at that label:
\[
  \sum_i v_i(c_i-c_a)c_i^k=0.
\]
Multiply by the product of the five late masses. The doubled label drops out; for a late \(i\), retain the other four masses and replace the product \(w_iv_i\) by \(h_i^2\). The native result gives these three literal identities at the actual value of \(\theta\). No moment of a first or a squared marked vector was invented by pooling.

## Replay

The generator uses Python 3.11+ and python-flint 0.9.0. Its 432 finite controls are 72 power transitions, 30 moments and six opening reads per original fiber. The separate standard-library replay directly integrates the degree-eight cardinal polynomials, parses all native affine vectors, and tests the calibrated families also at a value of \(\theta\) giving a zero late singleton mass.

~~~sh
python3 -B generate.py | cmp - generator-exact.txt
python3 -B collect.py | cmp - collector-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B replay.py plan | cmp - closure.txt
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

The Lean 4.36.0 source plan starts from the separate thirteen-endpoint consumer; its Mathlib path must not contain project artifacts, and the build directory must be empty. The source hashes pin all new generic and physical proofs as well as every numerical page. Earlier known compiler output is preserved in the recorded full transcript.
