# Real DIRK14 M6 (1,2): complete one-overlap exclusion with both cancellations proper

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 physical stages, full \(E_{11}\), actual M6 double gain
\(E_7\to E_8\), actual invariants \((k,z)=(1,2)\),
all numerical \(bw\) pools zero and \(F_4=U_f\).
This rules out \(h=\deg\gcd(G,S)=2,\ e=\deg\gcd(G,K)=1\)
when **both canceled clocks are proper**. It does not
address a canceled origin, other \(h,e\) or wider ranks.
The real interval remains **19–21**.

Here \(G=xD\) and \(S\) are the actual terminal scalar
and head coefficients, \(K\) is the simple eight-head
hull, and \(J_*=\gcd(G,S)\). If a head clock \(a\) is
a root of \(G\), it is nonterminal (since \(G(1)=1\)).
The genuine local terminal identity then forces
\(S(a)=0\), since the numerical head is independent
of \(U_f\). Thus the sole shared head \(a\) is one of
the two proper canceled clocks. Both its genuine
\(u(a)=0\) pole and all other affine or constant
\(u=S/J_*\) and true fifth choices are included.

The following are exhaustive alternatives at the
actual reverse-core clock \(\theta\); the original
triangle, individual signed weights and actual
\(E_8\) surplus stay as in the cited proofs.

* **\(\theta=a\).** The [same shared reverse clock](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-shared-reverse/README.md)
  has full raw signed matching, with actual
  \(f(a)\lambda+u(a)\nu=\beta_a f(a)\).
  This pays the proper sample even at \(u(a)=0\)
  and needs only four high samples.
* **\(\theta\ne a\)** and it is not a headed nongrid
  clock with nonzero individual ordinary raw block.
  The [guarded distinct clock proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-distinct-guarded/README.md)
  includes every fixed clock (including signed
  numeric-one repeats), both proper canceled
  class/ghost pivots, and any nongrid headed
  \(\theta\) with actual \(b|_\theta=0\).
  It does not infer raw zero from pooled zero.
* **\(\theta\ne a\)** is nongrid and headed with
  \(b|_\theta\ne0\) raw. The [genuine nongrid split](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-nongrid-split/README.md)
  uses the degree-six test shift only for the
  reverse cut, and the original signed \(b\)
  in the grade-eight Legendre kernel pairing.
  Its free affine bracket uses
  \(-(1-\theta)L_7'(\theta)\ne0\) only under
  the actual nongrid exclusions.

No ordinary individual sign, numerical monotonicity,
formal node equality, or unsupported equality of
\(E_8\) with its numerical subspace has been added.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The two modes verify three canonical direct
manifests and rerun the two maximal replay leaves
(the nongrid split reruns the guarded leaf).
Python-flint is required by older fixed arithmetic.
No new arithmetic or compiler is run here.
