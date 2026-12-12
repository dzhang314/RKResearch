# Source-only CRT ingress A: recovered role and clock certification

**Unrun.** This phase uses the exact
[five-coordinate bank](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt/README.md)
and [structural norm](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division/OUTCOME.md)
from the real DIRK14 earlier-ghost, first-weighted-fourth
width-20 chart. It does not evaluate \(M,F,K\), compute
a Sylvester rank, or exclude any residue factor. It verifies
only the CRT algebra and its role coordinates.

## 1. Preserve the full factor partition without factoring it

Normalize the checked characteristic-19 structural quotient
\(n\) to monic. Put \(d=\gcd(n,n')\),
\(w=n/d\), \(s=w/\gcd(w,d)\). If an irreducible
factor has multiplicity one in \(n\), it appears once in
\(w\) and not in \(d\), so it survives in \(s\).
If it has multiplicity at least two and not divisible by
19 it appears in both \(w\) and \(d\); if the multiplicity
is divisible by 19 it is absent from \(w\). Thus \(s\)
selects exactly the multiplicity-one layer, including
possible characteristic-19 derivative degeneracy.

Let \(G=s/\gcd(s,C_0\mathcal D)\), with the same pinned,
unsimplified residue polynomials \(C_0,\mathcal D\) for
a zero proper clock and a coalescent hull. Check \(G\)
monic, square-free, degree 4788, coprime to \(C_0\mathcal D\)
and \(n'\), and check the exact complementary quotient
\(n/G\) of degree 1572, with its separate digest. This
stage constructs the semisimple algebra
\(A=\mathbb F_{19}[T]/G\).
The complementary repeated-good and clock-bad factors
remain in the input with **all** original multiplicities.
The complement is not inferred impossible. No factorization,
root enumeration, or extension field is used.

## 2. Why the coordinate ratios apply at every factor of G

At a geometric root of \(G\) all seven hull roots are
distinct and nonzero. In the formal parameter neighborhood
they lift individually by the simple-root theorem. Each
role denominator \(B_\sharp\) is a unit. As the product
of the 420 role quotients has a simple zero, exactly
one quotient vanishes there. For any of the five
weights \(g_i=1,r,u,a+b,ab\),
\[
 S_g=\sum_i g_i\prod_{j\ne i}(R_j/B_{\sharp,j})
\]
therefore has just its unique vanishing-role term left
at that parameter. The product \(S_1\) at that parameter
is nonzero. This proves \(S_1\) must be a unit in \(A\),
pointwise across **all** residue factors, not merely at
a sample factor or a generic point.

Reduce the exact five reconstructed arrays in their
pinned order. Check the gcd and full Bézout certificate
for \(S_1\) before taking any ratio. Set
\[
   r=S_r/S_1,\quad u=S_u/S_1,\quad
   \sigma=S_{\rm sum}/S_1,\quad \pi=S_{\rm prod}/S_1
   \quad\text{in }A .
\]
Verify the four cross multiplications. Check \(r,u,r-u,\pi\),
\(\sigma^2-4\pi\), \(r^2-\sigma r+\pi\), and
\(u^2-\sigma u+\pi\) for units by exact gcds with \(G\).
Any nonunit produces an exact component diagnostic and
**stops the complete phase**, not a division of \(G\)
or an exclusion of the component. In particular none of
these unit tests invokes a reduced diagonal guard.

## 3. Independent root and quartic relations in the CRT algebra

Work over \(A[X]\), where \(T\) is the parameter and \(X\)
the clock variable. Use the pinned \(W^{\rm mon}_T(X)=
[J_7(X)+T J_6(X)]/6435\).
Check its constant normalization \(-C_0\).
Independently evaluate \(W^{\rm mon}_T\) at \(r,u\)
by Horner, requiring zero in \(A\).
For the unordered pair compute a separate quadratic
Horner remainder in the free basis \(1,Y\),
using \(Y^2=\sigma Y-\pi\); require both coordinates
zero. This checks the pair root equation without
assuming either root belongs to \(A\) individually.

Form the quartic \((X-r)(X-u)(X^2-\sigma X+\pi)\)
and independently check its expanded coefficients.
Perform true **monic** long division in \(A[X]\),
requiring zero remainder, a monic complementary cubic,
and exact recombination to \(W^{\rm mon}_T\).
Check the complementary constant is a unit. No leading
coefficient or affine coordinate in \(D\) is selected.
All these identities occur in the CRT quotient ring:
their verification there is equivalent to simultaneous
verification at all simple-good factor fields.

Output exact \(G,r,u,\sigma,\pi\), with per-array and
ordered bank hashes, the quartic/complement coefficient
hashes, and the retained \(n/G\) degree and digest.
There is one proposed invocation with a **30-second**
arithmetic cap. The ground parameter operands have
degree at most 6360, with subsequent coordinate operations
modulo degree 4788. The only extended gcd is a scalar
Bézout check in the ground polynomial ring, and the
clock long division has degree at most seven.
No instruction to run, retry, or expand the numerical
scope is conferred by this draft.

Mathematical fifth descent and projective rank are governed
by the [separate later stage design](PHASE-B.md), not
an entry point in this packet.

~~~sh
sha256sum -c SHA256SUMS
bash crt_ingress.sh
~~~
