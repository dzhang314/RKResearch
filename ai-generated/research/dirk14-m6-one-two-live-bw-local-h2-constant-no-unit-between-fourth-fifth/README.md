# Real DIRK14 M6 (1,2): no charged numeric zero between fourth and fifth weighted inverse debuts

**Exact scope.** Original real ordinary DIRK order 14, width 19,
full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
actual \((k,z)=(1,2)\), live numerical \(q,bw\), local actual
two-carrier \(d\), true \(f_5=4\), genuine escaping fourth,
second signed terminal quotient zero, \(h=\deg J=2\),
and nonzero constant \(u=S/J\). Then a genuine charged
numeric-zero raw cannot occur after the fourth and before
the fifth distinct nonzero weighted inverse debut.
By the separate [early zero proof](../dirk14-m6-one-two-live-bw-local-two-carrier-constant-no-early-inverse-zero/README.md)
this permits no charged zero anywhere strictly before the fifth.
A numeric unit after that fifth, affine \(u\), and higher
placements are not treated. No stage bound claim.

## 1. An actual independent degree-five zero-row read

Use the original [compensated ordinary-supported bank](../dirk14-m6-one-two-live-bw-local-cubic-ordinary-supported-reverse-charge/README.md)
and the [first-four regular atlas](../dirk14-m6-one-two-live-bw-local-h2-constant-clean-clock-head-first-four-exclusion/README.md).
In the present matched constant branch the actual \(R\) and
\(L_r\) are nonzero constants up to scalar. Thus the true
degree-five primitive error is \(\mathcal R P_3\) in the
retained bank, from \(M_6=U_r+qP_3\). The cubic-pivot
correction adds only a genuine \(\pi Nd\) multiple.
No degree-six error or higher-band equality is needed.

In units of the first nonzero weighted inverse clock,
the true first four distinct nonzero ordinary weighted
values are \(1,r,s,w\), where \(H=r^2-4r+1\),
\(s=-r(r+1)/H\).
They are all charged and regular: the only ordinarily
live neutral proper class is the clean at \(t\), excluded
in this prefix by the actual clean theorems already used
in the first-four atlas; literal origin clean lies last
and numeric inverse zero is neither type of proper debut.
All actual earlier same-clock copies match the regular
ratio, and all earlier ordinarily silent raws have no
charge. There is no genuine charged zero before the
fourth by the already paid early-zero theorem.
Use \(Z=1-t\), \(A\) the first absolute inverse clock
divided by \(Z\), \(f\) the monic fixed quintic,
\(F=f(1-ZA)\), \(\Phi=I[x(x-1)(x-r)]\),
\(q_3(x)=(x-1)(x-r)(x-s)\), and \(p_4=xq_3\).
The true charge ratio in these units is
\(\rho(x)=\Phi(1)f(1-ZAx)/F\) on these four clocks.

Suppose the alleged charged zero lies between the
fourth and fifth distinct weighted nonzero clocks.
The actual input \(\beta p_5\), \(p_5=(x-w)p_4\),
is zero through its physical row and the preceding
first four measured rows, regardless of same-clock
raws or the actual diagonal. The true degree-five
strip makes \(I p_5/\rho\) at the first four equal
one cubic, up to irrelevant common sign, whose
constant term is zero by the actual charged zero
and \(I p_5(0)=0\). Thus \(I p_5(x)/(x\rho(x))\)
at the four measured points must coincide with a
single quadratic. At the first three
\(\rho(x)=\Phi(x)\). Let \(L_w(x)\) be the unique
quadratic determined there by
\([I(xp_4)(x)-w I p_4(x)]/[x\Phi(x)]\).
Its coefficients are affine in \(w\).
The actual fourth value therefore pays
\[
 G_{\rm raw}(w)=
 F[I(xp_4)(w)-w I p_4(w)]-
             w\,\Phi(1)f(1-ZAw)L_w(w)=0 .
\]
This is the zero-row condition; it is not Fubini
for a repeatedly measured stage.

## 2. Exact removal and complete two-place coprimality

The raw last expression, as a polynomial in \(w\),
vanishes at 0 by the anchored primitives, and at each
of \(1,r,s\) by the true earlier ratio equations and
the definition of interpolation. These are four
distinct characteristic-zero values. Thus the exact
division by \(p_4(w)\) is valid, and its quotient has
degree at most five. At the actual new fourth none of
these factors vanishes.

Independently the genuine E4 is paid before the
alleged charged zero by the literal fourth-contact
proof. The polynomial
\[
 B_2(w)=
 [\Phi(1)f(1-ZAw)-F\Phi(w)]/q_3(w)
\]
is exact of degree at most two because of the same
three paid ratios. With the genuine \(\ell,k\) of
the first-four proof, the normalized actual E4 is
\[
       (\ell(w)-s) B_2(w)^2
       +[(1-k)w-\ell(w)] w F B_2(w)+k w^3F^2 .
\]
This is degree at most five; it uses the actual nonzero
\(p_4(w)\) and \(F\) when passing from the true rational
contact, not a discarded low-degree fibre.

Both backends independently carry the exact first-three
\(r,A\) atlas of the first-four proof, with its universal
degree-38 residual \(r\) polynomial, full leading and
linear \(A\)-fibre unit guards, and no new factor
removed from the earlier variables. At each of the
six fixed assignments and 228 accumulated residue
degrees per place, 5581 and 202751 give the full
degree-five leading coefficients of both new
polynomials and their gcd 1. The actual normalizing
\(\Phi,F,H,r,s\) denominators are units throughout the
finite atlas. The resultant is nonzero in
characteristic zero, so the actual finite fourth
cannot satisfy both tests. These calculations never
reduce an unknown unit-head diagonal or choose an
embedding of its fourth clock.

The standard backend uses finite fields and
polynomial gcd. Direct uses the full stdlib
degree-38 quotient, reconstructs \(A\) with exact
unit pivots, computes the two interpolation
coefficient functions independently, and uses
polynomial Euclidean unit divisions in that whole
algebra. The manifests bind all predecessor input.
No Lean or bound change.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
