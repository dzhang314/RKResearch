# Real DIRK14 M6 (1,2): no charged reverse zero before the fourth distinct weighted debut

**Exact scope.** Original real width-19 ordinary order-14 lower
triangular RK with full \(E_{11}\), genuine M6 double gain
\(E_7\to E_8\), \((k,z)=(1,2)\), live numerical \(q,bw\), and
actual local \(d\) on two physical carriers. Assume \(f_5=4\)
or that \(f_5=3\) with escaping fourth. Assume the original
terminal cancellation \(h=\deg J\) is two or three, and
\(u=S/J\) is constant and nonzero. Then in the actual
cubic-compensated triangular inverse bank a nonzero-charge raw
at numeric zero cannot occur before the fourth distinct
nonzero numeric \(\beta\)-live debut. No same-clock shear
is needed. In original forward coordinates this forbids
an early-reflected ordinary-live second numeric-unit head
whose retained \(w\) is nonzero. We do not exclude later
such raws or extend the result to a nonconstant \(u\).

## 1. The early relative clocks and charge values are literal

Use the [supported-charge theorem](../dirk14-m6-one-two-live-bw-local-cubic-ordinary-supported-reverse-charge/README.md)
and the charged-third leaves
[degree two](../dirk14-m6-one-two-live-bw-local-two-carrier-charged-third-h2-constant/README.md)
and [degree three](../dirk14-m6-one-two-live-bw-local-two-carrier-charged-third-h3/README.md).
In their true normalized bank let \(T\) denote the lower
triangle, \(x=(1-c)/s_{\rm pivot}\), \(\beta\) the retained
ordinary column, and \(\mathcal R\) the charge. For the
first three distinct nonzero weighted debuts write \(a,b,z\)
in actual chronological order and set
\[
       p=x(x-a)(x-b),\qquad \phi=I p ,
\]
where \(I\) integrates from numeric zero. All three debuts
are charged. True degree-three and degree-four primitive
errors are in \(\mathcal R P_0,\mathcal R P_1\), respectively.
Both original inputs \(\beta p,\beta xp\) vanish through
the first two debuts; at the actual third their own
row advances vanish as well because its literal diagonal
is zero by the [generic compensated third theorem](../dirk-compensated-reverse-weighted-third-zero-diagonal/README.md).
This is true with additional intermediate same-clock repeats,
since they do not introduce a new nonzero weighted label.
Consequently the charge-to-weight ratios on these three
earliest representatives are a single nonzero constant
times \(\phi(a),\phi(b),\phi(z)\), each nonzero. The same
true degree-four payment says the values \(I(xp)/\phi\)
at \(a,b,z\) are those of a single affine \(\ell\).
Put \(F=(2b-a)(2a-b)\ne0\), using the two nonzero
\(\phi\)-values. Exact integration gives
\[
 \ell(x)=\frac{ab(a+b)-6(a-b)^2x}{5F},\qquad
 I(xp)-\ell\phi=-\frac{x^2(x-a)(x-b)}{10F}
                  \big[(a^2+b^2-4ab)x+ab(a+b)\big].
\]
Thus \(z(a^2+b^2-4ab)=-ab(a+b)\). The coefficient of \(z\)
is nonzero: otherwise \(a+b=0\), when this coefficient
would be \(6a^2\ne0\). The nonzero \(z\) also gives
\(a+b\ne0\). These identities are all before any
possible fourth distinct weighted scalar clock.

## 2. A zero raw pays an independent affine intercept

Suppose an actual \(\mathcal R\)-live numeric-zero raw
occurs before the fourth distinct nonzero weighted label.
If it is before the third debut, \(\beta p\) is zero
through it, and \(I p(0)=0\) makes its charge zero because
the degree-three error is one common nonzero multiple
of \(\mathcal R\) (earned from the two first debuts).
This also covers any alleged charge before the first
weighted nonzero debut. Thus the alleged raw is after
the third. Set \(p_4=(x-z)p\). The input \(\beta p_4\)
vanishes through this whole actual prefix. Since
\(I p_4=(\ell-z)\phi\) at the first three representatives,
the genuine affine error for \(T(\beta p_4)\) is
\((z-\ell)\mathcal R\) times one fixed nonzero constant.
At the alleged charged zero the primitive is zero
regardless of that raw's \(\beta\), yielding \(\ell(0)=z\).
Combining with §1, and using the paid guards, gives
\[
             3r^2-7r+3=0,\qquad
             r=b/a,\qquad z/a=3(r+1)/5 .
\]
There is no division by a suspected zero diagonal or by
a numeric-zero weight. These clock ratios are relative;
the original scale is not inferred to be fixed.

## 3. Both fixed and nonfixed absolute placements fail

Write \(v=(1,r,3(r+1)/5)\) and \(A=s_{\rm pivot}a\ne0\).
The three absolute inverse clocks are \(A v_i\).
The normalized charge profile is a common nonzero scalar
times \(\Phi(v_i)\), where
\(\Phi(x)=I[x(x-1)(x-r)]\). All three values are nonzero.
At an off-grid weighted retained raw, its own forward
clock is nonformal, and \(U_f\) vanishes there by the
original two-carrier compensation. The actual local head
amplitude equals \(-f(1-A v_i)/u\), as proved in the
[third-debut argument](../dirk14-m6-one-two-live-bw-local-two-carrier-charged-third-h3/README.md)
§2 using the original pooled identities (not a guessed
unique numeric weight). Hence any two off-grid indices \(i,j\)
must satisfy
\[
 \Phi(v_j) f(1-A v_i)-\Phi(v_i) f(1-A v_j)=0 .
\]
All \(f\)'s can be scaled to be monic, by deleting one
of the \(\binom7h\) fixed subsets from \(G=xD\).
If none of the three labels is fixed, two such comparisons
(0,1) and (0,2) are polynomials in the actual unknown \(A\)
of degree at most \(7-h\). Their top degrees are exact
and their Sylvester resultant is nonzero for every finite
fixed profile in the replay. Thus they have no common
root over any characteristic-zero extension of the fixed
coefficient field, with no assumption of reality of an
unknown lift or any discarded point at infinity.

Otherwise, if \(A v_i=Z\) is a nonzero fixed inverse label,
then \(A=Z/v_i\) is a fixed algebraic number. The replay
first checks that every such assignment has the other
two labels nonzero and off-grid; this proves there cannot
be two fixed prior labels. It then checks the one
remaining true off-grid comparison without substituting
any candidate amplitude at the fixed label. This rules
out the marked alternatives individually.

Both primes 2591 and 202751 split the six fixed Lobatto
proper roots and the two ratio roots, with distinct
simple reductions and unit leading coefficients. The
\(v_i,\Phi(v_i)\) and fixed-placement denominators are
checked nonzero at all residues. The exact degree of each
scale polynomial is checked, and standard Euclidean
resultant and direct Sylvester determinant give the same
nonzero replays. The pure intercept and third-clock
reductions can also be checked there by literal
integration, with the algebraic formulas in §§1–2
establishing their characteristic-zero version.
The direct computation assembles the scale
polynomials using independent binomial coefficients.
We test all 42 and 70 scale pairs and all 882 and 1470
marked placements per prime, respectively for two and
three cancellations. No unknown tableau coefficient is
reduced, and the earlier charged third does not rely on
this certificate. The true fourth and later weighted
positions, and any genuinely affine \(u\), are outside
scope.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
