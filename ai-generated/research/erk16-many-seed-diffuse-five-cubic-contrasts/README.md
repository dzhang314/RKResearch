# No five-contrast remainder in the diffuse many-label ERK16 chart

**Theorem.** In the real original 25-stage order-sixteen [diffuse many-label chart](../erk16-many-seed-diffuse-fifth-fit/README.md), with \(f_8=9\), zero first seed, original rank-seven \(L_6\), \(n\ge15\) quadratic-seed labels, and the extra offseed row meeting at least two clocks and reaching the original nonunit live zero-seed sites \(J\), there are at least six distinct numerical contrast labels. This covers the previously allowed five-label case even when the original origin is dead and offseed. It uses no left masks or bound beyond the original reverse ports. It does not claim an exclusion of six or seven labels.

The [cubic-degree theorem](../erk16-many-seed-diffuse-cubic-base/README.md) gives that the actual rank-three base \(Q_0\) has degree exactly three. Use the same actual contrast \(\mathbf V=Y\mathbf b\odot Q_0(\mathbf y)-\mathbf d\odot Y B_0(\mathbf y)\). Its moments are the real integrals against \(YQ_0\) through multiplier degree eleven. Its actual reverse identities against any multiplier of degree at most one hold at each \(J\)-site, since the scalar input \(YRQ_0\) has degree at most five and the seed multiplier \(YR B_0\) at most three, with \(L_5=D_5\). In particular at the physically latest contrast \(a\), and the physically latest of a different clock \(b\), actual strictness gives
\[
 I_{0,a}(YQ_0)=I_{0,a}(Y^2Q_0)=I_{0,b}\bigl(Y(Y-a)Q_0\bigr)=0 .
 \tag{1}
\]
For the third identity every later true contribution with clock \(a\), including repeated physical occurrences, is killed by \(Y-a\). Neither numerical order nor distinctness of the physical contrast sites is presumed. The two selected numerical clocks are nonzero because they belong to \(J\).

## 1. The normalized cubic and the monic divisor

Put \(s=b/a\), so \(a\ne0\), \(s\ne0,1\). The first two stops in (1), scaled by \(Y=aX\), put the normalized degree-three polynomial in the span of the two weight-\(X\) Jacobi polynomials
\[
 J_2(X)=10X^2-12X+3,\qquad J_3(X)=35X^3-60X^2+30X-4 .
\]
Indeed these are independent and each is orthogonal to \(1,X\) for that weight, in the four-dimensional polynomial space through degree three. The remaining stop on the two basis polynomials is respectively
\[
 \frac{s^2(s-1)^2(4s-3)}2,\qquad
 \frac{s^2(s-1)^2(5s-2)(7s-6)}6 .
\]
The common factor \(s^2(s-1)^2\) is nonzero. If \(s=3/4\), the first displayed value is zero but the second is nonzero: both \(5s-2=7/4\) and \(7s-6=-3/4\) are nonzero. The relation (1) would therefore force the cubic coefficient to be zero, contrary to the actual degree. Thus \(p=4s-3\ne0\). After making \(Q_0\) monic, the normalized expression is
\[
 Q_0(Y)=\frac{a^3}{105p}
       \left(3pJ_3(Y/a)-(5s-2)(7s-6)J_2(Y/a)\right).
 \tag{2}
\]
All occurrences of \(1/a\) inside the parentheses are cleared by \(a^3\). The only parameter-dependent denominator of the resulting coefficients is \(p\), which was earned nonzero.

If there are five true numerical contrast labels, let \(Z_5\) be their monic nodal polynomial. The scalar moments tested with \(Z_5Y^j\), \(0\le j\le6\), give orthogonality of \(Z_5Q_0\) to these seven powers for weight \(Y\) on \([0,1]\). It is nonzero of degree eight, and hence is in the span of the two monic weight-\(Y\) Jacobi polynomials of degrees seven and eight. It is also divisible by
\[
                    H(Y)=(Y-a)(Y-sa)Q_0(Y),
 \tag{3}
\]
because both distinct labels are actual contrasts. If a root of \(Q_0\) happens also to be a contrast, the product \(Z_5Q_0\) retains each multiplicity; no coprimality with \(Z_5\) is used.

## 2. Exact remainder rank and exclusion

The replay constructs the two Jacobi polynomials by rational Rodrigues and checks their weighted moments. Divide each by the monic divisor (3) in the polynomial variable \(Y\) over \(\mathbb Q(a,s)\). Each resulting coefficient vector has length five. Clearing the denominators by multiplication by \(p^{n-4}\) in the column from degree \(n=7,8\) is valid: each monic reduction step introduces at most one further factor of \(p^{-1}\), and at most \(n-4\) steps are needed to get below degree five. The remainder rows thus become polynomials in \(a,s\), and this clearing does not change rank at a true candidate because \(p\ne0\). The ten two-by-two minors have a common factor \(p^3\); the replay divides it out by exact polynomial divisions. This too is a nonzero factor at every candidate.

Index the reduced minors in lexicographic order of their two row indices by \(0,\ldots,9\). The replay computes six exact characteristic-zero resultants in \(a\), on pairs \((0,1),(0,2),(1,2),(7,8),(7,9),(8,9)\). Their degrees in \(s\) are respectively \(234,230,221,161,152,140\). Their exact monic gcd is \((s-3/4)^{16}\). Every common zero of the minors forces all six resultants to vanish, including if an eliminated degree drops at a specialization (the determinant specializes and an actual common root is still sufficient). But \(s=3/4\) was just excluded. Thus the nonzero hull cannot have the required remainder kernel, and five contrasts are impossible.

Consequently \(v\) is six or seven and the disjoint physical count \(m+h+v+1\le25\) again gives \(m+h\le18\). Under \(m\ge15,\ h\ge2\), the case \(m=15,h=3\) still permits \(v=6\); this argument does not close it. The proof uses exact characteristic-zero arithmetic, no reduction of unknown tableau coordinates, and no Lean formalization claim.
