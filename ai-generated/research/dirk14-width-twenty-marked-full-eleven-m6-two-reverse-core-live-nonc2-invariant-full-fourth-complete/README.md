# M6-double, two reverse cores: complete non-C(2) invariant third, full fourth

**Scoped theorem.** In the real ordinary twenty-stage order-fourteen tuple \((13,15,17,18,19,20)\), with two reverse invariant directions, live numerical \(q\)-pools, non-\(C(2)\), \(z=2\), and \(F_3=U_f,\ f_4=4\), there is no tableau. This closes the final split shared-clock anomaly of the [local reduction](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-nonc2-invariant-full-fourth-local-reduction/README.md). Together with the previously excluded rank-three fourth, every non-\(C(2)\) invariant third at forward rank two is impossible. The moving third with missing fourth remains separate. No unrestricted stage-count increase is asserted.

## 1. The actual two primitive moments

Use the genuine product \(q\odot h\in M_7^0=U_r+q\mathcal P_3\) of §1 of the local reduction, obtained because \(h,Ch\) are both grade four and \(E_5+CE_5=E_6\). Its exact signed pool transform yields \(H_s+SP=0\) with \(P\) cubic dividing the degree-seven terminal polynomial. The latter has seven distinct nonzero real roots and \(H_s(1)=1\). Every live head-pool label has \(P(x)\ne0\).

Only the actual shared ordinary/head \(\sigma\)-fibre of the second reverse core can have an anomalous projected contrast \(\Theta=P(C)\beta-g\). The local reduction makes all other nonzero numerical contrast inputs clean, base-live and head-dead. There is a first such other clean at a nonzero proper root \(a\) of \(H_s\), with \(a\ne\sigma\) and \(P(a)\ne0\). Any earlier anomalous input is at \(\sigma\); the split chronology places only its first local peer before \(a\).

Use
\[
                   Z=(C-\sigma I)\Theta,\qquad
                       B(x)=(x-\sigma)P(x).
\]
This is a genuine grade-four compensated input, because the scalar \(B\) has degree four and both \(h,Ch\) have grade four. It vanishes throughout the strict prefix of the first other clean \(a\), regardless of the anomalous input at \(\sigma\). Its commutator \(CT-TC-T^2\) belongs to projected \(F_6\): the original grade-four primitive and subsequent advances cost at most six, and the omitted \(U_f=F_3\) correction advances into \(F_4\). Thus the commutator is zero at the first nonzero \(Z\)-input (head-dead \(a\)), making its actual diagonal zero. The two true primitive outputs of \(Z,CZ\) there, whose scalar degrees are four and five, have pure errors in projected \(F_5,F_6\) and zero current output. Consequently
\[
                        \int_0^a B(x)\,dx=
                          \int_0^a xB(x)\,dx=0 .
\tag{1}
\]
This is local causality and the true low-degree primitive bank, without assuming that the second \(\sigma\)-peer has already occurred.

As in the previous gate, define the degree-six and degree-seven polynomials orthogonal to \(\mathcal P_5\) for weight \(1-x\) by
\[
                 K_6=(L_6-L_7)/(1-x),\qquad
                 K_7=(L_7-L_8)/(1-x).
\]
They span the genuine terminal pencil. The actual root \(a\ne0\) of its degree-seven member has \(K_6(a)\ne0\) by consecutive coprimality, verified exactly in the replay. The monic-normalized member is proportional to \(K_6(a)K_7-K_7(a)K_6\). Put
\[
                 F_a(y)=
              \left.\frac{K_6(a)K_7(x)-K_7(a)K_6(x)}{x-a}
                       \right|_{x=a y}.
\]
The quotient is exact and its degree is six at the guarded actual parameter \(a\ne0,K_6(a)\ne0\).

## 2. A proper shared root: the quartic divisor is impossible

First suppose \(\sigma\ne1\). A shared grid label is a root of \(H_s\) in this case. It is not a root of \(P\), because its head pool is live. Therefore \(B=(x-\sigma)P\) is a quartic divisor of \(H_s\) with distinct roots; also \(B(a)\ne0\). Its scaled polynomial \(B(a y)\) divides \(F_a(y)\). The two remaining roots of that degree-six quotient are distinct real roots \(r,s\). Thus, up to a common nonzero scale, \(F_a(y)=(y-r)(y-s)B(a y)\), and (1) makes \(B(a y)\) orthogonal to \(1,y\) on \([0,1]\).

Define the exact degree-five divided-difference primitive polynomial
\[
                  Q_a(z)=\int_0^1
                       \frac{F_a(y)-F_a(z)}{y-z}\,dy .
\]
The integrand is an ordinary polynomial in \(y,z\). At \(r,s\), the root equation gives
\[
                Q_a(r)\ \propto\ \int_0^1(y-s)B(a y)\,dy=0,
                  \qquad Q_a(s)\ \propto\ \int_0^1(y-r)B(a y)\,dy=0.
\]
Thus \(\gcd(F_a,Q_a)\) has degree at least two.

The new exact check over \(\mathbb Q[a]\) gives subresultant degrees \(6,5,4,3,2,1,0\) for these two polynomials. At the actual \(a\), their leading degrees six and five both persist because \(a,K_6(a)\ne0\); hence a gcd of degree at least two would make every coefficient of the first and zeroth subresultants zero. The gcd of those coefficient polynomials, after removing only rational scalar constants, is
\[
                           a^{36}(K_6(a)/2)^6
\]
up to monic normalization. It cannot vanish at that actual clock. Independently the direct mode forms the Sylvester coefficient matrix by actual multiplication columns, computes two different ten-by-ten minors and takes their exact rational polynomial gcd; removal of only factors of \(a K_6(a)\) leaves a constant. Any gcd of degree at least two would make the Sylvester rank at most nine, and both minors zero. This also contradicts the guarded \(a\). The proper shared root is therefore impossible.

## 3. The terminal shared label

It remains \(\sigma=1\). Here \(P\) itself is the cubic divisor of \(H_s\) and excludes \(a\), with \(P(1)\ne0\) by (2) and \(H_s(1)=1\). After scaling \(P(a y)\) to monic, write it \(p=y^3+u y^2+v y+w\). The necessary conditions (1) are now
\[
                   \int_0^1 (a y-1)p(y)\,dy
                   =\int_0^1 y(a y-1)p(y)\,dy=0.
\tag{2}
\]
It must divide \(F_a\).

The coefficient matrix of (2) in \(v,w\) has determinant \(-D(a)/72\), \(D(a)=a^2-6a+6\) (this \(D\) is the current quadratic guard, not the anchored sextic). In the nonsingular case it gives
\[
\begin{aligned}
 v&=-\frac{6a^2u+6a^2-32au-30a+30u+27}{5D(a)},\\
 w&=\frac{3a^2u+4a^2-12au-15a+10u+12}{10D(a)} .
\end{aligned}
\]
Substitute in the remainder of \(F_a\) modulo this cubic. Clear the nonzero rational and \(D(a)\) denominators and remove only powers of \(a\ne0\). Its three coefficient polynomials in \(a,u\) have total degrees \(18,19,20\) and degree four in \(u\). Their pairwise resultants in \(u\) have degrees \(116,120,124\) in \(a\); the gcd of any two is, up to a rational constant,
\[
                    a^{16}D(a)^6 (K_6(a)/2)^4 .
\]
Thus the three required zero coefficients would give a forbidden zero of an earned guard. The standard mode computes two pairs by exact rational resultants; the independent direct mode reconstructs the monic remainder by coefficient subtraction and uses a different pair of Sylvester determinants. Both give the same guarded gcd condition.

For \(D(a)=0\), no division by that determinant is made. The adjugate compatibility of the two moment equations reduces modulo \(D\) to
\[
              -\frac{(2a-3)(2u+3)}{360}
                  =\frac{(3a-4)(2u+3)}{720}=0 .
\]
The linear prefactors are coprime to \(D\), so \(u=-3/2\). The first moment row (its \(w\)-coefficient \(a/2-1\) is coprime to \(D\)) then gives
\[
                             w=-\frac{10av-6a+3}{60} .
\]
Both original moments follow modulo \(D\) from these exact formulas. Reduce the three cubic remainder coefficients modulo \(D\); each is of degree at most two in \(v\) and affine in \(a\). Together with \(D(a)\) these polynomials have exact rational Gröbner basis \([1]\). Independently the resultant of their first two equations in \(v\) is coprime to \(D(a)\); the direct mode checks it by a Sylvester determinant. This closes the singular case. Every arithmetic operation is over rational polynomial rings with the displayed actual guards; no unknown real parameter is specialized modulo a finite prime.

The terminal shared label is therefore impossible as well. These are all the remaining shared-label placements, so the invariant third/full fourth case is fully excluded.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
