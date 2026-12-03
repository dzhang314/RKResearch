# The nonorigin singleton extra row cannot be physical stage ten

Consider the original strictly explicit width-25 order-sixteen tableau
with pure rooted ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\)
(grade is size minus one), actual zero fifth fit and fifteen
reflected seed labels on exactly fifteen singleton physical seed
rows. In characteristic zero or \(103\), its unique extra
nonseed/nonblind/nonterminal row \(e\), **if nonorigin**, cannot be
physical stage **10**. With the independent lower and upper
chronology cuts, this gives **\(11\le e\le18\)** in these
two domains only. It does not exclude a tableau with \(e\)
in those remaining positions, or an original-origin extra row.

## 1. The next two physical rows are genuine seed sites

Use the
[singleton-extra Jacobi structure](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
and the
[nonorigin blind chronology](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md).
If \(e=10\), all eight blind rows precede \(e\); the only other
earlier row is the actual origin, a singleton seed at forward
clock zero. The terminal is physical stage 25, so **rows 11 and
12 are genuine singleton seed rows**, not an inferred pooled
support. Let \(\xi=y_e\) be the fixed internal Jacobi root,
\(u=1-\xi=c_e\ne0\), and let \(r=c_{11}/u,\ s=c_{12}/u\).
Both ratios are nonzero, and \(s\ne r\), by distinctness
of original seed labels including that of the origin. An
individual seed is not initially forbidden to share \(e\)'s
numerical clock.

The actual \(F_7\) seed vector \(w\) can be scaled so that
its seed reads are the numerical values of
\(Q(Y)=(1-Y)J_7(Y)/(Y-\xi)\). At \(e\), \(w_e=0\),
\(Q(\xi)\ne0\), and the full pure \(F_8\) read is zero.
The extra row has actual monomial stage order eight, the
two seed rows have stage order six. Let \(\ell\) be the
blind functional and \(\tau_e\ne0\) the actual row coefficient
from the lower chronology proof. Because \(AF_5\subset F_6\)
and \(F_5\) is the common kernel of \(\ell,\ell C,\ell C^2\)
on the blind carrier, the blind tap row of each of 11 and
12 is \(\tau_e\ell(e_g)P_j(c_g/u)\) on blind axis \(e_g\),
for a polynomial \(P_j\) of degree at most two.

Write \(I_a(f)=\int_0^a f(X)\,dX\) for the formal primitive.
All polynomial tests below vanish at zero, so the origin
has no contribution to them. The extra row sees only blind
inputs for such tests, and its order-eight primitive determines
their blind moments through degree seven. Substituting them
in the two stage-order-six rows gives the exact triangular
equations for \(f(0)=0,\ \deg f\le5\):
\[
 \begin{split}
 I_r(f)&=I_1(P_1 f)+\nu_1 f(1),\\
 I_s(f)&=I_1(P_2 f)+\nu_2 f(1)+\mu f(r).
 \end{split}                                                \tag{1}
\]
The constants \(\nu_1,\nu_2,\mu\) are the actual appropriately
scaled physical taps from the extra and earlier seed rows
at the indicated stages. The tap \(\mu\) is unavailable
at stage 11 by strictness.

## 2. The first genuine seed fixes two possible opening ratios

Use \(f=X(1-X)J_3(X)\), with \(J_3\) the monic weight-\(X(1-X)\)
Jacobi cubic, at the first row of (1). Its integral from
zero to \(r\) must vanish, since \(f(1)=0\) and \(P_1\) is
quadratic. Its exact primitive is
\[
                   -r^2(r-1)^2(14r^2-14r+3)/84 .
\]
As \(r\ne0\), either \(r=1\) or \(14r^2-14r+3=0\).
If \(r=1\), testing (1) on
\(X(1-X)g\), \(\deg g\le2\), yields \(P_1=1\)
by the nondegenerate beta Gram, then \(\nu_1=0\).
Thus row 11 and the extra row have identical blind taps,
row 11 does not read the extra row, and the only other
possible nonzero difference is the original origin column.
Equal row sums kill that difference too. Identical actual
rows have identical rooted stage vectors, contradicting
\(w_{11}=Q(\xi)\ne0=w_e\).
Accordingly the first ratio satisfies the genuine
quadratic \(14r^2-14r+3=0\), with \(r\ne0,1\).

For this ratio, \(P_1\) is determined by the three
moments with \(f=X(X-1)X^j,\ j=0,1,2\), which kill
the one extra-row tap. The same three tests using instead
\(W=X(X-1)(X-r)\), with \(f=WX^j\),
determine \(P_2\) as a polynomial function of the formal
second clock \(s\), of degree at most six in each coefficient.
The signed moment matrices here are units in the replay.
Testing with \(f=X\) recovers \(\nu_1\).
At stage 12 the tests \(f=X,X^2\) recover \(\nu_2,\mu\) because
the matrix at the two inputs \(1,r\) has determinant \(r^2-r\ne0\).
This also gives unique values of the taps even when one of the
actual taps vanishes.

## 3. Two true grade-seven profiles must agree

Let \(q(Z)=Q(1-uZ)\) and \(z_j=[X^2]P_j\).
By the independence of \(\ell,\ell C,\ell C^2\) one can
choose an actual \(v\in F_6\) with \(\ell C^2v\ne0\).
Then \((Av)\) at row \(j\) equals
\(z_j\tau_e\ell C^2v/u^2\). Because \(Av\in F_7\),
the coefficients \(z_j\) must be proportional to \(q(r)\)
and \(q(s)\) with the **same** scalar for both rows.

There is a second, distinct true grade-seven constraint.
The extra output's common blind moment for the scaled monomial
\(X^8\) can differ from its formal integral by some \(\Delta\);
the moments through degree seven are already exact.
For the test \(f=X^6\), this higher moment contributes
\(z_j\Delta\) to the normalized \(A\)-row. The actual monomial
defect \(A(c^6)-c^7/7\) belongs to \(F_7\), so its two seed
reads, divided by \(u^7\), are another common scalar times
\(q(r),q(s)\). Subtracting known terms in the physical
\(X^6\) tests gives
\[
 \begin{split}
 D_1&=I_r(X^6)-I_1(P_1X^6)-\nu_1,\\
 D_2(s)&=I_s(X^6)-I_1(P_2X^6)-\nu_2-\mu r^6.
 \end{split}
\]
Each \(D_j\) equals \(z_j\Delta\) minus the actual scaled
degree-seven defect. Thus they are also proportional to
the two values of \(q\) with one scalar shared by the rows.
These two earned lines give the polynomial conditions
\[
 \begin{split}
             z_2(s)q(r)-z_1q(s)&=0,\\
             D_2(s)q(r)-D_1q(s)&=0.                         \tag{2}
 \end{split}
\]
Neither constraint sets the unknown high blind moment to zero.

As polynomial identities over the original root field, both
left sides are divisible by \(s(s-r)\). At \(s=0\), the
determined second quadratic and both taps are zero, and
\(q(0)=Q(1)=0\) since the origin is a seed. At \(s=r\),
the unique prescribed quadratic/tap solution for the
second row is \(P_1,\nu_1,0\): the true first-row identity
in (1) already solves that virtual second-row system.
Thus its two values are \(z_1,D_1\) as claimed.
Both roots are excluded for an actual second singleton
seed by the physical distinctness already noted.

## 4. Exact deflation and unit-leading transfer

The replay checks the rational beta-cubic primitive, all
seven possible \(\xi\)'s, and both solutions for the genuine
first ratio \(r\) in the splitting field \(\mathbb F_{103^4}\).
It checks all determining Gram pivots and that both deflated
polynomials in (2) are degree five with nonzero leading
coefficients and gcd one, in **all fourteen** geometric pairs.
Finite-field zero comparisons are explicit.

For characteristic zero, the two monic root polynomials
(\(J_7\) and the monic quadratic for \(r\)) define integral
roots over \(\mathbb Z_{(103)}\) and have simple reductions;
the corresponding finite free algebra has all required
denominators units at each such place. Thus the very same
determining systems, exact deflation and two degree-five
leading coefficients reduce correctly. Their fixed-degree
resultant is a unit after reduction, excluding a common
characteristic-zero root. No tableau coefficient is reduced.
The same checked geometric gcd works directly in every
field of characteristic \(103\).
This contradicts (2) with \(s\ne0,r\), proving the stage-10
exit. Together with the
[all-paid stage-18 upper cut](../erk16-width25-zero-fifth-fifteen-extra-by18/README.md)
it gives the stated \(11\)–\(18\) interval in this scope only.

Run the standalone exact replay with Python and python-flint:

    python3 replay.py
