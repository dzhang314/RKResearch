# Two earlier singleton seeds exclude the nonorigin extra row at stage twelve

Consider an original strictly explicit width-25 order-sixteen tableau
with original pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\) (grade is
size minus one), actual zero fifth fit, and fifteen reflected
seed labels on exactly fifteen physical singleton seed rows.
In characteristic zero or \(103\), its unique extra
nonseed/nonblind/nonterminal row \(e\), if nonorigin, cannot be
at physical stage **12**. With the already checked stage-10 and
stage-11 exits and chronology this gives **\(13\le e\le18\)** in
this scope. The other possible extra positions are not excluded.

## 1. The actual two-provider comparison and its invertible signed Gram

The
[nonorigin lower chronology](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md)
puts all eight literal blind rows before \(e\). At \(e=12\),
the other predecessor positions are the actual origin and
exactly two nonorigin singleton seeds in strict physical order.
Let \(r,s\) be their respective forward clocks divided by
\(u=c_e=1-\xi\ne0\), where \(\xi=y_e\) is the internal
Jacobi root from the
[singleton-extra structure](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md).
Thus \(r,s\ne0\) and \(r\ne s\); one of them may be \(1\),
sharing the extra clock. Neither is assumed to be an earlier
ordinary output. Their actual \(F_6\) reads vanish, and the
extra row's \(F_8\) read vanishes, so their corresponding
monomial stage orders are six and eight.

On the blind axes use the normalized quadratic row polynomials
\(P_r,P_s\) defined as in the
[earlier physical port proof](../erk16-width25-zero-fifth-fifteen-extra-not11/README.md).
The coefficient is \(\tau_e\ell(e_g)P_j(c_g/u)\) on
the actual axis \(e_g\); \(\tau_e\ne0\) by the lower
chronology and the quadratic degree follows from the common
\(F_5\) kernel and \(A F_5\subset F_6\).
For \(f(0)=0,\deg f\le5\), comparing the earlier rows with
the extra row gives
\[
 \begin{split}
 I_r(f)&=I_1(P_r f)-\lambda_rP_r(r)f(r)-\lambda_sP_r(s)f(s),\\
 I_s(f)&=I_1(P_s f)-\lambda_rP_s(r)f(r)-\lambda_sP_s(s)f(s)
                                                 +\nu f(r).
 \end{split}                                                \tag{1}
\]
Here \(I_t\) is the formal integral from zero to \(t\);
\(\lambda_r,\lambda_s\) are the two actual scaled taps into
the extra row and \(\nu\) is the scaled tap from the earlier
seed into the later one. All other nonblind earlier clocks
are zero. The latter tap is unavailable in the first equation
by strictness.

Take \(W=X(X-r)(X-s)\). The three tests \(WX^j\),
\(0\le j\le2\), give the common signed moment Gram
\[
         G_{ij}=I_1(WX^{i+j}),\qquad i,j=0,1,2 ,
\]
with right side \(I_t(WX^j)\) at \(t=r,s\).
In any actual case \(G\) is invertible, without a positivity
hypothesis. If it were singular, a nonzero degree-at-most-two
kernel polynomial \(R_0\) would have all three moments
\(I_1(WR_0 X^j)\) zero. Consistency of both actual rows
would also give \(I_r(WR_0)=I_s(WR_0)=0\).
The primitive \(T=I_X(WR_0)\) has degree at most six and
double roots at \(0,r,s\), plus a root at 1.
For \(r,s\ne1\) this exceeds its degree.
If one of them is \(1\), write \(a\) for the other.
Then \(T\) would be a nonzero scalar multiple of
\(X^2(X-1)^2(X-a)^2\). The \(j=1,2\) moments by
integration by parts give \(I_1(T)=I_1(XT)=0\).
For that polynomial,
\[
 I_1\bigl((X-\tfrac12)X^2(X-1)^2(X-a)^2\bigr)=(1-2a)/840 .
\]
Thus \(a=1/2\), but then \(I_1(T)\) is a nonzero scalar
multiple of \(1/840\), contradiction. The symmetry calculation
uses only paid units. Thus \(\Delta=\det G\ne0\) in each
actual geometry, including a shared extra clock.

## 2. Three fraction-free equations from the actual rows

Put \(\widehat P_t=\Delta P_t\), obtained by the
adjugate of \(G\). Define
\[
 Z_t=[X^2]\widehat P_t,\qquad
 E_t(k)=\Delta I_t(X^k)-I_1(\widehat P_t X^k),\qquad t=r,s .
\]
First use \(f=X(X-r)\) in (1). It kills \(\nu\) and both
terms with the \(r\)-tap, and leaves the same \(\lambda_s\)
in the two rows. Cross multiplication gives
\[
 (r E_r(1)-E_r(2))\widehat P_s(s)
 -(r E_s(1)-E_s(2))\widehat P_r(s)=0.                       \tag{2}
\]
No tap or value \(\widehat P_t(s)\) is divided by.

For each row the effective tap sums for \(f=X,X^2\) are
\(E_t(1),E_t(2)\) times the common normalization. Put
\(h_3=(r+s)(r^2+s^2)\) and
\(h_4=r^4+r^3s+r^2s^2+rs^3+s^4\).
On the earlier numerical inputs \(r,s\) (and at zero),
\(X^6=-rs h_3 X+h_4X^2\). The genuine \(X^6\) residual
after those earlier taps have been subtracted is therefore
\[
                     D_t=E_t(6)+rs h_3E_t(1)-h_4E_t(2).
\]
The actual \(A F_6\subset F_7\) column from the third
blind dual moment forces the top coefficient \(Z_t\)
to be proportional to the true seed line \(w_t\), with
one scalar for both \(t\). In the exponent-six primitive,
the extra row's otherwise unknown degree-eight normalized
moment contributes one common scalar times that top
coefficient. The true defect \(A(c^6)-c^7/7\in F_7\)
has the same seed line. Thus both \(Z_t\) and \(D_t\)
are each proportional to the two values of the same
seed polynomial
\[
             q(t)=Q(1-u t),\qquad Q(Y)=(1-Y)J_7(Y)/(Y-\xi)
\]
after one allowed common scaling of \(w\). This gives
two further necessary conditions
\[
                       Z_r D_s-Z_s D_r=0,\qquad
                       Z_r q(s)-Z_s q(r)=0.                 \tag{3}
\]
No division by a top coefficient or a seed value is required.

## 3. Reduce the universal equations without losing shared-clock cases

The exact replay divides the left side of (2) by its known
factor \(r^3s^2(r-s)^2\Delta\), then removes a scalar which
is a \(103\)-unit, obtaining \(A(r,s)\).
For the first equation of (3) its analogous factor is
\(r^3s^3(r-1)^2(r-s)^3(s-1)^2\Delta\); the resulting
primitive polynomial is
\[
 B(r,s)=70r^2s^2-84r^2s+28r^2-84rs^2+112rs-40r
                                           +28s^2-40s+15 .
\]
The identities and scalar units are checked symbolically.
The actual guards always give \(A(r,s)=0\).
When one ratio equals \(1\), keep that case instead of
dividing by its vanishing factor in the \(B\) identity:
\[
 \begin{split}
 A(1,s)&=14s^2-14s+3,\\
 A(r,1)&=98r^4-224r^3+189r^2-70r+10 .
 \end{split}
\]
These are separate 2- and 4-root cases. When neither ratio
equals one, \(B(r,s)=0\) follows as well.

In the unshared case the checked fixed-degree resultant in
\(s\) is \(784g_2(r)g_4(r)g_{10}(r)\), with
\(g_2=5r^2-6r+2\), \(g_4=A(r,1)\), and the integral
degree-ten factor generated in the replay. Its entire
degree-sixteen reduction is simple at \(103\), so \(r\)
is integral at a place over \(103\) and the three factor
families have disjoint reduction. To justify reducing \(s\)
too, its quadratic coefficient in \(B\) is \(14g_2(r)\).
It is a unit at any such place if \(r\) is from \(g_4\)
or \(g_{10}\). If \(r\) is from \(g_2\), this coefficient
is **exactly** zero and the coefficient of \(s\) is
\((8/5)(7r-4)\) modulo \(g_2\), a unit after reduction.
Indeed \(g_2(4/7)=10/49\ne0\) modulo \(103\).
Thus in either branch the actual \(s\) is integral at the
chosen place. This explicitly handles the degree drop
in the quadratic elimination, rather than discarding
its resultant factor.

## 4. The final top-coefficient/Jacobi contradiction

The replay exhausts the resultant roots over the exact
finite extensions of \(\mathbb F_{103}\). At each reduced
root \(r\) the specialized polynomials \(A(r,S),B(r,S)\)
have gcd either one (two roots) or linear (fourteen).
Thus all reduced finite \(s\)'s are accounted for,
without imposing an additional generic-rank filter.
For every such pair and every one of the seven geometric
Jacobi roots \(\xi\), the second expression of (3) is
nonzero, with no division by \(q\) or \(Z\).
The same nonzero check holds at every shared \(r=1\) or
\(s=1\) pair above. The counts are **98 unshared, 14
shared \(r=1\), and 28 shared \(s=1\)**. These are all
exact finite-field checks.

In characteristic zero the same expressions are integral
in the root field at a place above \(103\). The two clock
integrality arguments just given, and the unit leading
coefficients of the shared-clock polynomials, ensure that
the actual pair reduces to one of the checked geometric
cases. All denominators of the adjugate moments and of the
Jacobi polynomial are units there, and the division by
\(Y-\xi\) to form \(Q\) is monic and exact. Thus the
nonzero reduced top gate excludes a zero characteristic-zero
top gate too. No original tableau is reduced. This
contradicts (3), so \(e=12\) is impossible.

The
[stage-11 exit](../erk16-width25-zero-fifth-fifteen-extra-not11/README.md)
and its earlier cut now leave \(13\le e\le18\) only in
the stated singleton, nonorigin, characteristic-zero/103
chart.

Run the exact symbolic and finite replay with Python, SymPy
and python-flint:

    python3 replay.py
