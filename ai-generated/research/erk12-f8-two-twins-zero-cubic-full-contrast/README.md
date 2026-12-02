# A zero scalar cubic still forces collision with full actual contrast and quartic rank

Use the [two-twin ten-node architecture](../erk12-f8-two-twins-ten-scalar-exact-ten)
and the [necessary true cofactor conditions](../erk12-f8-two-twins-ten-scalar-regular-veto)
for any order-twelve tableau in that attachment. In particular keep both
literal forward endpoints, exact forward dense-five with true combined
size-six/prime-size-seven span \(KP_4\), two old signed pairs, actual
interlaced clock copies \(p_1,s_1,p_2,s_2\), and distinct live later
\(u,t\). All scalar and twin submasses are nonzero. Real signed/exterior
scalar clocks are permitted. This concerns the new zero-cubic case,
not the earlier live-cubic three-contrast branch.

Assume the genuine pooled cubic errors are all zero and the raw three
contrast directions are spanned by \(d,Yd,e,f\), where
\(d=\mathcal L Y-Y^2/2,\ e=\mathcal L Y^2-Y^3/3,\ f=\mathcal L d\).
These are the actual old \(a_R\) coordinate and the mass-zero difference
in each physical twin. If the actual quartic errors have cofactor span
two, the literal \(t\) receiver cannot exist with \(t\ne u\).
When \(a_R=s\), this quartic rank is forced, so the full-contrast
zero-cubic case is closed at that matched old clock. For an old
clock not equal to \(s\), a lower quartic rank is not covered.
The deficient raw contrast branch also remains separate.
The exact ordinary order-ten control is unaffected.

## Forced actual quartic rank at the matched old clock

Use the local scale with \(y_p=1\), and \(s\ne0,1\).
Let \(Z_s\) have value one on the old \(a_R=s\) slot and on
\(s_1\), zero on the \(p\) copies and old origin, and the
required mass-compensated value on \(s_2\). This is a genuine
contrast input through length three by the full-contrast premise.
No row in the \(p\) or \(s\) pool reads the later \(s_2\)
coordinate: \(p_2\) is before it and \(s_2\) cannot read itself.
Thus the actual \(\mathcal L Z_s\) at pooled receiver clock
\(y=1,s\) equals the aggregate tap \(T_s(y)\) on clock \(s\),
not a nominal value at the unobserved copy.
All preceding clocks at these receivers are \(0,s,1\).
Their three actual honest moments on \(1,Y,Y^2\) give
\[
                      T_s(y)=\frac{y^2/2-y^3/3}{s(1-s)}.
\]
The true pure cubic input \(P_A=Y(Y-1)(Y-s)\) is zero on
the same raw histories, so its actual primitive's quartic
error is \(-I_y P_A\), \(I_y P=\int_0^yP\).
Lower terms in this input are already honest.
The two actual cofactor rows at \(1,s\) from these inputs
have nonzero determinant, up to sign and the live cofactor
factors, since
\[
           (I_1P_A)T_s(s)-(I_sP_A)T_s(1)=s(s-1)/24.
\]
This reasoning does not divide by \(I_1P_A\) or \(I_sP_A\),
and allows arbitrary signed nonzero twin splits. The actual
quartic cofactor profiles were already proved affine, so
their rank is exactly two.

## The actual fifth identity on four scalar comparison rows

Write \(\gamma_i=g_i/g_p\) and
\(E_3(Y)=(Y-1)(Y-s)(Y-u)\), \(E_4=E_3(Y)(Y-t)\).
On actual \(1,s,u,t\) define the linear functional
\[
             m(P)=\sum_{i\in\{1,s,u,t\}}\frac{\gamma_i P(y_i)}{E_4'(y_i)}.
\]
The two true quartic modes, with cofactor profiles \(1,Y\),
can be chosen as actual linear combinations of original
length-four deviations. In particular their nominal word
polynomial is zero. For any \(P\in YP_3\), the condition
\[
              \sum_{i\in\{1,s,u\}}
                 \frac{\gamma_i P(y_i)}{E_3'(y_i)}=0
\]
means precisely that \(\gamma_i P(y_i)\) are affine on the
three earlier nonzero labels. Subtract the two actual quartic
modes to kill these scalar values, and use the three actual
contrast corrections to kill the remaining raw coordinates.
The raw origin is already zero because \(P(0)=0\).
Thus one obtains a genuine fourth-or-shorter input, nominal
\(P\), that is zero on every strict predecessor of \(t\).
It is also zero on the predecessors of \(p,s,u\).
Its actual primitive has zero raw value there, so the true
fifth cofactor condition requires \(\gamma_i I_{y_i}P\)
to be quadratic on the four labels. Equivalently
\(m(I_Y P)=0\). This argument depends on the literal two
quartic modes, not on positing two nominal decoder values.

The three-node functional on the preceding display is
\(m((Y-t)P)\) and is nonzero on \(YP_3\): the three
distinct nonzero earlier labels have independent polynomial
evaluations and each coefficient is live. Therefore there
is one scalar \(\kappa\) such that for all
\(Q\in Y^2P_3\)
\[
                       m(Q)=\kappa m((Y-t)Q').
\]
The multiplier cannot be zero, since then
\(m(Y^2)=\cdots=m(Y^5)=0\) forces all four physical
coefficients in \(m\) to be zero by a Vandermonde
and the nonzero clocks. This already handles all
moment recurrence slope exceptions without division.

## Original u condition and collision

At \(u\), the nominal \(P_A=Y(Y-1)(Y-s)\) with its
actual contrast correction is zero on all preceding
physical rows. The correction is through length three
and is allowed by the full actual contrast premise.
In the matched \(a_R=s\) case no correction is necessary.
The true fourth condition at \(1,s,u\) says that
\(\gamma_i I_{y_i}P_A\) are affine there, hence
\[
                     m((Y-t)I_Y P_A)=0 .
\]
Apply the fourth-site identity to
\(Q=(Y-t)I_Y P_A\in Y^2P_3\). Its left side vanishes.
Since \(\kappa\ne0\), expanding the derivative and
subtracting the original \(u\) term gives
\(m((Y-t)^2 P_A)=0\).
All arguments of this sum except the physical \(u\) vanish.
At \(u\) its only value is exactly \(\gamma_u u(u-t)\),
nonzero by real cofactor liveness and distinct nonzero
clocks. This contradicts the genuine primitive conditions.

The moment argument only needs the contrast corrections
through degree four for the fifth aliases and a true
degree-three \(P_A\) alias at \(u\). The stated full
through-three contrast premise guarantees both; it is
not asserted when the original contrast rank drops.

## Exact replay

Python 3 and SymPy:
~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
The script checks the actual scalar-tap determinant, degree
and differentiation identity, exact surviving physical
cofactor, and nonzero four-site moment rank. The proofs of
true frame applicability and coercive absence of the moment
multiplier zero are above. There is no new ordinary bound.
