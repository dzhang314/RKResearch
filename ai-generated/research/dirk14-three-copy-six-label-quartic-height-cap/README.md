# Six-label unequal returns require degree-five earlier height

Use the actual lower reads of the
[first unequal return theorem](../dirk14-three-copy-nonflat-late-original-six/README.md):
scalar \(\widehat A f=Jf+g\mathcal P(f)\) for \(f\in P_5\),
and marked \(\widehat A(Y^j g)=g T_j\), \(j=0,1,2\).
Here \(\mathcal P\) restricted to \(P_3,P_4,P_5\) takes
values in \(P_1,P_2,P_3\) respectively, and \(T_0,T_1,T_2\)
have degrees at most \(1,2,3\). These are the normalized
original rank-four laws, not assumptions on auxiliary
sampled output values.

Suppose exactly six numerical labels, including zero,
precede the first unequal-height proper return. Scale its
clock to \(1\). On prior flat copies all heights at the
same label agree, including height zero at origin. The
actual prior height interpolation \(r\in P_5\) then has
**degree five**. This gate applies to every placement of
the original copy and includes an earlier zero height
at the repeated clock. It does not exclude the genuine
degree-five branch or a return after more than six labels.

## Original consequences of the return

Let \(F_6\) be the monic numerical hull, and let
\(r_j=(Y^jr)\bmod F_6\). For a new same-clock height unequal
to the old height \(g_1=r(1)\), the literal self \(d\)
satisfies the undivided original comparisons
\[
 (T_j-\mathcal P(r_j))(1)=d,\qquad Jr_j(1)=g_1d,\qquad j=0,1,2.
                                                               \tag{1}
\]
This is subtraction of the two actual rows at their same
constant clock; the difference between \(Y^jg\) and
\(r_j\) on the new available inputs is only its self.
No division by \(g_1\) is needed. In particular if
\(\deg r\le4\), then \(r_1=Yr\) and \(R(1)=0\), with
\(R=J^2r\), since \(J(Yr)=YJr-J^2r\).

Put \(U=T_0-\mathcal P(r)\). On all six prior numerical
sites the true action gives \(Jr=Ur\), regardless of
which physical prior slot came first. If \(\deg r\le3\),
then \(U\in P_1\), and degree makes this polynomial
identity global. Its only nonzero solutions with
\(r(0)=0\) are monomials: differentiate the identity,
compare leading terms, and expand about the root of
\(U\) to force a pure power with root zero. Such \(r\)
cannot have \(J^2r(1)=0\). The first proper trapezoid
ensures \(r\not\equiv0\).

## A quartic height forces one literal rational shape

For quartic \(r\) put \(a_4=[Y^4]r\ne0\) and
\(b=[Y^2]U\). The previous actual values give
\[
 Jr-Ur=kF_6,\qquad k=-b a_4 .
\]
If \(b=0\) the same global affine-primitive monomial
argument applies, since the difference then has degree
at most five. Hence \(b\ne0\). The simple origin of
\(F_6\) makes \(r\) have a simple origin and \(R\) an
exact triple origin.

Let \(U_1=T_1-\mathcal P(r_1)\in P_3\). The actual
previous scalar and marked comparisons give
\(R=(YU-U_1)r\) on the six numerical sites, including
the origin. Write \(V=YU-U_1\). Divide \(R-Vr\) by
\(F_6\); the quotient has degree at most one. Substituting
the preceding primitive identity yields
\[
 R=A_2R''+B_1R',\qquad V=A_2+U B_1,
 \quad A_2\in P_2,\ B_1\in P_1 .
\]
Indeed \(B_1\) is the quotient divided by \(k\), and the
potential cubic coefficient of \(A_2=V-U B_1\) must vanish,
since only \(A_2R''\) could otherwise have degree seven.

If \(g_1\ne0\), note that \(r_2=Y^2r-a_4 F_6\). Twice
integrating \(Ur\) by parts, using \(R(0)=R'(0)=0\),
gives the exact polynomial identity
\[
 Jr_2=(Y^2-U/b)R'+\bigl((1+U')/b-2Y\bigr)R .
\]
At \(1\), (1) and \(R(1)=0\) give
\(g_1d=(1-d/b)g_1d\), so \(d=0\).
Now \(R\) has an exact double zero at \(1\), since
\(R(1)=R'(1)=0\) and \(R''(1)=g_1\ne0\). Comparing
the lowest powers at the triple zero at \(0\) and
double zero at \(1\) in the displayed differential
identity forces
\[
 A_2=cY(Y-1),\quad B_1=c(2-3Y),\quad c=1/12
\]
(the last equality compares degree six). Writing
\(R=Y^3(Y-1)^2(p+qY)\), direct substitution gives
\(4q+7p=0\). Thus
\[
 R=\alpha P_*,\qquad
 P_*=Y^3(Y-1)^2(1-7Y/4),\quad \alpha\ne0,\qquad
 U=(Y-1)(a+bY)
\]
for some \(a\); the factor of \(U\) follows from \(d=0\)
and (1).

If \(g_1=0\), then \(R(1)=R'(1)=R''(1)=0\), so
\(R\) has exact triple zeros at both 0 and 1.
The same lowest-coefficient comparison gives
\(A_2=cY(Y-1)\) and \(B_1=c(2-4Y)\) with \(c=1/6\).
But \(V(1)=0\) by (1), hence \(A_2(1)+U(1)B_1(1)=0\)
forces \(d=0\). This contradicts the simple root of
\(F_6\) at 1: the derivative of \(R'-UR''\) there is
\(-d R'''(1)\). This branch is excluded without ever
dividing by the earlier height.

## Both possible chronological omissions fail

In the live quartic shape it is enough to work with
\(r_*=P_*''\) and \(a_*=[Y^4]r_*\); the actual \(r\) is
\(\alpha r_*\). Then the required top coefficients of
the actual output ratios are
\[
 \alpha[Y^2]\mathcal P(Y^4)=-b/a_*,\qquad
 \alpha[Y^3]\mathcal P(Y^5)=-5b/(4a_*).
\]
The first follows from \(T_0=U+\mathcal P(r)\in P_1\).
For the second, \(U_1=YU-V\) has top coefficient \(5b/4\):
use \(V=A_2+U B_1\) and \(B_1=(2-3Y)/12\). Since
\(r_1=Yr\) has top coefficient \(a_4=\alpha a_*\),
the condition \(T_1\in P_2\) is precisely the second equality.

Write \(F_6=Y(Y-1)R_4\). The four exterior roots of \(R_4\)
are distinct, nonzero and different from \(1\). All proper
heights of this shape are live; \(r_*, Jr_*\) have only the
common root zero, and a zero of \(r_*\) at a proper donor
would force \(Jr_*=0\) there. Consider a prefix with
its first \(m\) distinct proper labels, \(m=3,4\). Write
\(W_m\) for their monic hull. The input \(YW_m\) is zero
on all actual donors of each of those first occurrences.
Thus \(\alpha\mathcal P(YW_m)\) is the interpolation of
\(-J(YW_m)/r_*\) at those proper labels, and its top
coefficient equals that of \(\alpha\mathcal P(Y^{m+1})\).
No later-stage action has been used.

* If the first four proper labels include \(1\), let
  \(u\) be the omitted exterior root and
  \(Q_3=R_4/(Y-u)\). The second required equality with
  \(W_4=(Y-1)Q_3\) fails by the exact debt
  \[
          \frac{(u-1)^2}{3(35u^3-60u^2+30u-4)} .
  \]
* If the first four proper labels omit \(1\), take \(u\)
  to be the omitted exterior of the first **three**
  proper labels. Then \(W_3=Q_3\), and the first
  required equality fails by the exact debt
  \[
          \frac{(u-1)^2}{9(35u^3-60u^2+30u-4)} .
  \]

The executable obtains both formulas by original
polynomial remainder interpolation, using \(R_4(u)=0\)
to substitute
\(a=u(7u^2-8u+2)/(35u^3-60u^2+30u-4)-bu\).
The denominator is live because \(u\ne0\) and
\(r_*(u)=-3u(35u^3-60u^2+30u-4)/2\ne0\).
Both numerators are nonzero by separation. Thus no
quartic prior height can realize the first unequal
return with six numerical donors.

The argument only yields the advertised degree-five
gate; it does not decide existence in that remaining
branch, a full ordinary order, or the real width bound.

## Replay

Replay checks the exact polynomial shape, the undivided
third primitive formula, and both actual cardinal
leading-coefficient debts.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
