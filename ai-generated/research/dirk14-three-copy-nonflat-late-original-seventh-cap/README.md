# The late-original unequal return cannot take a separated seventh

This result is separate from the
[positive six-row nonflat return](../dirk14-three-copy-nonflat-late-original-six/README.md).
It excludes a subsequent separated row when the original
copy of the repeated proper label was **the last fresh
label** in those five numerical donors. Both clock and
height geometry of the earlier three proper rows can vary.
The proof uses only the original six scalar and three
marked reads. It does not exclude an earlier-original-copy
chronology or different high-rank conditions.

## The pair-blind inputs

Use the same actual normalized low reads, with
\(\mathcal P(Y^3)\in P_1,\mathcal P(Y^4)\in P_2,
\mathcal P(Y^5)\in P_3\), and \(T_0,T_1,T_2\) of
degrees at most \(1,2,3\) respectively. Suppose the
first five numerical labels include the origin, three
distinct nonzero proper labels, then a fresh proper label
followed by its unequal-height return. Scale the two
copies to clock \(1\); a nonzero rescaling preserves the
degrees and normalized laws. Let \(F_4\) be the first-four
numerical hull and \(F_5=(Y-1)F_4\). Earlier flat copies
do not change the argument if present. No sign or pooled
scalar-mass restriction is needed once the actual low
reads are available.

By the exact five-label return criterion, the earlier
three proper heights are evaluations of
\[
 e=Y^2-Y+1/5,\qquad r=\alpha Y e .
\]
Here \(\alpha\ne0\) because the first proper trapezoid has
nonzero height. Calibration of the true \(g\) action on
the first four gives
\[
 \ell=T_0-\mathcal P(r)=l+mY,\qquad
 Jr=\ell r+kF_4,\qquad k=\alpha(1/4-m).
\]
The polynomial identity follows from the literal scalar
and first marked actions on those four donors and
comparison of the leading coefficient. Its \(k\) is
nonzero: otherwise \(Jr=\ell r\) would require the primitive
to vanish at the two nonzero roots of \(e\), although
\(\operatorname{rem}(Jr/(\alpha Y),e)=(1-2Y)/60\).
In particular these roots also cannot be among the first
three proper sites. No arm divides by a height at either
copy of \(1\).

Set \(p=(Y-1)r\). On every earlier physical donor the
original marked inputs \((Y-1)g,\ Y(Y-1)g\) equal the
polynomial evaluations of \(p,Yp\): this is literal on
the other proper sites and each polynomial is zero at
**both** copies of \(1\). Denote the ratio corrections
\[
 U_p=T_1-T_0-\mathcal P(p),\qquad
 U_{Yp}=T_2-T_1-\mathcal P(Yp).
\]
On the three earlier proper roots they are \(Jp/r,J(Yp)/r\).
At \(1\) they both vanish because \(Jp(1)=J(Yp)(1)=0\)
by the Jacobi moments and at least one of the two actual
heights at \(1\) is nonzero. Also \(P=\mathcal P(F_5)\)
equals \(-JF_5/r\) on the three earlier proper roots and
vanishes at \(1\) by the same actual scalar equation.
These four evaluation constraints fix the stipulated
polynomials by their degrees.

In particular, with
\[
 C(Y)=(24m-7)Y^2+(24l-12m+6)Y-12l ,
\]
the exact interpolations give
\[
 U_p=(Y-1)(6\ell/5-Y/10),\qquad
 U_{Yp}-YU_p=(Y-1)C(Y)/30 .
\]
The primitive from the mixed mark is
\(J^2p=\alpha Y^3(Y-1)^3/30\). These identities follow
by reducing the divided values modulo the actual
three-site hull \(F_4/Y\), not by fitting an output of
a proposed seventh. The executable verifies the explicit
remainder equations. It also verifies the scalar formula
for \(P\) used next.

## Literal next row and the nonzero debt

At a separated receiver \(Y=t\), write \(g\) for its actual
height and \(d\) for its true normalized self. The two
pair-blind original marked inputs differ from their
polynomial representatives only on this physical self.
Thus their equations are
\[
 \begin{split}
 d(t-1)(g-r(t)) &= g U_p(t)-Jp(t),\\
 dt(t-1)(g-r(t)) &= g U_{Yp}(t)-J(Yp)(t).
 \end{split}
\]
Subtract \(t\) times the first from the second. The right
side now requires
\(g(U_{Yp}-tU_p)(t)=-J^2p(t)\). Since \(t\ne0,1\), any
polar branch \(C(t)=0\) is impossible in the original
undivided equations. The forced height and scalar self are
\[
 \begin{aligned}
 g&=-\alpha t^3(t-1)^2/C(t),\\
 d&=(JF_5(t)+gP(t))/F_5(t)
     =\frac{t(t-1)(12\ell(t)-t)}{2C(t)} .
 \end{aligned}
\]
The \(F_5\) test has only the self contribution because
all earlier numerical labels, including both copies,
are zeros of \(F_5\). Separation guards \(F_5(t)\ne0\).

Finally the first original pair-blind debt is identically
\[
 d(t-1)(g-r(t))-gU_p(t)+Jp(t)
     =\frac{30k\,t^2(t-1)^3 F_4(t)}{C(t)^2}.
\]
It is nonzero by the actual separation, \(k\ne0\), and
the polar calculation. This proof did not divide by
\(1+m\) or assume a nonzero self or height in advance.
It rules out the next separated row for this entire
late-original topology, including the positive local
six. It neither invalidates that prefix nor claims a
real width-twenty obstruction outside the stated chart.

## Replay

The replay is symbolic over \(\mathbb Q(l,m,\alpha)\) and
checks all interpolating remainders, the scalar self
identity and the complete unfactored-to-factored debt.
No numerical zero or approximate root is used.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
