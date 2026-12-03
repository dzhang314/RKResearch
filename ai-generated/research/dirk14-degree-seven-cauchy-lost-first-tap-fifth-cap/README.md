# A pure fourth row that misses its first proper tap cannot extend

In the actual eight-new \(W_9=\langle e_z,V_p,V_r\rangle\)
topology and literal
[exceptional-fourth lemma](../dirk14-degree-seven-cauchy-exceptional-fourth-gate/README.md),
suppose the first three proper rows occur at \(a,b,c\), a
permutation of \(z,p,r\), and the fourth proper row is a pure
row at \(x\in\{s,o\}\) whose first-proper tap (at \(a\))
vanishes. All proper labels are distinct and nonzero.
The other two fourth taps are live by that lemma. The first
four actual rows can be realized locally, but no fifth proper
row is possible under the original flag. All original
individual weights are assumed live; no sign restriction
is used, and the two actual whole pair masses are nonzero.

## Actual first three rows force two exact real ratios

Use the original reverse operator \(M\), with normalized
\(A_r=\operatorname{diag}(w)^{-1}M\operatorname{diag}(w)\),
and \(H=D_2,\ h=H/w\). The early argument in the predecessor
forces \(h_b=h_c=0\), while the first real trapezoid gives
\(h_a=a^3/6\ne0\). Thus \(H\) is supported on the **whole
numerical block** at \(a\): when it is a repeated label,
the late \(a\) copy has the opposite raw \(H\) component;
when \(a=z\), that component is absent. Define
\(G=MH\) and \(g=G/(w h_a)\).
Before the first return \(g\) on the local prefix is the
literal first-proper column. The second proper row at \(b\)
is pure on the first three powers, giving
\[
       g_b=\frac{b^3}{6a(b-a)}\ne0 .
\]
Thus \(\dim W_{10}=2\) and \(H,G\in W_{10}\) give
\(W_{10}=\langle H,G\rangle\). In particular the original
\(D_3\) is in this span, and \(MG\in W_9\).
On the other proper labels \(D_3/w=L g\); the original
cubic on row \(b\) fixes \(L=a(b-a)(b-2a)/2\). This value
may be zero; no division by it is made.

Apply the actual scalar comparison for \(Y(Y-b)(Y-c)\)
at the third proper row. Its only live scalar donor value
is at \(a\), and we get the undivided identity
\[
       \bigl(a(a-b)(a-c)-L\bigr)g_c
                    =c^3(2b-c)/12 .
\]
The left coefficient is \(a(a-b)(b-2c)/2\).
At \(b=2c\) the right side is \(c^4/4\ne0\), so the
original polar is impossible. At all other values the
equation gives
\(g_c=c^3(2b-c)/(6a(a-b)(b-2c))\).

The fourth pure row has no tap from \(a\), so its taps
from \(b,c\) are the cardinal primitives on \(0,b,c,x\).
Its actual \(MG\) output is zero, hence
\[
 b^2(2c-x)(b-2c)(c-x)
       +c^2(2b-x)(2b-c)(b-x)=0 .
\]
Here the factors canceled are powers of \(x\), the
nonzero clock \(a\), the distinct differences \(b-a,b-c,
b-x,c-x\), and the earned \(b-2c\). We do not divide by
\(g_c\). The fourth missing-tap test also gives
\(3x^2-5x(b+c)+10bc=0\).
Writing \(t=c/b,\ U=x/b\), the resultant of these two
normalized equations in \(U\) is
\[
                 4t^2(t-1)^2(5t^2-14t+5)^2 .
\]
The first quadratic has leading coefficient \(3\);
the other has leading coefficient \(-(t-1)(t^2-t+1)\),
live for real \(t\ne1\). The clock guards give
\(t\ne0,1\). Thus \(5t^2-14t+5=0\); the fourth
quadratic discriminant is exactly five times this
factor, so \(x=5(b+c)/6\) in both embeddings. The
later obstruction uses the original actions, not
just this scalar double root.

## Fifth proper row: every allowed physical kind

There is no return before \(x\), so a fifth pure
row \(y\) sees only the first copy of \(a\).
Its actual \(Mh\)-type normalized mark \(A_r h=0\)
forces its tap from \(a\) zero. Its second actual
mark \(A_r g\) is also zero since \(MG\in W_9\).
At \(x\) both of those marks are zero as well.
Only \(b,c\) can contribute to the latter on the
two pure receivers, because \(g\) vanishes at
\(0,x,y\) and the first tap is zero. With \(g_b\ne0\)
their \((b,c)\) tap pairs are proportional. Test
\(P(Y)=Y(Y-x)(Y-y)\) and \(YP(Y)\) at these two
normalized rows: the original primitives give a
determinant \(x^3y^3(x-y)^3/120\ne0\), forbidden.

Suppose instead the actual fifth row is the return
of \(a\), so \(a\) really is one of \(p,r\).
The raw vectors \(H,G\) are each vertical on
its **two** physical copies because both lie in
\(W_9\). Also \(H_{a_1}\ne0\), so they restrict
proportionally on both copies, not just the first.
Equivalently \(g-\kappa h\) is zero at both,
where \(\kappa=g_{a_1}/h_{a_1}\).
The original \(A_r g-\kappa A_r h\) comparison
vanishes at \(x\) and in the **weighted sum** of
the two returned \(a\) rows, because \(MG,MH\in W_9\).
This removes the two actual \(a\) donors without
merging their profiles. The raw scalar weighted
sum is still the nonzero whole \(a\) mass times
the degree-four cardinal primitive on \(0,a,b,c,x\).
At \(x\) the same cardinal rule is already true.
Thus the \(b,c\) taps of those two cardinal primitives
must both kill the same nonzero direction \((g_b,g_c)\).
Their cleared original determinant is
\(-a^3x^3(x-a)^3(b-c)/120\ne0\), as in the predecessor.
The individual \(a\) weight signs and the two raw
heights were not identified.

Finally suppose the actual fifth row is the return
of one of \(b,c\), say \(y\). In the original two
\(y\) rows the only possible nonzero-height donor
is the single first \(a\) copy, even if \(a\) will
be returned later. The pooled \(MH\) comparison
then gives a zero **pooled scalar tap** from \(a\).
The weighted scalar comparison for
\(Q(Y)=Y(Y-b)(Y-c)(Y-x)\) therefore has zero input:
its other donor coordinates are literally roots.
The live signed whole \(y\) mass gives \(JQ(y)=0\).
After dividing by the nonzero powers of \(b,c\)
and substituting \(x/b=5(1+t)/6\), the \(y=b,c\)
quadratics respectively reduce to
\[
                    (50t^2-5t-7)/6,\qquad
                    -(7t^2+5t-50)/6 .
\]
They both have nonzero leading coefficients, and
each has exact resultant \(-50\) against
\(5t^2-14t+5\). Thus neither real embedding supports
either of these original weighted return cases.
No division by a zero pair weight or by an
unweighted marked tap occurs.

These alternatives exhaust the literal fifth
proper stage. This closes only the missed-first-tap
branch, not a new scalar or DIRK stage bound.
The prior forced chronology is public at `a3a886f8`;
the small exact arithmetic replay is standalone.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
