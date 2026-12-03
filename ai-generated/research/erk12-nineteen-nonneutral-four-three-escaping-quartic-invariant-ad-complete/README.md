# An escaping quartic cannot follow an invariant quadratic advance in the protected nonneutral four/three chart

**Result.** No real strict nineteen-stage ordinary rooted ERK12 tableau satisfies
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\quad
 (r,q)=(4,3),\quad BF_6\not\subset K,\quad Ad\in U,\quad F_4\ne U .
\]
Here \(c=A\mathbf1\), \(C=\operatorname{diag}(c),\ Y=I-C\),
\(B=\operatorname{diag}(b)\), \(d=Ac-c^2/2\), and \(U,K\)
are the actual invariant pure and adjoint cores.
Both the numerical clocks and the defect amplitudes
below are actual physical reads. In particular, the
two earliest nonorigin clocks are allowed to coincide.

Use grade equal to rooted size minus one and \(J\)
for integration from zero. The
[actual invariant-advance ingress](../erk12-nineteen-nonneutral-four-three-invariant-ad-ingress/README.md)
gives an invariant \(V=F_3\) of dimension two with
\(V\subset U\), \(F_4\cap U=F_5\cap U=V\),
and \(\dim F_4=\dim U=3\). The physical rows 2 and 3
distinguish \(V\), and width nineteen excludes every
exact padded row duplicate by the real width-eighteen floor.
The genuine \(F_6=U+w_0P_3(C)\) has at least six
effective head labels. In particular any one-clock
column in \(F_6\) belongs to \(U\): its head polynomial
would otherwise vanish at at least five other
effective labels in degree at most three.
The [terminal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
gives \(c_{19}=1\) and all actual \(F_6\) reads zero there.
We will use these facts only at the stated flags.

## 1. If \(V\) is a coordinate algebra, the fourth escape has only two possible silent clocks

If \(V\) is a coordinate algebra, its two nonzero
evaluation blocks give two indicators that span it,
by the elementary interpolation argument of the
[invariant quartic packet](../erk12-nineteen-nonneutral-four-three-invariant-quartic-complete/README.md#1-a-genuine-two-primitive-firstness-obstruction).
Each is on one numerical clock by invariance under
\(C\); the clocks need not differ and may be zero.
Call an original row silent if all \(V\) reads
there vanish. For every \(f\in XP_2\) subtract the
genuine \(u_f\in V=F_3\) whose block values equal
\(f(c)\) on these two blocks. The compensated input
\(R_f=f(c)-u_f\) is actual grade three, is zero on both
blocks, and equals \(f(c)\) at every silent row.
For any fixed genuine generator \(w_4\) of \(F_4/V\),
the actual advance obeys, on any silent row \(i\),
\[
                     (A R_f)_i=(Jf)(c_i)+\lambda_f(w_4)_i.
\]
This follows from the genuine grade-four pure error
and is not an order assertion on a contracted tableau.

The first physical nonzero silent clock \(p\) exists
because the literal unit is silent. Its entire prior
input is zero. The preceding equation and
\(JX(p)=p^2/2\ne0\) make \((w_4)_i\ne0\) there.
Consequently \(\lambda_f=0\) for every \(f\)
with \((Jf)(p)=0\). Such inputs include two
independent genuine inputs with primitive models
\(X^2(X-p)\) and \(X^3(X-p)\), and their actual
advances equal the models on every silent row.
If a later silent \(y\notin\{0,p\}\) first appears,
all prior reads of the second input equal \(p\)
times those of the first: they vanish on the
two core blocks and at zero, and at \(p\) are
the respective derivatives \(p^2,p^3\).
The row of the two actual advances would give
\(y^2(y-p)^2=0\), a contradiction.
Thus the tableau has at most four distinct clocks
from the two block clocks plus \(0,p\).
The square of the full clock hull has positive
integral and degree at most eight, in contradiction
with the original scalar quadrature.

## 2. Earn the only nonalgebra alternative

First, \(d^2\) is genuine grade four and has
support on at most two clocks, since \(d\in V\)
and \(V\) is two-dimensional and \(C\)-invariant.
The head of any \(F_4\) member has degree at most one:
its first two true clock marks are in \(F_6\),
so a degree-four overflow before those two marks
are exhausted is impossible at six effective labels.
Thus the head of \(d^2\) vanishes identically by
its support, so \(d^2\in F_4\cap U=V\).
If \(d\) occupies two clocks, its two nonzero
localizations span \(V\). Their localized squares
are proportional to the respective localization
because \(d^2\in V\).
Each of the two localized lines is therefore
a multiple of an indicator, and \(V\) is an algebra.

Suppose instead \(d\) occupies just its clock
\(\theta=c_2\ne0\). For each \(u\in V\), the product
\(du\) is grade at most five and one-clock; it lies
in \(U\) by the localization observation for \(F_6\).
Thus \(du\in F_5\cap U=V\).
If \(d,d^2\) are independent, they span \(V\);
closure under multiplication by \(d\) then puts
all positive powers of \(d\) in \(V\). The same
scalar interpolation through zero extracts its
nonzero amplitude indicators in \(V\), which
span it; again this is the algebra case.

It remains that \(d^2\) is proportional to \(d\).
Write \(D\) for its actual nonzero support. Then
\(d=d_2\mathbf1_D\), with \(d_2=-\theta^2/2\ne0\).
The maps retaining \(D\) and its complement
preserve \(V\), because the first is multiplication
by \(d/d_2\) on \(V\).
The actual physical row 3 cannot be in \(D\):
it would have \(c_3=\theta\) and \(d_3=d_2\),
whence \(A_{32}\theta=d_3+c_3^2/2=0\),
an exact duplicate of row 2.
Its \(V\)-read is nonzero by the literal
2/3 rank, so the complement of \(D\) has one
genuine line, and the \(D\)-part is the \(d\)-line.
At physical 3 put \(t=c_3\ne0\): if \(t=0\), then
\(d_3=0\) forces \(A_{32}=0\) and row 3 copies the origin.
The true \(v=Ad\in V\) is nonzero there:
\[
                         A_{32}=\frac{t^2}{2\theta},
                  \qquad v_3=-\frac{\theta t^2}{4}.
\]
It has \(v_2=0\), so it has no \(D\)-component,
and spans the complementary line on its actual
nonzero support \(G\). Invariance makes \(G\)
one-clock at \(t\), with \(t=\theta\) allowed.
The two supports are disjoint as coordinate sets,
not necessarily as numerical fibres.

If all nonzero \(v_i\) were equal, \(V\) would be
an algebra. In the remaining case \(v^2\) is genuine
grade six and one-clock, so it belongs to \(U\).
It is independent of \(d,v\), because its nonzero
support is \(G\) with at least two distinct nonzero
amplitudes. Therefore
\[
                 V=\langle d,v\rangle,\qquad
                 U=\langle d,v,v^2\rangle .
\]
Take the actual \(w_4=Av\); it is outside \(V\)
because \(Ad=v\in V\) and \(V\) cannot be
\(A\)-invariant by the original ingress.
Thus \(F_4=V+\mathbf R w_4\).
The true product \(dw_4\) is grade six and
supported in \(D\), hence lies in \(U\).
The given basis of \(U\) makes it proportional
to \(d\). At physical 2 the actual \(Av\) is zero,
so \(w_4\) is zero everywhere on \(D\).

## 3. The physical 2/3/4 calibration

Physical 4 cannot lie in \(D\). All its \(P_4(c)\)
and \(F_4\) readings would then coincide with
physical 2, hence its entire true \(E_4\) read would
coincide. Since \(AE_3\subset E_4\), the two padded
input rows would agree on \(E_3\) restricted to
the first three physical positions. The columns
\(\mathbf1,d,v\) have rank three there. Thus their
padded rows would be exactly equal, forbidden.

It cannot lie in \(G\) either. In that case
\(c_4=t,d_4=0\). Write \(s=v_4-v_3\); the literal
\(Ad\) and quadratic primitive equations give
\[
 A_{42}-A_{32}=s/d_2,\qquad
 A_{43}=-\theta s/(t d_2).
\]
The true cubic discrepancy \(q_2=Ac^2-c^3/3\)
belongs to \(V=\langle d,v\rangle\). At its
two \(G\)-rows (3 and the candidate 4) it is a
fixed multiple of \(v\). Literal physical 3 gives
\(q_{2,3}/v_3=\theta(\theta-2t/3)/d_2\).
But the difference at physical 4 is
\(\theta(\theta-t)s/d_2\) by the two displayed
taps. Equating gives \(\theta t s/(3d_2)=0\),
so \(s=0\). The actual taps now coincide with
the padded row 3, including the zero \(A_{43}\);
the first tap is determined by the same row sum.
This is forbidden even if \(t=\theta\).

Thus physical 4 lies outside \(D,G\) and
\(d_4=v_4=q_{2,4}=0\).
The actual \(Ad\) read forces \(A_{42}=0\), and
the other two reads give, for \(p=c_4\),
\[
                      A_{43} t=p^2/2,\qquad
                      A_{43} t^2=p^3/3 .
\]
Here \(p\ne0\): a zero would also make
\(A_{43}=A_{41}=0\), an origin duplicate.
So \(p=3t/2\), \(p\ne t\), and
\((w_4)_4=A_{43}v_3\ne0\).
These are literal matrix equations, not
a nonzero score or a removed raw stage.

## 4. The actual squared-hull detector

For any \(f\in XP_2\) use the true grade-three
input
\[
 R_f\coloneqq f(c)-f(\theta)d/d_2-f(t)v/v_3 .
\]
It is zero through physical 3. The true
grade-four pure error of its advance lies
in \(\langle d,v,w_4\rangle\).
At the actual rows 2, 3 and 4, strictness
gives zero advance, and the pure input
basis has the pivot reads \(d_2,v_3,(w_4)_4\),
with previous \(d,v,w_4\)-entries as just
established. This calibrates the exact
full-width identity
\[
        A R_f=(Jf)(c)-(Jf)(\theta)d/d_2
                    -(Jf)(t)v/v_3-(Jf)(p)w_4/(w_4)_4 .
\]

Take the explicit genuine model
\[
                 f=\bigl[X^2(X-p)^2\bigr]' .
\]
It satisfies \(f\in XP_2\), \(Jf=X^2(X-p)^2\),
and \(f(p)=(Jf)(p)=0\).
Let the first later exceptional original row
be either a \(G\)-row with \(v_i\ne v_3\) or an
outside row with \(c_i\notin\{0,p\}\), in physical
chronology. Its entire strict prefix has zero
input: on \(D\), the \(d\)-compensator cancels
\(f\); on an earlier \(G\)-row the \(v\)-compensator
cancels \(f\); all earlier outside clocks are
zero or \(p\), where \(f\) vanishes.
Strictness therefore gives zero advance at the
first exceptional row. On a \(G\)-exception the
displayed identity evaluates to
\[
                  (1-v_i/v_3)t^2(t-p)^2\ne0 .
\]
On an outside exception it evaluates to
\(c_i^2(c_i-p)^2\ne0\).
Both are impossible. There must be some
\(G\)-exception in the nonalgebra branch,
since the nonzero amplitudes on \(G\) are not
all equal. This rules out the last case.

Only genuine rooted grades two through six, a
one-clock pure support test, and the literal
physical 2/3/4 rank and taps have been used.
No computer-arithmetic or Lean premise is needed.
The unrestricted real width claim is unchanged.
