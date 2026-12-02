# Real DIRK14 width nineteen: the original \(M_3\) double gain is impossible

**Result.** No real ordinary lower triangular width-19
order-14 tableau has
\[
                  (e_7,e_8,e_9,e_{10},e_{11})=(14,15,16,17,19).
\]
This closes the full original \(M_3\) rank alternative,
not the other three double gains or the real stage interval.
The new argument is a general causal two-clock repair for
an affine cubic multiplier. It does not use weight signs,
distinct physical clocks, or a true folded RK method.

The
[original full-\(E_{11}\) dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
already derives \(C(2)\), the literal marked terminal,
the true signed flag, and the rank cases at the original
tableau. The
[core-free exclusion](../dirk14-m3-corefree-exclusion/README.md)
removes \(k=0\); the
[reverse-core repair](../dirk14-m3-reverse-core-repair/README.md)
removes \(k=2,3\). Here \(k\) denotes dimension of the
largest actual clock-invariant subspace of \(M_6\).
We remove the last \(k=1\) case without identifying
the original cubic with a chosen head.

## 1. Standalone signed affine-cubic repair

Let \(N\) be lower triangular, \(Y\) an actual diagonal
clock, and \(\beta,W\) real physical columns. The first
physical row and clock are zero, \(\beta_1\ne0,\ W_1=0\).
Assume a real linear functional \(\mathcal L\) satisfies
\[
  \mathcal L(\beta Y^j)=1/(j+1)\ (0\le j\le12),
                   \qquad
  \mathcal L(W Y^j)=0\ (0\le j\le2).
\]
Powers and polynomial evaluations in these displayed
products are coordinatewise. The scalar forward model
for this signed test system is
\(JP(y)=\int_0^y P(s)\,ds\). Suppose the following are
actual column identities for real polynomials \(T_j,B_m\):
\[
 \begin{split}
   N(\beta Y^j)-\beta\,J[y^j](Y)&=W T_j(Y),
                                                   &&0\le j\le5,\\
   N(WY^m)&=W B_m(Y),&&0\le m\le3,\\
   T_0=T_1&=0,\quad M:=T_2\in P_1,\quad
         T_j\in P_{j-2}\ (3\le j\le5),&
         B_m&\in P_{m+1}.
 \end{split}
\]
Then **this entire affine-cubic bank is impossible**.
The extra head read \(m=3\) and the extra zero marked
moment \(m=2\), beyond the standard cubic bank, are
used only in the division case below.

If \(M=0\), at the first actual \(\beta_iY_i\ne0\)
the exact linear and quadratic scalar primitives
would require the same diagonal to be \(Y_i/2\)
and \(Y_i/3\). Such a row exists by the first
scalar moment. If \(M\) is nonzero constant, put
\(d=MW\) and use immediately the
[general-functional cubic no-go](../dirk13-real-forward-grade-six-four-impossible/README.md).
That no-go needs the exact first two scalar reads,
the cubic head as third, subsequent scalar degrees
\(j-2\), head reads \(m\le2\) of degree \(m+1\), the
first zero row with nonzero scalar, and the two
vanishing marked moments. Those are all supplied.

Now \(M=M_0+M_1 y\) is genuinely affine, \(M_1\ne0\),
and has a unique real root \(\rho\). Let \(a\) be the
first proper (nonzero-clock) weighted \(\beta\)-live
clock by actual chronological appearance, and \(b\)
its second distinct proper weighted clock. They
exist: if there were at most one proper weighted
label, the square of its hull with zero would
annihilate the true scalar functional and have
positive ordinary integral. No ordering of clock
values is assumed. Let \(I\) be the entire physical
prefix *strictly before* the first \(\beta\)-live row
at \(b\). At every row of \(I\) the input
\(\beta Y(Y-a)\) is zero, including any vertical
rows, origin repeats or repeats at \(a\). Causality
gives zero outputs throughout \(I\). Its actual
scalar error is \(W M(Y)\), since \(T_1=0\).
Consequently the actual column \(d=W M(Y)\)
satisfies on this full prefix
\[
  d_i=
   \begin{cases}
        \beta_i a^3/6,&Y_i=a,\\
        0,&Y_i\ne a .
   \end{cases}
\]
Here \(J[y(y-a)](a)=-a^3/6\); at \(\beta\)-live
origin rows the primitive is zero as well. The
first weighted row at \(a\) forces \(M(a)\ne0\).
Thus all earlier \(W\)-active rows have clock
either \(a\) or \(\rho\), even when \(\rho=0\).
The remaining cases use different exact repairs.

### No \(W\)-active root row before the second weighted clock

If \(W\) is supported only at clock \(a\) through \(I\),
the vector \(Z=W(Y-a)\) vanishes throughout \(I\).
Use three **actual** rows, the first origin row,
the first weighted \(a\) and the first weighted
\(b\). Their evaluations of \(\beta,\beta Y,\beta Y^2\)
have rank three (all three scalar entries are
nonzero and \(0,a,b\) are distinct). A functional
\(\ell\) on these rows can take the values
\(0,0,-M_1\) on those three columns, respectively.
So
\[
                              N_*=N+Z\ell
\]
is causal: all rows strictly before the latest
source are untouched. It preserves the initial
zero row. It leaves the leading reads exact,
and its cubic multiplier is \(M-M_1(y-a)=M(a)\),
a nonzero constant. On every remaining scalar
or head read the correction adds only a multiple
of \(Z=W(y-a)\), whose degree one fits all the
required bounds. The original \(\beta,W\) and
the functional are unchanged. Thus \(M(a)W\)
is a genuine cubic head for the usual nine-read
contradiction under \(N_*\).

### An actual early root row

Suppose \(j_0\in I\) is any \(W\)-active row at
clock \(\rho\), which differs from \(a\).
For each \(j=2,3,4,5\), the input
\(\beta(Y^j-aY^{j-1})\) is zero through all of \(I\).
At \(j_0\), its scalar primitive contribution is
zero: either \(\beta_{j_0}=0\) or \(Y_{j_0}=0\).
Since \(W_{j_0}\ne0\), the actual signed read there
forces \(T_j(\rho)=aT_{j-1}(\rho)\). Starting
from \(T_1=0\), all \(T_j\) are therefore
divisible **as real polynomials** by the affine
\(M\). This does not divide any physical row by
a possibly vanishing value of \(M\).

For \(m=0,1,2\), the input \(dY^m=W M(Y)Y^m\)
agrees with \(\beta(a^{m+2}/6)Y\) through the
entire prefix up through \(j_0\), by the earlier
actual formula for \(d_i\). At \(j_0\) the
\(N\)-image of the latter is zero by the exact
linear primitive, again because \(\beta_{j_0}=0\)
or \(Y_{j_0}=0\). On the other hand
\[
          N(dY^m)
             = W\big(M_0 B_m+M_1 B_{m+1}\big)(Y).
\]
So the polynomial in parentheses vanishes at
\(\rho\) and is divisible by \(M\).
Its degree is at most \(m+2\), giving the
required \(dP_{m+1}\) after polynomial division.

We can use \(d=W M(Y)\) itself as the head,
nonzero by the actual first proper weighted
row. The scalar division gives
\(T_2/M=1\) and the subsequent scalar degree
bounds (one degree even better than needed).
Also \(\mathcal L(d)=\mathcal L(Yd)=0\) by the
three paid moments on \(W\). Thus precisely
the usual nine-read cubic no-go applies in
this case as well. The proof handles both
early vertical and earlier \(W\)-live origin
rows; it never folds physical stages or
assumes positivity of \(\beta\).

## 2. Exact binding to the sole remaining original \(M_3\) case

For \(k=1\) the true spaces in reverse order are
\[
 M_3=U_r+\mathbb Rq,\quad M_j=U_r+qP_{j-3}(Y)
              \quad(4\le j\le 7),
\]
using the terminal-zero \(M_7^0\) at the last grade.
Here \(U_r=\mathbb R u\) at one numerical clock
\(\tau\). Use the actual lower triangular earliest
same-clock pivot projection of the
[previous repair](../dirk14-m3-reverse-core-repair/README.md),
with cancellation \(\pi\), zero insertion \(E\),
\(T=I-E\pi\), and \(N'=\pi N E\).
The retained physical columns are
\(\beta=\pi v,\ W=\pi q\). Their full scalar functional
(summation) has exact moments through thirteen
on \(\beta\) and through ten zero on \(W\), since
\(q\in M_3=\operatorname{Ann}E_{10}\) and the
projection only removes a sum-zero local axis.
The true first reverse row and clock remain zero,
with \(\beta_1=b_s\ne0,W_1=0\).

Set \(H=\pi N u\in W P_1\), and
\(\gamma=v_p/u_p\) for the actual removed pivot \(p\).
The difference \(N'\pi z-\pi Nz=-\pi NTz\)
shows the first scalar corrections are
\(-\gamma H,-\gamma\tau H\). The previous
two-moment repair uses the literal origin alone
if the second coefficient is zero; otherwise the
origin and first retained proper weighted row at
\(a\). It is causal because \(H\) is zero strictly
before that row by the true projected second read.
The correction is a rank-one \(H\ell_0\).
In the repaired \(N_0\) the exact first two scalar
reads are restored and the cubic is
\[
                    W\delta +\gamma\tau(a-\tau)H ,
\]
where \(\pi d_{\rm ref}=\delta W\). The formula at
zero coefficient is interpreted by the same
first-two-moment interpolation. In all cases
this is in \(W P_1\). No invisibility assumption
on the original \(d_{\rm ref}\) is made.

For \(j=3,4,5\), before projection the actual scalar
primitive error belongs to \(M_{j+1}\); its projection
is in \(WP_{j-2}\). The projection correction and
the subsequent rank-one change are both in \(W P_1\),
hence within those same bounds. Finally the **four**
head reads \(qY^m\in M_{3+m}\) for \(m=0,1,2,3\)
advance to \(M_{4+m}\), ending in actual terminal-zero
\(M_7^0\) at \(m=3\). The projected head bounds are
exactly \(WP_{m+1}\); the two corrections are again
only affine \(W\) multiples and do not enlarge them.
Thus every hypothesis of §1 is paid by genuine
original data. This contradicts \(k=1\).

Combined with the separate cases \(k=0,2,3\), this
rules out the original real \(M_3\) double gain.
The \(M_4,M_5,M_6\) cases are unaffected.

## Verification and Lean scope

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 M3AffineClosure.lean
sha256sum -c SHA256SUMS
~~~

The exact scalar replay and four stock module Lean
runs verify the cleared nodal primitive, the three
moment correction weights and the degree-four
root-division identity. The uniform physical
causality and graded binding above are mathematical,
not a whole-tableau native theorem.
