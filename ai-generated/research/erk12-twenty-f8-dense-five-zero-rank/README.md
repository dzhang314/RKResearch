# Two zero-rank escapes are impossible for the dense-five width-20 chart

This removes the zero-paired rank and whole-zero-mean
branches from the
[variable dense-F8/R6/S8 chart](../erk12-twenty-f8-dense-five-regular/README.md).
It changes no unrestricted real stage bound and supplies
no new tableau. The first lemma is an old-bank theorem
independent of the forward head and scalar mesh.
The second concerns the actual fixed variable-horizon
dense-five forward head, and uses its genuine source contact.

## A real six-row cubic old bank cannot have a whole-zero-mean fourth span

Let \(L\) be the strict six-row old primitive and
\(c=L\mathbf1,\ C=\operatorname{diag}c\).
Use a cubic decoder true through actual reverse word
length three, with both literal endpoint observations
true through length four. The true
[old structure](../erk12-twenty-f8-r6-prefixed-span-forced/README.md)
says that the actual words of length at most three span
all six row data, and the genuine literal old endpoint
row \(b_R\) equals \(I_1D_R\) there, hence on every input.
If \(\int \sigma=0\) on the whole true length-four
excess span \(V\), then \(b_R\) pays every actual
word through length four. This claim does **not**
need the extra order-five tree with two size-two children;
it is specifically a linear word assumption.

On each old word of length at most three,
\[
                   b_R L=b_R(1-C),
\]
because the nominal identity is
\(\int_0^1 I_Yw\,dY=\int_0^1(1-Y)w\,dY\).
The actual length-\(\le3\) span is all six coordinates,
so this is a physical row identity. The length-four
chain gives \(b_RL^4\mathbf1=1/120\). By strictness
the endpoint row must be last (sixth), its coefficient
on the fifth old row nonzero, and the fifth row's tap
from the fourth nonzero. Use zero-based old indices:
\((b_R)_4 L_{43}\ne0\). The column 4 of the physical
identity therefore gives \(c_4=1\).

Put \(q=b_RL=b_R(1-C)\). It is supported on indices
\(0,1,2,3\); its coefficient \(q_3=(b_R)_4L_{43}\ne0\).
It pays the actual four scalar moments
\[
 q c^j=1/[(j+1)(j+2)],\qquad j=0,1,2,3.
\]
There must be at least two distinct nonzero clocks
in its allowed support: a single nonzero clock would
have to be both \(1/2\) and \(3/5\) from consecutive
ratios of its moments. Thus the three columns
\(\mathbf1,c,c^2\) restricted to the first four
physical rows are independent.

Let \(d=Lc-c^2/2\). The earliest nonzero old clock,
necessarily among those first four, has nonzero
\(d=-c^2/2\). The restrictions of
\(\mathbf1,c,c^2,d\) to these four rows have rank four.
Otherwise \(d=u c+v c^2\) there, using its zero origin
value. But
\(qd=qCd=0\), from \(q=b_R(1-C)\) and the paid
nominal-zero words \(d,Cd,C^2d\).
The two weighted moments give
\(u/6+v/12=0,\ u/12+v/20=0\).
Their determinant is \(1/720\ne0\), so \(d=0\)
on the four rows, contradiction.

For every true word of length at most two,
\[
        b_R C L w_{\rm old}
           =\tfrac12 b_R(1-C^2) w_{\rm old},
\]
because this is the exact nominal
\(\int_0^1 YI_Y w=\frac12\int_0^1(1-Y^2)w\);
its longest actual context has length four.
The difference row is supported on the first
four indices by \(c_4=1\) and strictness. Its tests
include the four just independent physical columns.
It vanishes identically. Subtract from \(b_R L\)
to obtain \(qL=\frac12b_R(1-C)^2\).
At column 3 the left side is zero by chronological
support of \(q\), whereas the right side equals
\(q_3(1-c_3)/2\ne0\): the nonzero \(q_3\) and
\(q=b_R(1-C)\) ensure \(c_3\ne1\).
This is impossible. Therefore the actual \(V\)
is always meanful in the stated six-row old bank,
without any scalar positivity hypothesis.

## The paired \(A_h\equiv0\) boundary for the actual dense head

Now use the distinct live eight-site degree-eleven
scalar mesh and the literal fixed dense-five head
of the [regular reduction](../erk12-twenty-f8-dense-five-regular/README.md),
with the original endpoint and pivot guards.
Its actual \(H\) is the three-dimensional contact
kernel on \(B_5=X(X-1)\mathbb R[X]_{\le3}\):
\[
 \Lambda(h)=h(a)-\omega h(b),\quad
 a=\frac{12\theta^2-45\theta+40}{15(\theta-2)^2},
 \quad b=2/\theta,\quad
 v=\theta a,\quad \omega=v^3(3v^2-15v+20)/16.
\]
The already established actual scalar long reads
are \(K_h=(A_h+B_hX)G\) on the six nonendpoints,
\(\delta(\sigma)=\kappa_\sigma G\),
where \(G=G_5\) for \(X(1-X)dX\) and \(g=G(1)\).
If \(\kappa\equiv0\), the first reverse row has
\(I_l\sigma=0\) on \(V\). Since the two functionals
\(\int,I_l\) on \(B_4\) are independent at
\(l\notin\{0,1\}\), the dimension bound \(\dim V\ge2\)
makes \(V=\ker I_l\) meanful and two-dimensional.
The
[old-plane theorem](../erk12-twenty-eight-site-cubic-old-plane/README.md)
then applies with \(\nu=0\), forcing
\(S=Y^2(Y-1)^2\in V\); but \(I_lS\ne0\) for any
real \(l\ne0\). Thus \(\kappa\) is not identically zero.

If \(A_h=0\) for all \(h\), the exact paired
size-twelve gate gives \(B_h=-I_1h/g\) since
the actual \(u_1\ne0\) and some \(\kappa_\sigma\ne0\).
In the **last nonendpoint column** \(s=x_5\)
the reverse chronological \(C_h\) value is zero.
Therefore
\[
                 I_s h-\frac{sG(s)}g I_1h=0\qquad(h\in H).
                 \tag{1}
\]
This uses the true last forward primitive, not a
new scalar moment imposed at a different stage.
We show this functional cannot be a multiple of
\(\Lambda\) on \(B_5\).

Evaluate (1)'s functional on \(X^{j+1}(X-1)\),
\(0\le j\le3\), and divide by the guarded
\(s(s-1)\). The resulting four polynomials \(D_j(s)\)
have exact gcd one. Hence their vector is not zero.
If it were proportional to
\(L_j=P(a)a^j-\omega P(b)b^j\), \(P(X)=X(X-1)\),
both actual atom weights would be nonzero:
\(a,b\notin\{0,1\}\), \(a\ne b\), and
\(v^3(3v^2-15v+20)\ne0\) on the specified head.
This includes all allowed signed/exterior head
clocks. It follows
\(M=D_1^2-D_0D_2\ne0\) by the elementary two-atom
Vandermonde determinant.

Put
\(A=D_1D_2-D_0D_3,\ B=D_2^2-D_1D_3\).
The two-atom recurrence forces \(a+b=A/M,\ ab=B/M\).
The relation of the two actual head clocks,
\(a=(24-45b+20b^2)/(30(1-b)^2)\),
thus gives the actual guard-preserving equations
\[
  F=Mb^2-Ab+B=0,\qquad
  E=30(1-b)^2(A-Mb)-M(24-45b+20b^2)=0.
\]
Also \(W=\operatorname{num}(D_0L_1-D_1L_0)=0\),
where \(v=2a/b\) in the exact weight \(\omega\).
Its only input denominators are nonzero at
\(b\ne0,1\) on this chart. The rigorous exact
resultants in \(b\) of \((F,E)\) and \((F,W)\)
have respective degrees 40 and 112 in \(s\), and
**gcd one** over \(\mathbb Q[s]\).
Therefore no such \(s,\theta\) exists, even across
the real signed/exterior branches. This did not
divide by \(D_0\), \(D_1\), a particular contact weight
or a fitted scalar rank.

## Remaining actual scope

For this guarded dense-F8 family the genuine paired
\(A_h\) is not the zero covector. The true old plane
is meanful, has rank two by the paired endpoint
identity, and must contain \(S\) by the old-plane
compatibility proof. Thus the sole remaining plane
is
\(\langle S,Y(Y-1)(Y-\tfrac12)(Y-l)\rangle\).
This does not assert it has a complete real solution
or that its regular scalar boundary guards are automatic.

Run **SYMPY_GROUND_TYPES=flint python3 -B verify.py**
and **sha256sum -c MANIFEST.sha256**.
The verifier checks exact original last-column polynomials,
contact denominators, moment determinant and resultant gcd.
The old chronology argument is the general proof above.
