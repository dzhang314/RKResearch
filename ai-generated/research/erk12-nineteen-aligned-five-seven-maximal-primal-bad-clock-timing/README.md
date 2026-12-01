# Both bad head clocks must occur before the first honest ERK12 receiver

**Result.** In the real protected aligned width-nineteen
\((f_5,f_6)=(5,7)\) full-spread chart with true
\(\dim L_4=4,\dim L_5=5\) and maximal primal head \(r=7\),
both nonzero bad head clocks must occur physically
before the first nonzero honest receiver. Before the
first bad clock there are **three or four** distinct
dirty predecessor labels; by the first nonzero honest
receiver there are at least five. The result does not
assume the exact polynomial identity \(FR=PQ\), or
assume the bad clocks are fixed model roots. Thus it
applies to the genuinely unsolved low-fit \(q=2,3\)
cells, but does not exclude either entire low-fit cell.

Use the actual setup of the
[maximal-primal many-head packet](../erk12-nineteen-aligned-five-seven-maximal-primal-many-heads/README.md).
In particular \(F_6=wP_6(C)\) with actual full spread,
\(d=wR(c)\) for the true quadratic pure \(d=Ac-c^2/2\)
with \(\deg R\le2\), \(F_4=dP_2(C)\), and
\(d^2=dP(c)\) with \(0\ne P\in P_2\).
A dirty row has \(d_i\ne0\), hence \(d_i=P(c_i)\).
An honest row has \(w_i=0\), hence every actual \(F_6\)
read there is zero. A bad head clock has some \(w_i\ne0\),
\(d_i=0,\ P(c_i)\ne0\); it is a root of \(R\), so there
are at most two such labels. Its possible zero clock is
retained in the tests, all of which initially contain an
\(X\) anchor. The first nonzero honest clock \(x\) exists
and lies among the five positive fixed roots of \(D\)
by the earlier actual \(Bw\in K\) and weighted pool argument.
Do not assume that this is the first living score, nor
that repeated physical peers have been merged.

## 1. No bad nonzero clock before the first honest receiver is impossible

Suppose that there is no nonzero bad predecessor of
the literal first nonzero honest row. The two actual
inputs \(C^j(P(c)-d)\), \(j=1,2\), are zero at all its
strict predecessors: dirty values match \(P\), clean
head values with nonzero clock cannot be bad, and
all earlier honest rows are at zero. Hence their true
advances give \(J[XP](x)=J[X^2P](x)=0\) since this
row is honest through six. By the real two-by-two
moment Gram, \(P\) is a nonzero multiple of
\[
                        P_x(X)=10X^2-12xX+3x^2.
\]

At this same first honest receiver the genuine
\(A(C^j d)\) tests, \(0\le j\le3\), all vanish:
their true grades are \(3,\ldots,6\) and they are
pure. If at most four distinct dirty predecessor
labels had appeared, these four Vandermonde reads
would kill the aggregate tap on dirty rows at each
label (the factor \(P(c)\) is nonzero there).
The possible remaining nonzero donors are clean
and at roots of \(P\), at most two different clocks,
besides clock zero. The actual scalar polynomial
\(H(X)=X\prod(X-a)^2\), with \(a\) ranging over
these at most two nonzero clean donor labels,
would give zero original tap. Yet \(H\) has degree
at most five, and \(JH(x)>0\) because \(x>0\).
Its strict primitive is genuinely paid at this
honest row through grade six, a contradiction.
Thus at least five distinct dirty labels occur before
this actual first honest nonzero receiver.

Now the true input \(v=C(P(c)-d)\) vanishes on the
whole actual prefix before it. Its strict advance
also vanishes on that prefix. By \(Av\in E_4\) with
scalar model \(J[XP]\) and \(F_4=dP_2(C)\), there is
a fixed \(S\in P_2\) such that at all those earlier
dirty labels
\[
                         J[XP](c_i)=P(c_i)S(c_i).
\]
Five roots of the difference of degree at most
four force \(P\mid J[XP]\). This is impossible:
\[
                         J[XP_x](X)=\tfrac12X^2(X-x)(5X-3x),
\]
and \(P_x\) is nonzero at its three possible roots
\(0,x,3x/5\), with \(x\ne0\).
This pays the chronology directly; no second honest
receiver or unearned true grade-five condition is used.

## 2. Exactly one bad nonzero predecessor is impossible over the reals

Suppose exactly one distinct nonzero bad label \(a\)
occurs before the first honest nonzero row \(x\).
At the **first actual bad row** with that label, the
true input \(C(P(c)-d)\) has zero strict predecessors.
Its model is \(XP\), its advance is through grade four,
and the grade-four pure value there vanishes because
\(d=0\). Thus
\[
                              J[XP](a)=0 .
\]
This remains true if that bad label has many later
physical peers. At the first honest \(x\), use the
two true inputs \(C^j(C-aI)(P(c)-d)\), \(j=1,2\),
of grades at most four and five. They clear every
earlier read, including any repeated bad \(a\) or
bad zero stage. Their true scalar primitive values
at \(x\) are therefore zero.

After rescaling the scalar variable by \(x\ne0\),
write \(\lambda=a/x\ne0\) and express the nonzero
polynomial \(P(xX)\) in the basis \(1,X,X^2\).
The three scalar moment equations, after removal
of the nonzero scaling factors, have coefficient
rows proportional to
\[
 \begin{pmatrix}
  6&4\lambda&3\lambda^2\\
  20-30\lambda&15-20\lambda&12-15\lambda\\
  15-20\lambda&12-15\lambda&10-12\lambda
 \end{pmatrix}.
\]
For the first row, one divides the first primitive
by \(\lambda^2\) and then clears denominators by 12.
For the next two rows the integrals of
\(X(X-\lambda)P(xX)\), \(X^2(X-\lambda)P(xX)\)
from zero to one have denominator clearance 60.
Their determinant \(p(\lambda)\) has the exact
positive identity
\[
 \begin{split}
 p(\lambda)&=150\lambda^4-420\lambda^3
                       +435\lambda^2-200\lambda+36,\\
 192p(\lambda)&=8(60\lambda^2-84\lambda+25)^2
                          +3(32\lambda-25)^2+37 .
 \end{split}
\]
Hence it is never zero over the reals, contradicting
the nonzero polynomial \(P\). No numerical interval for
\(a\) or chronology of its sign relative to \(x\) is used.

## 3. The remaining first-bad prefix lengths

As at most two bad clocks are possible, the preceding
arguments force both of them to be distinct and nonzero
and to occur before the first honest nonzero receiver.
Thus they are exactly the two roots of the nonzero
quadratic \(R\). Denote the first by \(a\) in physical
chronology and the other by \(b\); there is no assertion
that \(a<b\) numerically. Before the first \(a\) there is
no clean head row with nonzero clock (a clean head would
be at \(a\) or \(b\), both bad), and all honest rows are
at zero. At the first \(a\), the true \(Ad,A(Cd)\)
tests are through grades three and four and vanish
because \(F_4=dP_2\) and \(d(a)=0\).
If there were at most two dirty predecessor labels,
Vandermonde would kill their separate actual tap
pools, leaving only zero-clock donors and contradicting
the genuine \(Ac(a)=a^2/2\). There are thus at least
three dirty predecessor labels.

Again \(J[XP](a)=0\). Also \(P(0)\ne0\): otherwise
\(P(c)-d\) as well as its \(C\)-mark would clear all
earlier rows, and the actual grade-three and grade-four
pure outputs vanish at \(a\), giving both \(JP(a)=0\)
and \(J[XP](a)=0\). For \(P=XQ,\ Q\in P_1\), the
two-by-two weighted Gram after scaling by the nonzero
\(a\) makes \(Q=0\), impossible. In fact \(P\) does not
divide \(J[XP]\). Since \(J[XP](a)=0\) at a nonzero
\(a\), scaling by \(a\) shows the real polynomial \(P\)
has a simple real root between zero and \(a\) (the
signed integral becomes \(a^2\int_0^1 tP(at)\,dt\)).
For a linear factor \(X-r\), its own primitive
\(J[X(X-r)](r)=-r^3/6\ne0\).
For a quadratic with roots \(r,s\), they are both
real and, by the simple root and \(P(0)\ne0\),
distinct and nonzero. Its primitive at \(r\) is
proportional to \(r^3(2s-r)/12\); vanishing at both
would require \(r=2s,\ s=2r\), impossible.
A constant nonzero \(P\) could not have the initial
vanishing primitive. Thus \(P\nmid J[XP]\).

The same actual \(A[C(P(c)-d)]\) comparison as in
§1, on its zero prefix before \(a\), places every
earlier dirty label among roots of a nonzero polynomial
\(J[XP]-PS\) of degree at most four.
There are therefore at most four such labels.

Finally at the first nonzero honest \(x\) the four
genuine \(A(C^j d)\), \(0\le j\le3\), zero reads
would clear all aggregate dirty taps if at most four
dirty labels had yet appeared. All remaining donors
then lie at \(0,a,b\) (both nonzero clean head clocks
are bad and no nonzero honest row has yet appeared).
The actual squared donor hull \(X(X-a)^2(X-b)^2\)
would have zero tap but positive primitive at \(x>0\),
of paid degree five. Thus at least five distinct dirty
labels precede this first honest, as claimed. This
requires an actual new dirty label between the first
bad chronology and the first honest, but does not
assign its exact position relative to the second bad.

[replay.py](replay.py) and
[BadClockTimingArithmetic.lean](BadClockTimingArithmetic.lean)
verify the determinant and positive-coefficient square
identity by exact integers. All rooted and chronology
arguments are written. The two-bad-before-honest
residual is still open.
