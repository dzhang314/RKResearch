# The two-head full spread forces one of two actual cubic/dirty cores

**Result.** Retain real strict width-nineteen ordinary
ERK12 with original protected flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),
 \qquad \dim(F_6/U)=2.
\]
Here \(C=\operatorname{diag}(c)\), \(c=A\mathbf 1\),
\(Y=I-C\), \(U\) is the invariant part of \(F_6\),
and \(d=Ac-c^2/2\). Then one of the following
two genuine structures holds.

* The invariant \(U\) consists of one literal \(d\)-line
  and four supported clock lines of \(v=Ad\);
  \(F_3=\langle d,v\rangle\), \(F_4=\mathbb R d+vP_1(C)\).
  The original first five force \(c_4=c_5=2c_3\),
  \(v_4=-4v_3,\ v_5\ne v_4,\ Av=(c_3-C)v\).
  If there are at least six effective global \(F_6/U\)
  head labels, \(v^2\in U\), so \(v_5=0\); physical6
  is then fresh and has the exact formula below.
  The actual grade-five head is \(A((C-c_3I)v)\)
  and genuinely begins at physical5.
* The invariant \(U\) consists of the five actual
  indicator lines of the dirty support of \(d\).
  Their nonzero amplitudes are a genuine quadratic-fit
  polynomial \(D(c)\) of degree at most two.
  At the first actual stage with \(d_i=0,\ c_i\ne0\),
  at least three distinct dirty predecessor clock
  groups have nonzero taps, and
  \(\int_0^{c_i} X D(X)\,dX=0\).
  Necessarily \(D(0)\ne0\).

The smaller local clock escape cannot occur.
These are necessary conditions retaining original
repetitions and signs, not an exclusion of \(r=2\).

## 1. Actual ranks before the second clock spread

Use true grade equal to rooted size minus one,
and the
[actual full-spread ranks](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four).
They give \(f_4=3\), \(\dim U=5\), and
\(F_6=U+wP_1(C)\) with at least four effective
global \(w\)-labels. Degree overflow under genuine
clock marks makes \(F_4\subset U\) and
\(F_5\subset U+\mathbb R w\).
Its last head layer is nonzero, or
\(F_5+CF_5\subset U\).
Hence \(P=F_5\cap U\) has rank four.
The actual \(F_4\) is not invariant:
the generic
[invariant-intermediate Hermite lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=4\) would force \(f_4-f_3\ge2\),
while \(f_3\ge2\) by the first-three
no-duplicate argument of the
[rank-three exit](../erk12-nineteen-full-spread-r3-exit/README.md).
Thus \(F_4+CF_4=P\).
Choose an actual representative \(w\in F_5\)
of its nonzero quotient by \(P\); its global
head coefficient is a nonzero constant, so
this is also a valid representative of the
global head. Then \(F_5=P+\mathbb Rw\), and independence
of \(w,Cw\) modulo \(U\) gives \(P+CP=U\).

For clarity the following lower cyclic argument
is entirely finite-dimensional. If
\(V=F_4\), form \(V^{(0)}=V\) and
\[
        V^{(j+1)}=\{x\in V^{(j)}: Cx\in V^{(j)}\}.
\]
The first dimension loss is one, by
\(\dim(V+CV)=4\). For \(j\ge1\),
the map \(x\mapsto Cx\) from
\(V^{(j)}\) to \(V^{(j-1)}/V^{(j)}\)
has kernel \(V^{(j+1)}\).
Thus each further loss is at most one;
if it is zero, \(V^{(j)}\) is invariant
and the chain is stable. Let \(U_0\)
be its eventual invariant core and
put \(k=3-\dim U_0\).
Choose \(g\in V^{(k-1)}\setminus U_0\).
The first \(k\) iterates are in \(V\)
and independent modulo \(U_0\):
otherwise a first dependence would
give an invariant cyclic space inside
\(V\), contradicting \(g\notin U_0\).
Therefore the literal spaces are
\[
 F_4=U_0+gP_{k-1}(C),\quad
 P=U_0+gP_k(C),\quad U=U_0+gP_{k+1}(C).
\]
The last is invariant of rank five, so \(g\)
has exactly \(k+2\) effective numerical
labels modulo \(U_0\), by localization
of a cyclic space for a diagonal operator.
The genuine \(F_3\) and \(CF_3\) are
both in \(F_4\), so its \(g\)-degree
is at most \(k-2\), by those distinct
effective labels (\(P_{-1}=0\)).
That room has dimension two.
As \(f_3\ge2\), it is exactly
\(F_3=U_0+gP_{k-2}(C)\).

If \(k=1\), \(F_3=U_0\) is invariant
of rank two, and the genuine \(d^2\in F_4\)
is supported on at most two \(d\)-clocks.
It cannot have its constant \(g\)-head
at all three effective labels, so
\(d^2\in F_3\).
The
[invariant cubic two-space theorem](../erk-invariant-rank-two-first-five/README.md)
then gives a forbidden actual duplicate.
Thus \(k=2,3\).

## 2. The two-layer lower head \(k=2\)

Now \(U_0\) is a single invariant line.
Since \(d,Cd\in F_3=U_0+\mathbb R g\),
one has \(d\in U_0\): a nonzero \(g\)
coefficient would overflow its constant
room under the actual first mark.
In particular \(U_0=\mathbb R d\)
at \(\theta=c_2\ne0\).
The true \(v=Ad\) is not in that line
or the first-three duplicate argument
would apply. Take \(g=v\) as actual
head, using its nonzero constant
coefficient and making no row change.

The genuine \(d^2\in F_4\) is one-clock,
so its degree-one \(v\)-head vanishes
on the other effective labels.
Thus \(d^2=d_2d\).
The product \(dv\in F_5\) is also one-clock.
Its constant global \(w\)-head vanishes
on the other global effective labels,
so \(dv\in P=\mathbb R d+vP_2(C)\).
Its degree-two \(v\)-head vanishes on
at least three other \(v\)-labels
(there are four), so \(dv\in\mathbb R d\).
The physical2 value is zero, hence
\(dv=0\).
In particular \(v\) is nonzero only on
its four effective clock labels:
any \(v\)-localization in the \(d\)-line
is zero by this disjointness.

With \(t=c_3\), the original low shapes are
now exactly those of the first two sections of
the
[actual first-six calculation](../erk12-nineteen-nonneutral-four-three-first-six/README.md#1-the-actual-primitive-inlet-and-physical-fourth-row)
with \(v\) in place of its cubic head.
Specifically \(d_3=0,\ t\ne0\),
\(v_3=-\theta t^2/4\): otherwise \(d_3=d_2\)
on its dirty clock or \(c_3=0\) would give
a literal duplicate.
The genuine \(Av\in F_4=\mathbb R d+vP_1\)
vanishes at original 2 and 3, so
\(Av=\alpha(C-tI)v\).
The calibrated cubic/quartic primitive and
their actual fourth and fifth taps in that
calculation require only these low shapes
and \(dv=0\); they do **not** use the
later proof's complementary cubic fit.
They give
\[
 c_4=c_5=p=2t,\quad d_4=d_5=0,\quad
 v_4=-4v_3,\quad v_5\ne v_4,\quad A_{54}\ne0,\quad
                       Av=(tI-C)v .
\]
Now \(w'=A((C-tI)v)\) is a genuine grade-five
input, zero through original4 and with
\(w'_5=(p-t)A_{54}v_4\ne0\).
Its \(4,5\) reads are independent from \(v\).
But every \(P\)-read at these actual same-clock
nondirty peers is a multiple of \(v\);
therefore \(w'\notin P\) and it can be taken
as the actual global head \(w\).
In particular the effective global head
at \(p\) has been physically revealed there.

If there are at least six effective global
\(w\)-labels, the genuine \(v^2\in F_6\)
is supported on only four labels and
hence its affine global \(w\)-coefficient
vanishes at at least two independent
labels. It lies in \(U\).
Within each of its four clock blocks away
from the \(d\)-support, the \(v\)-line now
has constant nonzero amplitude.
In particular \(v_4\ne0,\ v_5\ne v_4\)
forces \(v_5=0\).
The sixth-row argument of the same
[first-six calculation](../erk12-nineteen-nonneutral-four-three-first-six/README.md#3-a-pure-fifth-grade-accessory-and-the-sixth-row-advance)
still applies: its only use of the square
was to exclude three different reads on
the same-clock affine \(4,5,6\) row line,
and \(v^2\in U\) already permits only the
two values \(0,v_4\) on those nondirty peers.
The honest sixth clock \(s\) is therefore
new and nonzero, with \(S=s/t\),
\[
 S\notin\{0,1,2\},\quad v_6/v_3=S^2(2-S),\quad
                    4 A_{65}/t=S^2(S-1)(S-2)\ne0 .
\]
This optional six-effective-label guard is
kept explicit; the first-five and genuine
new-head claims did not need it.

## 3. The three-layer dirty head \(k=3\)

Here \(U_0=0\).
The true \(d,Cd\in F_3=gP_1\) force
\(d\) to have constant \(g\)-coefficient.
It is nonzero, so take \(g=d\).
The actual \(U=dP_4\) now has exactly
five distinct clock blocks with nonzero \(d\)-reads.
The true \(d^2\in F_4=dP_2\)
has an exact representation \(d^2=dD(c)\)
for some genuine \(D\in P_2\).
Thus \(d_i=D(c_i)\ne0\) at each actual
dirty stage; repeats are retained.
In particular the five localized generators
are their support indicators up to the
nonzero constant amplitudes. Also the
true \(Ad\in F_3=dP_1\) vanishes at the
actual 2 read, so \(Ad=\lambda(C-\theta I)d\).

Let \(i\) be the first physical stage with
\(d_i=0,\ c_i\ne0\); it exists by the
protected terminal's \(F_6\)-read.
Write \(s=c_i\ne0\).
Both \(Ad\) and \(A(Cd)\) are supported
inside the actual dirty room since they
are genuine grades three and four.
Their \(i\)-reads are zero.
For each earlier dirty clock \(a\), let
\(x_a=\sum_{j<i,\ c_j=a,\ d_j\ne0}A_{ij}d_j\).
These two reads give \(\sum x_a=\sum a x_a=0\).
If the nonzero \(x_a\) occupied at most two
distinct labels, both equations would
kill each one. Every earlier nonzero
clock is dirty by firstness and on each
of its actual dirty blocks \(d_j=D(a)\ne0\).
Thus the actual quadratic moment would give
\[
       s^2/2=(Ac)_i=\sum_a a\,x_a/D(a)=0,
\]
contrary to \(s\ne0\). Hence at least three
dirty clock groups have nonzero \(x_a\),
counting a possible actual dirty zero-clock
group when it occurs. In particular \(i\ge5\).

On the whole earlier prefix \(c_j d_j=c_jD(c_j)\):
it holds at every nonzero donor by firstness
and is automatic at zero.
At physical \(i\) the genuine scalar primitive
defects of grades \(2,3,4\) all vanish,
since \(F_4=dP_2\).
Consequently the literal \(A(Cd)\)-read is
\[
                  0=\int_0^s X D(X)\,dX .
\]
If \(D(0)=0\), then \(d_j=D(c_j)\)
on all earlier rows, including clean zeros.
The \(Ad\)-read would also give
\(\int_0^s D(X)\,dX=0\).
Writing \(D=aX+bX^2\), the resulting two
equations have nonzero determinant
\(s^6/72\) for \(s\ne0\).
Thus \(D=0\), contrary to \(d_2\ne0\).
This proves \(D(0)\ne0\) with no
sign assumption on \(s\) or its taps.

## 4. A common exact outgoing rank

For either lower core, the original
\(AU\) contributes exactly one dimension
outside \(F_6\).
The upper cap is one because its genuine
\(P=F_5\cap U\) of rank four has \(AP\subset F_6\).
For the lower cap apply the outgoing
nodal/Hermite lower-bound part of the
[invariant-intermediate argument](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
to \(U\) and \(Z=F_6+AU\) with \(n=6\).
Its lower bound uses only the invariant \(U\),
ordinary zero pure pools, and the true scalar
primitive defects through input degree five
inside \(Z\). There are at least three
true distinct nonzero constant failures
from ordinary positive moment tests.
In its proof, for the first three such
failure clocks \(a_1,a_2,a_3\), the input
\(H(X)=X(X-a_1)(X-a_2)\) is multiplied
by every scalar polynomial of degree at
most two, clearing predecessors by one
localized \(U\)-vector and its marks.
A zero primitive class would force its
scalar primitive to vanish twice at
\(0,a_1,a_2\) and once at \(a_3\),
which is impossible in degree at most
six unless that input is zero.
Thus \(\dim Z-\dim U\ge3\).
Since \(F_6/U\) has rank two, \(AU\)
cannot all stay in \(F_6\).
This use deliberately does not assert
\(F_5\subset U\); the upper cap above
uses its actual four-dimensional intersection.

The characteristic-zero scalar computation
for the first-five/fresh-six cases is the
unchanged
[first-six replay](../erk12-nineteen-nonneutral-four-three-first-six/replay.py).
The rank and pure support restrictions
are written proofs. No native Lean or
width-nineteen lower improvement is claimed.
