# Four distinct singleton rows before the signed reverse repeat

This is an exact new chronological entrance to the real 8+12
DIRK14 search. It pays **all 63 physical low readings on seven
rows**. The pair at 1 is genuinely delayed to its seventh physical
position, after four distinct *nonrepeated* proper stages. Scalar
quadrature, the eighth row, and an order-fourteen tableau are not
claimed here.

## A causal reduction before the repeat closes

Use the same nine low laws as the
[regular repeated-pair fold](../dirk14-twenty-repeated-pair-gates/README.md):
the six scalar inputs through degree five, \(g,h,Yh\), with
\(g_f=1/6,g_d=-1/6\) at the pair and \(h_f=0\).
In particular \(\widehat A g=g/2+h\);
\(\widehat A h=hQ\), \(\widehat A(Yh)=hR\); and the scalar
contribution \(h Tf\) has
\(Tf=\lambda[Y^3]f+P[Y^4]f+C[Y^5]f\), where
\(P,Q\) are affine and \(C,R\) cubic.

Delete the first copy at \(Y=1\), double the retained
(second-copy) column, halve the retained repeat row, and add
\(1/4\) to that row's zero tap. This is causal even for
rows earlier than the second copy. In fact before the repeat
the first-copy tap is exactly \(6h\); at any singleton after
the repeat its difference from the later-copy tap is \(6h\);
at the repeat that difference is \(-1/2+6h_d\).
The first copy is trapezoidal, so its \(g\) multiplier on
scalars is fixed. Direct substitution gives the contracted
reads
\[
 Bf=Jf+p\,\mathcal L f,\qquad Bp=pQ,\qquad B(Yp)=pR,
 \qquad \mathcal L f=Tf-6f(1).
\]
The physical unpadded height is \(p\) at a singleton and
\(2p\) at the retained pair row. The first removed column
carried zero \(h\); the origin correction acts on zero
\(h\). Thus this is an exact row and column reduction, not
a chronological averaging assumption. Its inverse inserts
the first trapezoid and reconstructs its tap by the \(g\) law.

## The extra fourth singleton and the actual repeat condition

Before the repeat use the first three singleton clocks
\(r,u,z\) and heights from the
[third-delay ingress](../dirk14-third-delay-reverse-eleven/README.md).
Thus \(r,u\) are free and \(z=-ru(r+u)/(r^2-4ru+u^2)\)
under its true scalar and marked guards. For a proposed
fourth label \(v\), let \(p_0\in P_3\) interpolate the
first three heights and zero at the origin, and set
\[
  M_4=Y(Y-r)(Y-u)(Y-z),\qquad
  p=p_0+\epsilon M_4,\qquad K=(Y-v)M_4.
\]
The actual quadratic to pay \(\widehat A h=hQ\) on the
fourth singleton is \(Jp(v)=p(v)V(v)\), where
\(V=Q-\mathcal L p\) is affine. Its values on \(r,u\) are
the literal \(Jp/h\); the same value at \(z\) follows from
its paid reads. On the now four nonzero proper labels
fit \(C\) and \(R\) from the actual low degree-five and
first-marked reads. Equivalently
\(W=R-\mathcal L(Yp)\) is the cubic interpolant of
\(J(Yp)/p\) there.

The short divisions now take place entirely inside the
contracted causal chart:
\[
  Jp-pV=a_0K,\qquad J(Yp)-pW=Kb_1,\qquad
  JK+p\mathcal L K=Kc_2.
\]
Every numerator vanishes on the named nodes by its actual
reads, including \(BK=0\). The first quotient is constant
and the latter two have degree at most two. Put
\(A=YV-W\) and \(D=b_1-Ya_0\).
The same argument as the
[moving unsquared fifth gate](../dirk13-14-moving-fifth-square/README.md)
works for \(\mathcal L\), including its extra constant
functional. Namely integrate the first division, substitute
all three, and cancel \(p\) modulo \(K/Y\), using the
four live nonzero heights. This yields
\[
 a_0\mathcal L K=V^2-(1+V')A,\qquad
 a_0(c_2-V)=-2a_0 V-(1+V')D .
\]
If \(a_0K(1)A(1)\ne0\), the low system at the literal
repeat is therefore exact when
\[
   a_0 A(1)+D(1)V(1)=0,\qquad
   p_d=p(1)-D(1)K(1)/A(1).
\]
The first equation is *unsquared*. The actual final two
marked residuals reduce to its square and the displayed
linear relation for \(p_d\); this does not assert a root
from an interval containing zero.

## A strictly guarded exact literal fixture

Take \(r=1/2,u=1/5,z=7/11\). The resultant of the two
cleared equations for the fourth height and the actual
repeat has a factor
\[
  F(v)=5320v^4-21975v^3+30852v^2-18025v+3780 .
\]
Choose its unique root in \((.938,.939)\), with
\[
  \epsilon=
  \frac{-95(8288v^3-29041v^2+23345v-5292)}
       {3(532400v^4-1810464v^3+1880931v^2-759563v+100548)} .
\]
The replay substitutes this rational expression into **both**
actual equations over \(\mathbb Q[v]/(F)\) and checks all
denominators. It checks the joint derivative of the actual
two equations in \(v,\epsilon\), not only simplicity of the
resultant. Thus the ordinary two-variable implicit function
theorem applies to the equations with varying \(r,u\)
on this branch; the fourth and repeated heights are not
new independent controls. The root near .938 has fourth
height approximately \(-.00905\), and pooled repeated
height approximately \(-.00413\).

Independently the replay reconstructs each row of the
literal chronology \(0,1,1/2,1/5,7/11,v,1\) over the
quartic field, with every live feature pivot and all 63
outputs exact. The physical \(C_3\) and \(\lambda\) are
nonzero. No late weighted conditions or ordinary order
claim are smuggled into these low outputs.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
