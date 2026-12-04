# No zero fourth dirty clock in the clean-first two-layer late-surplus chart

**Theorem.** The real nineteen-stage ERK12 late-surplus full-spread
one-adjoint-escape chart with \((r,q)=(2,3)\), two forward layers and
the clean-first inlet, cannot have \(c_8=0\). In combination with
the alternative-inlet exclusions, the remaining two/three case has
**nonzero fourth dirty clock**, with \(c_9=c_8\) at the first clean
reading there. The unrestricted real minimum is not settled.

Unlike the older zero-clock exclusion for the four-adjoint rank-four
case, this proof works with the **actual fifth direction** of the
seventh-grade clean readings. A generic rank-nine assumption would
give the wrong proof here.

## 1. Four known clean readings, and a fifth-degree column vanishing through ten

Use the [true tenth-stage result](../erk12-late-surplus-two-layer-q-first-uniform-ten/README.md).
Normalize clocks and \(A\) by \(t=c_3\ne0\). The first clean
nonzero clocks are \(2,z,a,b\) at stages \(5,7,9,10\);
\(a,b\) are the two distinct roots of its displayed quadratic.
The four dirty \(v\)-clocks are \(1,2,z,0\) and the disjoint
\(d\)-stage is physical 2. Write \(X\) for a normalized scalar clock,
\(H=X(X-1)(X-2)(X-z),\ B=JH,\ B_1=J(XH)\), with \(J\) primitive
from zero. Subtract the necessary multiple of \(d\) from \(H(c/t)\)
to form the genuine grade-four column \(m\) which vanishes through 8.
Let \(u=Am\), of grade five. The first global commutator
\(\mathcal Rm=0\), where \(\mathcal Rw=A(Cw)+A^2w-CAw\),
uses only the true sixth-grade rank, as in the preceding proof.
It yields \(Am=ACm=0\) through 10. Thus all four clean values are
\(W=5B(X)\). The [four-clean scale calculation](../erk12-nineteen-two-layer-fourth-dirty-zero-rank-exit/README.md)
applies before its conditional assertion about the entire seventh
space: substituting these readings in the undivided affine marker
gives \(R_0(z,t)=R_1(z,t)=0\). Its exact degree-95 resultant factors as
\[
 \mathrm{const}\; z^{15}(z-2)^{10}P(z)^{10}
              (3z^2-9z+4)^{10}G_{30}(z),
 \qquad P(z)=3z^2-15z+20>0 .
\]
The fourth factor is nonzero by the earned quadratic leader. Thus
only the irreducible degree-thirty \(G_{30}\) remains, with twelve
real roots. The linked determinant on the four clean columns
\(W,CW,C^2W,(JF)(c)\) is nonzero, by its original independent
degree-95/75 gcd (here and below \(F\) is in physical units). We
do **not** infer from four independent readings that \(F_7/U\) has
dimension four.

At a simple place \(z=183\bmod1021\), the two scale polynomials
retain degree five and have linear gcd, forcing \(t=32\) there.
The earlier two clean roots reduce to \(32,194\) in either order;
neither is an old dirty label. In particular the true graded inputs
\(\mathcal P_5,d,v\mathcal P_2(C)\) span the first ten coordinates:
after removing the separate \(d\)-axis, scalar interpolation
prescribes the values on the six labels \(0,1,2,z,a,b\), and
\(v\mathcal P_2\) separates the three dirty/clean contrasts
at \(0,2,z\). The true calibrated marker is
\(W=W_n/M\) on nonterminal clean stages, with
\[
 M=3(L_0+X L_1),\qquad W_n=-2S_0 X D_5(tX),
\]
using the original \(S_0,L_0,L_1\) of the scale calculation.
\(L_1\ne0\) and the normalized root \(e=47\) of \(M\) has
\(F(te)\ne0\) at this place. The original marker is therefore
coprime to \(F\), and by the [clean-residue
theorem](../erk12-late-surplus-two-layer-clean-poles-and-repeats/README.md)
no matched pair anywhere can vary in \(W\). In particular 11 must
be a fifth distinct clean: a matched profile would give identical
incoming rows on our ten-dimensional prefix via its grade-six
primitives, hence an impossible eighteen-stage contraction.

The first global commutator gives the following *actual* primitive
on clean rows:
\[
 (Au)_X=X B(X)-B_1(X)-
       \left(S_5(X)+(3+z+X)/5\right)W_X,\qquad
            S_5(X)=-[X(z-2)^2+z^2-7z+12]/P(z).
\]
Indeed \(u=Am\) has clean value \(B-W/5\); \(ACm\) has clean value
\(B_1+[S_5+(3+z)/5]W\), and \(A^2m=CAm-ACm\). At 11, \(Au=0\)
by strictness. Substitution of the marker in this primitive gives
a polynomial which vanishes also at \(0,2,z,a,b\); removing their
degree-five hull gives a quadratic of unit leader at the chosen
place. Its two possible 11-clock residues are \(485,508\), simple
and distinct from all four earlier clean probes. On the respective
roots, the numerator \(MB-W_n/5\) of \(u_{11}\) is \(805,61\);
in particular \(u_{11}\ne0\). The grade-five inputs now span all
eleven coordinates.

## 2. Obtain the extra seventh-grade measurement rather than presuming it absent

Write \(x\) for the fifth clean clock. Evaluate the genuine
seventh-grade pure \(T=\mathcal R(Cm)\). It is zero through 10:
the initial \(m\) is zero through 8 and the compensated
\(A_{10,9}m_9\) is zero. At 11, only stages 9 and 10 can provide
nonzero \(m\)-inputs. Write \(\alpha=A_{11,9}m_9,\ \beta=A_{11,10}m_{10}\).
We have \(\alpha+\beta=u_{11}\) and, by \(\mathcal Rm=0\),
\((a-x)\alpha+(b-x)\beta=0\). Also \(A^2(Cm)=0\) at 11 because
\(ACm=0\) through 10. Consequently
\[
          T_{11}=a(a-x)\alpha+b(b-x)\beta
                         =-(a-x)(b-x)u_{11}\ne0 .
\]
With the preceding four independent readings this proves rank **five**
on the five clean probes; the original five indicator representatives
now complete the actual rank-ten \(F_7\). Apply this to \(\mathcal R u\):
it is a true seventh-grade pure, has zero scalar model by ordinary
integration by parts, and vanishes through 11 since \(u=0\) through
10. Therefore \(\mathcal R u=0\) on the whole original tableau.

Stage 12 again cannot be a match by grade-five spanning, since the
head is constant on each status and clock by the coprime marker and
the residue theorem. It is a sixth new clean, say \(x'\). The new
commutator gives \((x-x')(Au)_{12}=0\), from strictness and the
single possible \(u\)-reading at 11. Thus \(Au=0\) at 12 and
\(A_{12,11}=0\). The new clean must be the other root of the same
quadratic. Irreducibility, the simple chosen place, the scale
gcd with retained leader and both fully split quadratics justify
lifting the nonzero guards for either actual ordering. No free
tableau parameter is reduced.

## 3. Compare with the first measured reverse scores

The eleven nonterminal clean labels now have monic hull \(H_c=G N\)
by the clean-residue theorem, since the marker is coprime to \(F\).
Its seven known roots reduce in physical coordinates to
\(0,64,751,3,82,205,941\). As in the [two-layer backward
comparison](../erk12-late-surplus-two-layer-u-first-complete/README.md),
\(H_c\) must contain the backward half \(u_*\) and the double
\(v_*=2u_*-1\) in forward clock units. Even if the compensated score
\(B_{\rm back}\) is not clean at its measured double, \(b\) itself
is then clean, \(h\) is supported on that double, and
\(b_{18}=-2h_{18}\ne0\) supplies a clean at the same numerical
label. The carrier is clean on all labels away from the double.
Two of the three original measured ratios at \(u_*\) and the first
two new scored labels must have the identical nonzero value of
\((1-j)^2(v_*-j)T_*(j)Q_*(j)/F(j)\), provided they are off both
localized reverse support clocks and are not fixed zeros; this is
an individual identity, not a statement about arbitrary pooled
ratios.

The same terminal-removed Cauchy congruence
\(L H_c+T_*Q_*^2=0\bmod F\) makes the four remaining roots a monic
quartic pencil. In ascending coefficient order, the reduced basis is
\[
 D_0=(717,792,639,0,1),\quad D_1=(13,210,464,1),\quad
              T_0=(0,229,733),\quad T_1=(0,957,523).
\]
The three-by-three leading minor is nonzero, the pencil has no
basepoint, and neither the known labels nor the degree-six unknown-pair
eliminant has any problematic collisions. The checker again enumerates
fourteen known/unknown plus six unknown/unknown ordered doubling
choices, in their full splitting extensions. In each of all twenty
grids the nine eligible ratios are nonzero and pairwise distinct;
the eleven distinct labels omit 1. No nonzero fixed coincidence
occurs except \(u_*=1/2\) in the \(v_*=0\) grid.

One refinement matters here because dirty 8 itself has zero forward
clock. In the \(v_*=0,\ u_*=1/2\) exception, if \(B_{\rm back}\) is
not clean then \(h\) is also supported at the double; both subsequent
new measured labels are immediately unexceptional. If \(B_{\rm back}\)
is clean, its first nonzero measured double is a nonterminal clean
origin different from literal 1; the exceptional doubled repeat
precedes further new reverse scores too. If this repeat is clean
there are three clean zeros, so their matching \(E_6\) readings give
two coordinate differences in \(K\). If it is dirty, its \(B_{\rm back}\)
is zero and the independent measured pair forces \(g\ne0\).
The particular dirty-zero indicator is annihilated by \(g\), so
another dirty-zero occurrence is required. The head on this dirty
block is constant (the marker is coprime to \(F\)), and hence these
two dirty zeros give one coordinate difference in \(K\), independent
of the difference of the two clean zeros. In either case both
dimensions of \(K\) are supported at forward zero, so the two new
measurements have distinct, eligible labels whose ratios would
have to coincide. An unexceptional forward zero at any other grid
cannot itself be a measurement, since a later backward score is
required and a second matching clean zero would create an unsupported
coordinate difference in \(K\). This finishes the exact chart
exclusion, not a new Lean theorem or a global stage bound.
