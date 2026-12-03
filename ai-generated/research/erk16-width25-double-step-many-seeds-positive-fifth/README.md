# Width 25, at least sixteen seed rows: the positive fifth fit in the double advance

Let an original strictly explicit 25-stage tableau have ordinary order
sixteen over a field \(K\) with \(16!\ne0\). Put \(c=A\mathbf1\),
\(C=\operatorname{diag}(c)\), \(y=1-c\), \(N=A^{\mathsf T}\),
\(d=2N(yb)-y^2b\). Let \(o,t\) be its physical origin and terminal,
\(F_j,E_j\) its pure and full spaces in rooted grade \(j\) (size minus
one), \(f_j=\dim F_j\), \(m=|\operatorname{supp}d|\), and
\(S=\{y_i:d_i\ne0\}\). Assume
\[
 (f_5,f_6,f_7,f_8)=(5,7,8,10),\qquad |S|\ge8,\qquad m\ge16.
\]
The actual fifth fit \(w\mapsto(Q,P)\) has \(dw=dQ(y)\),
\(ybw=dP(y)\), with degrees at most \((5,4)\).
Its rank \(r_5\) cannot be two or higher in any paid field.
In characteristic zero or \(103\), it must be zero.
This does not exclude zero fifth fit, the fifteen-seed rank-one
sixth-fit residual, or a lower eighth rank.

## 1. Paid inputs and the common-ratio refund

The [original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(b_t\ne0,\ c_t=1,\ d_t=0,\ E_8^\perp=dK[Y]_{\le5}(y)\).
Every individual axis with \(d_i=0\) therefore lies in \(E_8\).
Its product with \(F_7\) is paid at size \(7+8+1=16\);
\(F_7\) vanishes at each live zero-seed stage, including \(t\).
Let \(G=\{i\notin\{o,t\}:d_i=0,\ y_ib_i=0\}\) and \(\mathcal H\)
be the columns supported on \(G\cup\{t\}\) with zero \(b\)-mass.
Then \(h=\dim\mathcal H=|G|\). The fifth-fit identities follow
from the [paid physical fit](../erk16-paid-physical-weak-ingress/README.md),
Section 3. The first-fit kernel is \(F_5\cap\mathcal H\): zero first
fit kills the physical seed, pure values at the origin and for
\(b\)-mass vanish, and the \(F_7\) test kills each live off-seed
value. Conversely both weighted maps kill this carrier.

Section 1 of the [positive-fit rank argument](../erk16-width25-codim-two-positive-fit-rank/README.md)
uses only these inputs to obtain \(r_5\le2\) and a common
polynomial ratio in rank two. More explicitly, cross products
have degree at most nine and vanish on \(S\). For \(|S|=8,9\)
the \(d\)-pools vanish by degree-at-most-thirteen Lagrange
tests, and the anchored \(yb\) Gram earns at least eight
nonzero pooled labels. At most \(24-m-h\) of the latter can
receive nonzero \(yb\) from off seed, so at least \(h\) are
seed-only in this sense. At each of those labels, pooling
\(ybQ=dP\) gives \(Q=0\), and an original nonzero seed there
gives \(P=0\). They are double roots of every cross product.
If \(h\ge2\), the at least ten roots counted with multiplicity
suffice. If \(h=1\), then \(r_5\ge4\) and three leading
coefficient kills give a nonzero \((3,3)\) pair. Its cross
product with every other pair has degree at most eight and at
least nine roots with multiplicity. If \(h=0\), rank five
allows four kills and gives an impossible \((3,2)\) pair by the
paid cubic gate. For \(|S|\ge10\) no pooling is needed. Once
there is a common ratio, all pairs are polynomial multiples
of a single coprime pair \((U,W)\) with \(U\ne0\), using
\((1,0)\) when all partners vanish. Rank at least three of
these multipliers again kills two top degrees and gives a
forbidden \((3,2)\) pair. No codimension-two quotient or
fixed grid is used.

In rank two write independent multiplier polynomials as
\(G_0H_0,G_0H_1\), with \(\gcd(H_0,H_1)=1\). The base pair
\((Q_\ast,P_\ast)=(UG_0,WG_0)\) satisfies the true relation
\(ybQ_\ast(y)=dP_\ast(y)\) at **every original seed row**:
at least one \(H_j(y_i)\ne0\), so use its original actual fit.
If the largest degree of the \(H_j\) is at least two, this
base pair has degrees at most \((3,2)\). Such a divided pair
already contradicts the cubic gate, without a pure lift:
its contrast \(V=ybQ_\ast(y)-dP_\ast(y)\) is supported on
live zero-seed rows; the original anchored moment law needs
at least two distinct nonzero contrast labels. The genuine
last and last-different physical transpose reads give the
three-and-two masks of Sections 3–4 of the paid physical fit.
Those reads only use the degree bounds, full original \(E_8\)
band and vanishing seed support of \(V\). Thus the \(H_j\)
span all affine polynomials. The resulting degree-\((4,3)\)
base pair **and its literal \(Y\)-multiple** are both realized
by actual fifth-grade columns.

## 2. Rank two: exactly five physical contrasts, all paid

The base pair's true contrast has at least five numerical
labels. With at most three, testing the hull times consecutive
powers makes the paid \(Y\)-Gram kill the nonzero \(Q_\ast\)
times the hull. With four, the original seven hull moments,
the last pair of unmasked reads, and the last-different masked
read give the [weak-four quartic](../erk16-paid-weak-four-quartic-second-stop/README.md)
or [lower-degree](../erk16-paid-low-degree-weak-ports/README.md)
exit. At the reverse reads \(\deg(YRQ_\ast)\le6\) and
\(\deg(RP_\ast)\le4\). The disjoint physical debit
\(m+h+|\operatorname{supp}V|+1\le25\), with \(h\ge f_5-r_5=3\),
now forces \(m=16,\ h=3\), and exactly five distinct physical
contrasts. The original origin is seed or contrast.

Here \(\mathcal H\subset F_5\). The compensated generator
\(e_g-(b_g/b_t)e_t\) vanishes at the terminal by visibility;
thus \(b_g=0\) and \(e_g\in F_5\) before any advance.
Strip the blind values from the actual fifth lift \(w\) of
\(Q_\ast\) and from the lift of \(YQ_\ast\). The stripped
second lift is literally \(yw\), by equality on every original
seed and zero off it. Hence \(Cw\in F_5,\ C^2w\in F_6\).
With \(q(X)=Q_\ast(1-X)\), strip the blind values of
\(q(c)-w\) using the same axes to form \(\theta\).
It is supported only on the contrasts and possibly the
terminal. For each \(\deg R\le2\),
\[
                     A(R(c)\theta)-J(Rq)(c)\in F_7 .
\]
The actual primitive defect of \(Rq\) has grade at most
seven, and the advance of the stripped \(R(c)w\) and the
blind compensation also has that bound. All its contrast
reads are therefore zero.

If the origin is seed, purity gives \(q(0)=0\). For
\(q=XL\) with \(\deg L\le3\), the first contrast \(u\)
has no earlier supported row; at the next \(a\), \(X-u\)
kills the only earlier one. The masks \(1,X,X^2\) and
\(X-u,X(X-u)\), respectively, give the three-and-two
left cubic veto for \(L\). The two clocks are nonzero
and distinct. It follows that the origin is a contrast.
The same grade-seven forward identities pay the two
outer and one inner left stops of Section 3 of the
[all-paid weak-five proof](../erk16-paid-reflected-rank-two-fourth-mask/README.md);
the true degree-\((4,3)\) transpose port pays its right
outer and inner stops. The six global moments use the
same five-label hull and degree-ten run. Thus the
all-paid scalar obstruction applies unchanged, without
assuming a lift in \(F_4\) or a single fifth advance.

## 3. Rank one: the three- and four-contrast exits

Use a true pair \((Q,P)\) of degrees at most \((5,4)\),
its actual fifth lift \(w\), and \(V=ybQ(y)-dP(y)\).
A hull on at most two labels and the degree-nine moment
window give the anchored Gram contradiction. With
\(h\ge4\) and \(m\ge16\), there are at most four physical
contrasts and \((m,h)\) is one of \((16,4),(16,5),(17,4)\).

For three numerical labels, an origin in contrast or
\(Q(1)=0\) gives the fixed Jacobi quotient and the genuine
unmasked latest transpose stop, as in Section 2 of the
[three-contrast proof](../erk16-width25-double-step-three-contrast-single-reverse/README.md).
Its scalar hypotheses depend on the same degree bounds,
hull moments and physical latest read, not on the pure
lift's source grade, and allow repeated physical contrast
rows. A seed origin gives \(Q(1)=0\) by purity, and a
live zero-seed origin outside contrast gives it by \(V_o=0\).
The other case is an unassigned dead physical origin
with \(d_o=b_o=0,\ Q(1)\ne0\). Counting its separate row
forces \((m,h)=(16,4)\) and exactly three distinct physical
contrasts. If the numerical reflected label one occurs
elsewhere in contrast, the two remaining labels again give
the fixed Jacobi quotient \(Q\propto D/Z_2\); the
[numerical-one scalar check](../erk16-width25-double-step-two-contrast-reverse-axis/README.md)
permits any of the three labels at the latest row.
Otherwise all three labels avoid zero and one. Now
\(\mathcal H\subset F_5\), because \(h=f_5-r_5\).
Strip \(w\) and \(q(c)-w\) by the true blind axes as above.
The resulting \(\theta\) may also be supported on the dead
origin, but the mask \(X\) kills that origin and pays the
first forward stop. Its correction lies in \(F_7\):
\(Cw\in F_6\) and \(\deg(Xq)\le6\).
The last unmasked transpose stop and the seven global
hull moments are those of the
[dead-origin scalar projection](../erk16-width25-double-step-three-nonzero-dead-origin/README.md),
Sections 2–4. Together these cover every three-label case
in characteristic zero and \(103\).

Four distinct labels force \((m,h)=(16,4)\), with the origin
seed or contrast. The same stripping is available, so
\(\theta\) is supported on these four contrasts and possibly
the terminal. If the origin is seed, \(q=XL\), \(\deg L\le4\).
Let \(u,a\) be the first two contrast clocks in forward
orientation. The genuine masks \(1,X\) at \(u\) and \(X-u\)
at \(a\) have corrections in \(F_7\), since \(Cw\in F_6\).
Thus
\[
 I_{0,u}(XL)=I_{0,u}(X^2L)=I_{0,a}(X(X-u)L)=0 .
\]
The degree-nine global multipliers \(Z_4X^j\), \(0\le j\le5\),
with \(Z_4\) the four contrast clocks' monic hull, give
\[
                  I_{0,1}\bigl(X(1-X)LZ_4X^j\bigr)=0 .
\]
Here \((1-X)q=X(1-X)L\); \(u,a\) are distinct, neither
zero nor one, and \(L(u)\ne0\). These are exactly the
scalar equations of the [103](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
reverse-only quartic theorems, with \(u,a\) as their scalar
stops. Those equations are now earned in forward orientation,
without dividing a weighted partner at a possibly repeated
original seed clock zero.

If the origin is in contrast, the other three clocks \(u,a,z\)
are distinct, outside \(\{0,1\}\), and in strict physical order.
The original source columns of the four-contrast proof are
available: \(w\in F_5,\ Cw\in F_6,\ C^2w\in F_7\);
\(\theta,C\theta\in E_6,\ C^2\theta\in E_7\).
Forward corrections for scalar degrees one and two lie in
\(F_7,F_8\), respectively; reverse corrections for degrees
zero and one lie in \(E_8^\perp,E_7^\perp\), respectively,
by the true pair's degrees. In the forward spill the genuine
pure origin is zero and the mask \(1-c\) cancels the terminal;
in the reverse spill the terminal entry is already zero by
strictness and \(y_t=0\). Pairing with the three displayed
\(\theta\)-columns thus gives the same one-dimensional moment
lines on three forward and four reverse physical labels as
in Section 1 of the [four-contrast proof](../erk16-width25-double-step-four-contrast-103/README.md).
The two original outer primitives, both spill ratios, and six
global hull moments give its unchanged characteristic-103
scalar system and the [exact rational transfer](../erk16-width25-double-step-four-contrast-charzero/README.md).
Neither a literal first mark in \(F_5\) nor a sixth-fit rank was
needed for rank one.

This is a written transfer. Its scalar arithmetic is in the
pinned packets. No theorem in Lean or unconditional stage
floor is asserted here.
