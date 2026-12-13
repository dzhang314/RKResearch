# Exclusion of the visible moving-\(q\) one-line DIRK14 core

**Exact scope.** No real ordinary lower triangular tableau
of order fourteen and width twenty has the original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal clock-invariant \(U=\mathbb R u\subset M_4\) at
the single forward clock \(\tau\ne1\), true \(M_2=\mathbb Rq\)
with \(q\notin U\), and original
\(g=Ac^{\odot2}-c^{\odot3}/3\) nonzero on
\(H=\{i:c_i\ne\tau,\ q_i\ne0\}\).
There is **no hypothesis** on \(q|_\tau\), on the numerical
signed \(q\)-pools, on \(|H|\), or on an unweighted literal
first exterior raw. A clean is an actual raw \(i\)
with \(c_i\ne\tau,\ q_i=0,\ b_i\ne0\). The proof uses five
or more such cleans, not a tight \(15+5\) support count.

## 1. Exact original ingress and the clean coordinate hyperplane

The [original exterior cut, §§1–2 and §4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md)
gives \(M_6=U\oplus q\mathcal P_4(C)\), true exterior axes
in \(E_7\), vanishing \(F_7\) on weighted exterior raws,
distinct numerical labels for those weighted raws, and
at least four cleans. A clean of clock zero must be the
literal first row. These statements precede its later
signed-pool refinement. The
[four-clean exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-four-clean-exclusion/README.md)
has the identical original scope: §§1–2 exclude exactly
four weighted exterior cleans, including the literal
unweighted exterior ghost via the actual mask. Its
closing collinear live-pool count is only a separate
consequence and is not used here. Thus the actual clean
count \(n\) is at least five for every allocation in this
statement.

In the original exterior cut, **§5, lines 250–260** prove
\[
          B_*:=M_6+CM_6=U\oplus q\mathcal P_5(C)
                                \subset M_7,\qquad \dim B_*=7 .
\tag{1}
\]
The live-pool hypothesis is first used there at line 283,
not for (1). Indeed if \(M_6\) were invariant, take its
clock-local causal quotient in reflected physical order.
The ordinary projected weights keep their scalar moments,
as the omitted invariant space kills all clock powers.
The genuine degree-six reflected primitive error lies
in \(M_7\): test against \(E_6\), use \(6+7=7+6=13\)
and Fubini. The original transpose advance of the omitted
\(M_6\) input also lies in \(M_7\). Thus both projected
errors lie in the rank-two quotient \(M_7/M_6\).
There are at least three distinct nonzero retained
ordinary-weight labels by the positive square test of
the hull if fewer survive. On the first three such
actual reads, at \(a,b,d\), the inputs
\(X(X-a)(X-b)(X-d)\mathcal P_2\) have zero causal
retained inputs. Their three primitive values are
independent: simultaneous zero gives four double roots
of a primitive of degree at most seven. This contradicts
rank two without any statement on the numerical pools
of \(q\). Hence \(M_6\) is noninvariant, and its displayed
cyclic structure and \(CM_6\subset M_7\) give (1).

Let \(G\) be the coordinate space on the actual clean
raws. Every element of \(B_*\) vanishes on \(G\). On the
other hand, the actual \(E_7\) axis of a clean \(i\)
cannot be in \(E_6\): multiplication by \(C-c_iI\)
would annihilate it, so by the faithful \(E_7\) scalar
split it would annihilate its scalar polynomial model
by the factor \(X-c_i\). Its model would be zero, which
would make the axis pure and its ordinary weight zero.
This is the argument at lines 262–271 of the same
pinned proof. Since \(M_7=\operatorname{Ann}E_6\) has
dimension eight, its restriction to \(G\) has rank
exactly one. Therefore \(E_6\cap G\) has dimension
\(n-1\). This conclusion holds even if additional
physical coordinates off \(\operatorname{supp}U\cup
\operatorname{supp}q\) are not cleans.

## 2. Exact clean-axis models and the uniform dichotomy

The original exterior cut, §2, lines 93–127, pays the
first-stage condition on this same tableau: original
\(Ac=c^{\odot2}/2\) and triangularity give literal
\(c_1=0\). Thus \(A_{11}=0\), and all pure fields through
grade seven vanish at the literal first row. This is
a statement about that row, not about arbitrary
zero-clock rows. Retain also the faithful \(E_6,E_7\)
scalar splits of that source.

Write \(L_j(X)=P_j(2X-1)\) for the shifted Legendre
polynomials with \(L_j(1)=1\), and use the exact
reproducing kernel on \(\mathcal P_6\),
\[
             K_6(X,z)=\sum_{j=0}^6(2j+1)L_j(X)L_j(z).
\]
For a clean with numerical clock \(z\), its true axis
has scalar model \(b_z K_6(X,z)+\gamma_z L_7(X)\),
since original pairing against \(\mathcal P_6\) uses
grade \(7+6=13\). Its model is zero at every other
clean by their original \(F_7\) vanishing.

If the literal first is not a clean, the model of
every clean axis is zero there as well, so
\(\gamma_z=b_z K_6(0,z)\), because \(L_7(0)=-1\).
Comparing the vanishing at two different cleans and
using \(K_6(X,z)=K_6(z,X)\) gives
\[
              K_6(0,z)L_7(w)=K_6(0,w)L_7(z).
\]
Christoffel--Darboux gives
\(K_6(X,0)=(7/2)(L_6(X)+L_7(X))/X=(7/2)H_*(X)\).
It is nonzero at every root of \(L_7\), since \(L_6\)
and \(L_7\) cannot share a root and those roots are
not zero. Thus either all clean labels are Gauss
(\(L_7(z)=0\)) or none is. In the non-Gauss case
\(K_6(0,z)/L_7(z)\) is constant, giving one real
\(\lambda\) with \(L_6(z)=(\lambda z-1)L_7(z)\).

If the literal first is a clean at zero, use its
axis model \(b_0 K_6(X,0)+\gamma_0 L_7(X)\) at all
other clean labels. They cannot be Gauss and have
constant \(K_6(z,0)/L_7(z)=-\gamma_0/b_0\), giving
the same non-Gauss relation on the proper clean
labels. It also holds at the origin by \(L_6(0)=1\),
\(L_7(0)=-1\). This proves the dichotomy for every
clean count and allows any original nonclean location
of the literal first (including an unweighted ghost).

## 3. Three later physical coordinates give both masks

Let \(r\ne0\) be the clock of the earliest proper clean
in physical order. Choose any three physically later
proper cleans, and let \(S\) be their monic hull.
There are at least four proper cleans because \(n\ge5\)
and at most one can be the zero clean, which must be
literally first. We make actual masks supported just
on the three chosen coordinate axes.

* **Non-Gauss.** For \(m\in E_6\cap G\), the original
  \(6+7=13\) ordinary pairing with \(L_7\) is zero,
  because the grade-six scalar model has degree at
  most six. Thus \(\sum b_i m_i L_7(c_i)=0\). Its
  coefficients are nonzero, so by the proven codimension
  this exactly defines \(E_6\cap G\). The grade-six
  scalar model on that hyperplane is
  \(\sum b_i m_i K_6(X,c_i)\), by the reproducing
  kernel and pairing against \(\mathcal P_6\).
  For the three chosen proper labels \(z\), put
  \(a_z=b_i m_i L_7(z)\). Each such \(z\) is a root
  of \(W_\lambda=H_*-\lambda L_7\). The exact kernel
  identity is
  \[
       \frac{K_6(X,z)}{L_7(z)}
       =-\frac{7}{2}
              \left[\frac{XW_\lambda(X)}{X-z}
                                      +\lambda L_7(X)\right].
  \]
  The last term cancels by \(\sum a_z=0\); the
  numerator \(\sum a_z S(X)/(X-z)\) then ranges over
  \(\mathcal P_1\). It has degree at most one by
  cancellation of the top coefficient, and the
  two-dimensional map is injective by evaluating
  at the three distinct labels. Thus the actual
  masks yield every scalar model
  \((XW_\lambda/S)\mathcal P_1\), of grade at most
  \(8-3+1=6\).

* **Gauss.** The literal first is not clean, because
  its actual clock is zero. The grade-seven scalar
  model of a combination of clean axes has \(L_7\)
  coefficient \(\sum b_i m_i K_6(0,c_i)\) in the
  direct basis \(\mathcal P_6+\mathbb R L_7\).
  A vector in \(E_6\) must have this coefficient
  zero by the faithful split. Here
  \(K_6(0,z)=(7/2)L_6(z)/z\) is nonzero at each
  clean. Thus by codimension the exact clean
  hyperplane is
  \(\sum b_i m_i L_6(c_i)/c_i=0\).
  For the three chosen labels use
  \(a_z=b_i m_i L_6(z)\). Christoffel--Darboux
  yields the scalar model
  \((7/2)(L_7/S)\sum a_z S(X)/(X-z)\).
  This numerator lies in \(\mathcal P_2\); the
  constraint \(\sum a_z/z=0\) says exactly that it
  vanishes at zero, since \(S(0)\ne0\).
  Its two-dimensional space is all of \(X\mathcal P_1\)
  by interpolation at the three distinct labels.
  Therefore the models are
  \((XL_7/S)\mathcal P_1\), again of grade at most
  \(7-3+2=6\).

All of these masks are original grade-six vectors
with actual support only on the three selected raws,
by the exact hyperplanes. In particular every
nonclean coordinate is zero whether weighted, ghost,
or a repeated label, and every clean not selected also
has zero coordinate. The lower triangular read at
the actual row \(r\) of \(Am\) is zero. The true
scalar model of \(Am\) is the primitive of the input
model, up to an \(F_7\) error zero at the clean \(r\).
This pays both equations
\[
                    \int_0^r X^{1+j}\frac{W(X)}{S(X)}\,dX=0,
                       \qquad j=0,1 ,
\tag{2}
\]
where \(W=L_7\) in the Gauss case and \(W=W_\lambda\)
in the non-Gauss case. No numerical ordering of clocks
or ordinary weight sign is required.

## 4. Polynomial impossibility, without any remaining pool data

In the Gauss case take any place of the splitting field
above seven, normalized by \(v(7)=1\). The polynomial
\(L_7\) has unit leading coefficient and reduction \(2X^7-1\). Thus all its
roots are integral and reduce to \(1/2\), including
the actual \(r\). After monic normalization \(L_7/S\)
is an integral quartic. For \(j=1\) in (2), the top
term \(r^7/7\) of its primitive has valuation \(-1\);
all others have integral coefficients and denominators
prime to seven. It cannot vanish.

In the non-Gauss case apply **only the scalar**
impossibility in §2 of the pinned
[weighted-origin mask proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-weighted-origin-complete/README.md).
Its exact polynomial hypothesis is (2) for four
distinct proper roots: \(r\) and the three roots of
\(S\), all roots of \(H_*-\lambda L_7\). Neither origin
weight nor the number of other physical cleans is an
input to that scalar argument. In particular its
omitted roots mean the multiset complement to
\(\{r\}\cup\operatorname{roots}S\), which may now
include other clean labels not selected for the mask.
Its steps are:

* For \(\lambda\ne0\) of nonpositive valuation,
  the integral quartic and unit \(r\) give the same
  unique degree-six primitive obstruction. A
  transcendental \(\lambda\) permits the Gauss
  valuation of \(\mathbb Q(\lambda)\) with
  \(v(\lambda)=0\), extended to the actual roots.
* For \(\lambda=0\) the complement has degree three,
  with two omitted ratios in
  \(\mathbb F_7^\times\setminus\{1\}\). The first
  moment forces their shifted product relation
  \((a-4)(b-4)=1\), impossible for distinct such
  residues.
* For positive valuation, the Newton polygon gives
  one far root and six small roots. Integral omitted
  ratios to \(r\) contradict the second moment after
  scaling \(X=rY\). If \(r\) is the unique ultrasmall
  root, its normalized other factors reduce to
  constants and its first moment to \(-1/6\).
  Otherwise \(r\) is a minimal-valuation small root
  and the far root is omitted. The shallow polygon
  again gives the impossible shifted product pair.
  In the tied or deeper polygon the two moments
  force the other omitted ratios to satisfy
  \(Y^2-Y+3\). The scaled \(W_\lambda\) reduces to
  \(Y^6+kY+l\), with root \(1\), but divisibility
  by that quadratic forces \(k=-2,l=-4\) and
  gives value \(2\) at \(1\).
  If \(W_\lambda\) has a zero root, it is omitted
  from the selected proper roots whether or not a
  physical literal-origin clean exists. No distinct
  reduction is required at a tied polygon.

Thus the entire scoped visible moving-\(q\) one-line
branch is excluded, including independent \(q|_\tau\)
and all-zero pools. The invisible-cubic, \(q\in U\),
\(\tau=1\), other ranks and unrestricted DIRK14 remain
outside the statement. No checker, new arithmetic
replay, or unrestricted stage bound is asserted.
