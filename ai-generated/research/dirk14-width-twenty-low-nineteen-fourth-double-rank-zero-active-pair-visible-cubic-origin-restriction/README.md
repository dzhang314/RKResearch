# A visible cubic on the strict active-pair trace requires a weighted literal origin

**Scoped theorem.** Use a real ordinary lower triangular twenty-stage
Runge–Kutta tableau of order fourteen with original ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
                   \dim U=0,\quad f_5=4 .
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the maximal clock-invariant part of \(M_4\).
Take the strict-support cyclic case with an actual two-raw
affine pole of the genuine \(M_2\) generator. Let
\(R=\operatorname{supp}\xi\) be the physical cyclic support
of the
[strict-pole ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md).
For \(g=Ac^{\odot2}-c^{\odot3}/3\), if \(g|_R\ne0\), then all
five outside raws are weighted and the literal first forward
zero is one of them. These are necessary conditions only.
Neither that remaining allocation nor \(g|_R=0\), a different
pole size, or another rank tuple is excluded here.

## 1. The true cubic row and its degree-ten test moments

Use the actual bands of the strict-pole ingress:
\(M_4=\xi\mathcal P_3(C)\), \(M_5=\xi\mathcal P_4(C)\),
\(M_6=\xi\mathcal P_5(C)\) and
\(B_*=\xi\mathcal P_6(C)\subset M_7\).
The true signed \(\xi\)-moments vanish through degree twelve.
The actual \(M_2\) generator is \(q=\xi m(C)\) for an affine
\(m\), and the true \(M_3=q\mathcal P_1(C)\).
The grade-three trace on \(R\) is scalar \(\mathcal P_3\).
Thus \(g|_R=P(c)\) for an actual \(P\in\mathcal P_3\).
We assume \(P\ne0\).

The protected weighted identity is
\(b\odot g\in M_3\), by \(3+10=13\).
It does not assert \(\xi\in M_3\). Write
\(b\odot g=\xi m(C)L(C)\), \(\deg L\le1\).
The all-row contrast \(bP(C)-b\odot g\) is zero on \(R\).
Outside \(R\) it is \(bP(C)\), since \(b\odot g=0\) there.
Thus for every \(p\in\mathcal P_{10}\),
\[
       \int_0^1 P(x)p(x)\,dx
           =\sum_{i\ {\rm weighted\ outside}\ R}
                       b_i P(c_i)p(c_i).
\tag{1}
\]
The ordinary degree is at most thirteen and the
signed degree at most \(1+1+10=12\).
No individual weight signs are used.

There are fourteen cyclic labels, with a single pair
at the pole, so \(R\) has fifteen actual raws.
Call a nonzero-weight outside raw a weighted clean;
there are at most five. Every outside axis belongs
to \(E_7\) since \(M_6\) is supported on \(R\).
At a weighted clean the actual \(F_6\) values vanish
by the \(6+7=13\) pairing with that axis, hence
\(F_7=F_6+CF_6\) vanishes there too. Two different
weighted clean raws cannot share a clock: the actual
\(E_7\) scalar model of one axis would have to take
both zero and one at the common clock, because its
pure part is zero on both. In particular a weighted
clean of clock zero must be literal first; the
model otherwise has initial value zero, contradicting
its value one at that clean zero.

If there are at most three weighted cleans, let
\(S\) be their nodal hull and use \(p=P S^2\) in (1).
This costs at most nine; it gives the impossible
\(\int_0^1 P^2 S^2=0\). Thus four or five weighted
cleans are necessary.

## 2. Four weighted cleans: the existing 105-role primitive

If there are exactly four, their monic hull \(S\)
makes \(SP\) orthogonal to all \(\mathcal P_6\) by
using \(p=S\mathcal P_6\) in (1). This polynomial has
degree at most seven and is nonzero, hence it is
a nonzero multiple of \(L_7\). All four actual
weighted cleans are distinct proper Gauss roots,
and \(P(0)\ne0\). The real literal first row has
clock zero and true \(g=0\). It therefore cannot
be in \(R\) or one of these weighted cleans; it is
the sole unweighted exterior raw. These deductions
do not assume a Gaussian ordinary tableau.

Let \(a\) be the earliest physical weighted clean,
and choose any one of the other three, of clock
\(t\). Put \(Q=x(x-a)(x-t)\) and take the true
degree-six input
\[
                 F=Q(C)\bigl(P(c)-g\bigr).
\]
The term \(Q(C)g\) is pure \(F_6\) by grade \(3+3\).
The input's actual scalar model is \(QP\). It is
supported only on the other two weighted cleans
\(u,v\): it vanishes on \(R\), on the literal joint
zero by the factor \(x\), at the earliest \(a\)
and at the omitted \(t\). Both remaining raws
are strictly later than \(a\). At that actual
weighted clean, \(AF\) therefore vanishes by
causality, and its genuine \(F_7\) pure difference
vanishes by §1. Thus \(J[QP](a)=0\), with
\(Jp(x)=\int_0^x p(z)\,dz\).
Up to a nonzero common scalar,
\[
                     QP=\frac{x L_7(x)}{(x-u)(x-v)} .
\]
The
[verified 105-role fixed Gauss gate, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates)
tests exactly distinct \(a,u,v\) from the seven roots of
\(L_7\), with \(u,v\) unordered, and says this primitive is
nonzero. Only this exact polynomial certificate is reused,
not its rank, missing-flag, or exterior-count assumptions.
Thus all four-clean cases fail.

## 3. Five weighted proper cleans: two symbolic moments after scaling

Suppose all five exterior raws are weighted and none
has clock zero. Let \(a,t\) be the first two physical
weighted clean labels. Both are nonzero and distinct.
For every polynomial \(Q\) of degree at most three,
\(Q(C)(P(c)-g)\) is a true input of grade at most six
with scalar model \(QP\) and support only on these
five cleans. For \(Q=(x-a)x^j,\ j=0,1,2\),
the physical input vanishes through \(a\), so its
true \(A\)-read is zero there. For
\(Q=(x-a)(x-t)x^j,\ j=0,1\), the same holds
through \(t\). The actual \(F_7\) errors vanish
at both weighted cleans. Thus
\[
 \begin{split}
 J[(x-a)x^jP](a)&=0\quad(j=0,1,2),\\
 J[(x-a)(x-t)x^jP](t)&=0\quad(j=0,1).
 \end{split}
\]
No actual lower triangularity after pooling or any
clock-range assumption is needed.

Scale \(x=a u\) and put \(z=t/a\ne0,1\).
The first three relations say \(P(a u)\) is
orthogonal to \(1,u,u^2\) for the positive
weight \(1-u\) on \([0,1]\); nonzero powers of
\(a\), even at negative \(a\), factor out.
The one-dimensional cubic solution is the
nonzero multiple of
\[
                     B(u)=35u^3-45u^2+15u-1 .
\]
Its three moments vanish directly with
\(\int_0^1 u^k(1-u)\,du=1/((k+1)(k+2))\).
Now
\((u-1)B(u)=35u^4-80u^3+60u^2-16u+1\).
For each monomial \(u^{k+j}\), integrating the
additional factor \(u-z\) from \(0\) to \(z\)
gives \(-z^{k+j+2}/((k+j+1)(k+j+2))\).
Consequently the two integrals of
\(u^j(u-1)(u-z)B(u)\) are exactly
\[
       -\frac{z^2(z-1)^3(7z-3)}6,\qquad
       -\frac{z^3(z-1)^3(5z-1)}6 .
\]
They cannot both be zero at \(z\ne0,1\).
This excludes five weighted cleans without
a clock-zero one. By §1 the only possible
clock-zero clean must be the literal first.

The exact predecessors are pinned. This source-only
refinement does not perform a new finite role run.
