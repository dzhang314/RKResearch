# Rooted restrictions on the rank-nine row-twelve tail

**Independently audited written restrictions.** Keep the ordinary real
width-20 DIRK14 assumptions, one zero weight \(b_j\), first later
receiver \(h=12\), and \(e_j\notin F_6^+\). Use the [nine-site bank and rank-eight retap](DIRK14-ROW12-PAID-BANK.md). The literal-origin case
cannot occur here, so \(j\ne1\), \(e_j\in F_7^+\),
\(S=12{:}20\), and \(r_6(S)=9\). The following are necessary
conditions, not an exclusion of the rank-nine cell.

## What rank nine still does not pay

Write \(W=(F_6^-|_S)^\perp\), dimension four, and use the
supported columns \(w=U-e_j,R,V=AU-a_{jj}e_j,e_{20}\) of the bank.
The scalar models of \(w,R\) are \(G,P\); they are independent
since the scalar model map on \(W\) is now injective
(a supported pure would kill the full \(E_6^-|_S\)).
The terminal model is a nonzero multiple of \(xD_6(x)\), where
\(D_6\) is orthogonal for \(x(1-x)\,dx\).

In degree at most six put
\[
 T_6=\{L:(B L(1-c))|_S\in F_6^-|_S\}.
\]
This formal room has dimension three. Its functions in forward
coordinates are \((1-x)q(x)\), \(q\in\mathcal P_5\); let \(K\)
be the orthogonal complement of these \(q\)'s for \(x(1-x)\,dx\).
Now \(\dim K=3\), not two. The independent \(G/x,P/x\)
span a plane in \(K\), and their clock and primitive images modulo
\(D_6\) land in \(K\). This does **not** make that plane
clock invariant: multiplication modulo \(D_6\) can use the third
dimension. For example take \(G=(x-a)x,P=x\); the images fit the
three-space of polynomials through degree two, with one genuine
clock exit. This is the scalar part of the published local bank,
not a tableau. In particular the rank-eight double-root argument at
Jacobi roots cannot be repeated with this dimension.

## Exact two-column rooted Gram

On the supported plane \(L=\operatorname{span}(w,R)\), assign
the corresponding model \(F\in\operatorname{span}(G,P)\).
For columns \(u,v\) with models \(F_1,F_2\), true ordinary rooted
order gives
\[
 \sum_{i\in S}b_i u_i v_i=\int_0^1F_1F_2,\qquad
 \sum_{i\in S} b_i c_i u_i v_i=\int_0^1x F_1F_2.
\]
Indeed replace \(w\) by its actual grade-six lift \(U\) in
the product: their only difference is at the dead weight. These
products are paid at grades twelve and thirteen, respectively.
In particular the published scalar fixture already fails the first
equation: \(R_i=1\), \(P=x\), and \(\sum b_i R_i^2=1/2\)
rather than \(\int_0^1x^2=1/3\).

All supported grade-seven models read exactly at the literal
terminal because its pure seventh space vanishes there. In
particular \(u_{20}=F(1)\), and \(b_{20}=1/56\).
After removing that terminal coordinate, the three diagonal forms
with weights \(b_i\), \(b_i c_i\), and \(b_i(1-c_i)\) are all
strictly positive on nonzero members of \(L\). For the first two,
write \(F=xq\), \(\deg q\le5\). The sharp endpoint bounds are
\[
 F(1)^2\le48\int_0^1 F^2,\qquad F(1)^2\le54\int_0^1 x F^2.
\]
For example these follow from inversion of the six-dimensional
Gram matrices \((1/(i+k+3))\) and \((1/(i+k+4))\) against the
all-ones evaluation row, for \(0\le i,k\le5\). Both constants
are below 56. The third form has no terminal subtraction and
equals \(\int_0^1(1-x)F^2\). Therefore each of the three signed
weight lists must have at least two **strictly positive** entries
on \(12{:}19\). This conclusion makes no assumption that clocks
lie in \([0,1]\).

## A cubic-square cone constraint

Let \(d=Ac^2-c^3/3\) be the genuine forward cubic pure.
The mask and high seam give \(B d\in F_3^-=(E_{10}^+)^\perp\)
by the ordinary rooted product at grade \(3+10=13\).
It is nonzero by injectivity of \(B\) on \(F_6^+\), so it
spans the reflected cubic line. Let \(k\) be the last site on
\(S\) with \(c_k\ne1\), which exists by the five-label bank.
The first two reflected primitive identities then give
\(a_{kk}=(1-c_k)/2\); the reflected cubic has read
\(b_k(1-c_k)^3/6\ne0\) there. Thus \(d_k\ne0\), while
\(d_{20}=0\) by the terminal pure read.

The *rooted* square \(d\odot d\) is a true sixth pure; hence
\(B(d\odot d)|_S\in H_6=F_6^-|_S\). Thus
\[
                        \sum_{i\in S} b_i u_i d_i^2=0
                        \qquad (u\in W).
\]
If \(\rho_i\) denotes the row of any fixed basis of \(W\) at
site \(i\), this gives the exact necessary cone inclusion
\[
           -b_k\rho_k\in
             \operatorname{cone}\{b_i\rho_i: i\in12{:}19,\ i\ne k\}
\]
by normalizing by \(d_k^2>0\). In particular there can be no
\(u\in W\) with \(b_i u_i\ge0\) on the nonterminal tail and a
strict read at \(k\). This is a small test on the actual support
bank and does not require knowing the other cubic readings.
The scalar fixture fails this too: all its tail weights are positive
and \(R\equiv1\). The ordinary square adds a left-space row,
not a third low-grade forward generator.

A further conditional tail test uses at most four cubic-active
labels. Since \(B C^a d|_S\in H_6\) for \(0\le a\le3\),
one can isolate the weighted cubic contribution on each such
label by interpolation. If at one label only one site has
nonzero cubic, its \(W\)-read must vanish (the site need not be
the only physical stage at that label).

## The remaining degree barrier

The products \(R^2,w R,w^2\) use grade twelve. Their pairing with
a further first clock is paid, but their next clock, or a test
against an arbitrary sixth opposite pure, is not paid.
Their supported physical columns therefore cannot simply be
counted as grade-six or grade-seven generators.
Likewise the cubic square occupies the existing reflected
sixth pure room; it does not add an automatic new dimension to
the forward model plane. A contradiction in rank nine would have
to use additional consequences of these actual Gram/cone constraints
and chronology, not the scalar fixture or the rank-eight
two-dimensional complement.

The [exact replay](dirk14-row12-rooted-tests.py) checks the endpoint
Gram constants and shows why the local rank fixture fails these tests.

The [cyclic-pool analysis](DIRK14-ROW12-CYCLIC-POOLS.md) applies these
rooted equations to the nondegenerate pencil. Its sign, distinct-label
and repeated-label tests remain necessary conditions.
