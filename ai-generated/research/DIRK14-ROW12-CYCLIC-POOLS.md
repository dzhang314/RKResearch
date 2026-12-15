# Cyclic cubic moments at the row-twelve DIRK14 receiver

**Result.** In the nondegenerate cyclic subcell of the rank-nine,
one-dead row-twelve chart, the cubic discrepancy has six paid linear
moments and three paid square moments. With at most six measured
clock labels and at most three repeated fibers, both sets of pools
vanish without sign assumptions. A monomial formal moment room makes
the six-label case, when the last nonunit stage is measured, require
one triple. With seven or eight distinct measured clocks, or seven
with one double, small signed moment tests apply instead.
These are necessary conditions, not an exclusion of width twenty.
The arguments are written, independently audited, and not Lean-certified.

## The shared cyclic reduction

Use the [nine-site bank](DIRK14-ROW12-PAID-BANK.md) and the
[rank-nine rooted tests](DIRK14-ROW12-RANK9-ROOTED-TESTS.md):
ordinary real width-20 DIRK14, one dead output \(j\), first later
tap at twelve, and \(e_j\notin F_6^+\).
Let \(S=12{:}20\), \(I=12{:}19\), \(e=e_{20}\), and
\(H=F_6^-|_S\), \(W=H^\perp\). The supported plane and clock-safe
space are
\[
 L=\operatorname{span}(w,R),\qquad
 W_0=W\cap C^{-1}W=L+\mathbb R e ,
\]
where \(w=U-e_j\) has its grade-six lift \(U\), \(w_{12}=0\)
and \(R_{12}\ne0\). All vectors in this display are treated as
supported on \(S\).

Suppose \(Cw\notin W_0\). With \(\theta=c_{12}\) write
\[
 (C-\theta I)R=\alpha w+\beta Cw+\gamma e,\qquad
 Z=R-\beta w,\quad \delta=\alpha+\beta\theta .
\]
The first equation follows from the basis \(R,w,Cw,e\) and its
row-twelve read. We work below with \(\delta\ne0\), so
\[
 (C-\theta I)Z=\delta w+\gamma e,qquad
 W=\operatorname{span}(Z,CZ,C^2Z,e),quad
 L|_I=\operatorname{span}(Z,CZ)|_I .
\]
If \(Cw\in W_0\), \(w|_I\) is supported at one clock, since
\(Cw\) still vanishes at twelve. If \(\delta=0\) in the other
case, \(Z|_I\) is supported at \(\theta\).
The positive first-clock and complementary Gram forms on \(L|_I\)
put either such clock strictly in \((0,1)\).
The cyclic moment tests below do not cover these degeneracies.

Put \(s_i=b_iZ_i\) on \(I\) and call sites with \(s_i\ne0\)
*measured*. Let \(d=Ac^2-c^3/3\). The last clock different from one is at
a site \(k\in I\) with \(d_k\ne0\), and \(d_{20}=0\), by
the reflected cubic identification in the rooted-tests note.
Pairing \(B C^a d|_S\in H\), \(0\le a\le3\), and the rooted
square \(B(d\odot d)|_S\in H\), with the three cyclic columns
gives
\[
       \sum_{i\in I}s_i d_i c_i^n=0\quad(0\le n\le5),
       \qquad
       \sum_{i\in I}s_i d_i^2 c_i^n=0\quad(0\le n\le2).
\]

## Sign certificates and clock pools

A polynomial \(Q\) of degree at most two with
\(s_iQ(c_i)\ge0\) on \(I\) and \(s_kQ(c_k)>0\) is forbidden:
\(Q(C)Z\in W\) would give a strictly positive cubic-square read.
If \(k\) is measured, each measured fiber has a consistent sign,
and the signs make at most two changes in *numerical* clock order,
put simple roots in those gaps. With \(k\) measured, if all nonzero
signs away from one exceptional clock distinct from \(c_k\) agree,
a squared factor kills that fiber even if its signs are mixed.
The paid Gram on \(L|_I\) also requires
at least two distinct positive clock labels for each of
\(b_iZ_i^2,\ b_ic_iZ_i^2,\ b_i(1-c_i)Z_i^2\):
an affine mark annihilating the only positive label would
contradict positive definiteness. The same Gram gives a quadratic
shape test: if \(d_i^2=Z_i Q(c_i)\) on \(I\) with \(\deg Q\le2\),
then \(Q\) must have two distinct roots in \((0,1)\).
An affine \(Q\) yields a forbidden positive square by testing
\(ZQ(C)\). A real root outside \((0,1)\) gives a nonnegative
affine weight up to sign, using the two weighted Grams. A quadratic
with no real roots or a double root is a signed sum of affine
squares and is excluded by testing \(Z\).

For every measured label \(a\), form the signed pools
\[
 m_a=\sum_{c_i=a}s_i,quad
 t_a=\sum_{c_i=a}s_i d_i,quad q_a=\sum_{c_i=a}s_i d_i^2
 \qquad(i\in I).
\]
At at most six measured labels the linear moments give \(t_a=0\)
by Vandermonde. Whenever all linear pools are zero, each measured
singleton has \(d_i=0\). If at most three measured fibers are
repeated, the three square moments then give \(q_a=0\) everywhere.
This includes five or six measured labels on eight sites and
four labels except for four doubles. At a measured pair \(i<l\),
\[
                 m_aq_a-t_a^2=s_i s_l(d_i-d_l)^2 .
\]
Thus vanishing of both pools forces equal cubic reads; they
vanish unless the pair has canceled aggregate weight.
Neither inference treats a canceled pool on a larger fiber
as an individual zero.

### The six-label test with a monomial formal room

Let \(T_i=\{P\in\mathcal P_i:(BP(1-c))|_S\in F_i^-|_S\}\).
Here \(\dim T_6=3\), its elements vanish at reflected zero,
and multiplication by \(y\) and integration \(J\) raise the
index. If \(T_4\ne0\) then a nonmonomial member would give the
four independent descendants \(P,yP,JP,y^2P\) in \(T_6\).
Otherwise a monomial and its two marks span \(T_6\).
If \(\dim T_5=2\), polynomial clock growth gives
\(T_5=\operatorname{span}(P,yP)\) and
\(T_6=\operatorname{span}(P,yP,y^2P)\).
The least degree of \(J(yP)\) forces its proportionality to
\(y^2P\), hence \(P\) is a monomial. Thus either condition gives
\(T_6=y^a\mathcal P_2\) for \(1\le a\le4\).

Pairing this room with \(Z,(I-C)Z,(I-C)^2Z\) gives the five moments
\[
              \sum_{c\ne1} m_c(1-c)^{a+t}=0,qquad 0\le t\le4 .
\]
There must be at least six nonunit labels with nonzero aggregate:
Vandermonde excludes one through five, and zero conflicts with
the effective-label count in the bank. With exactly six measured
labels and \(s_k\ne0\), therefore, all six aggregates are nonzero.
Singletons and pairs cannot carry \(d_k\ne0\) after the pool
collapse. The eight nonterminal sites must be a triple at its clock
and five singletons. Cubic is supported on that triple. Grouping
equal nonzero reads in the two zero moment equations shows that
the triple has either a canceled equal-read pair and a zero, or
three distinct nonzero reads.

## Seven and eight measured labels

For \(n=7\) or \(8\) distinct measured labels, let
\(N(x)=\prod_a(x-a)\). The linear kernel is exactly
\[
                       t_a=Q(a)/N'(a),\qquad \deg Q\le n-7 .
\]
This follows from the leading-coefficient interpolation identity
and the Vandermonde nullity. When measured fibers are singletons
and \(k\) is measured, \(Q(c_k)\ne0\), so at least seven sites
are required. Then \(q_a=t_a^2/m_a\).
For \(n=7\) this requires \(M_0=M_1=M_2=0\), and for \(n=8\)
it requires
\[
 (M_{r+s})_{r,s=0}^2(A^2,2AB,B^2)^{\mathsf T}=0,quad
 A+Bc_k\ne0,qquad M_t=\sum_a\frac{a^t}{m_aN'(a)^2}.
\]
This is an exact signed Hankel kernel test.

When seven labels have one double at \(\eta\) and the linear
pool is nonzero, \(Q\) is a nonzero constant. Test the square
equations with \(x-\eta\) and \(x(x-\eta)\) to obtain
\[
             \sum_{a\ne\eta}
                    \frac{(a-\eta)a^t}{m_aN'(a)^2}=0
                          \qquad(t=0,1).
\]
The constant equation then fixes the doubled quadratic pool.
Its two individual reads still have to satisfy the signed
pair identity. If all linear pools vanish instead, the quadratic
collapse gives only a canceled equal-read double as a possible
cubic-active measured fiber.

## Separate actual primitive constraint

For \(u\in L\), write its actual lift \(\widetilde u=u+\lambda e_j\).
The rooted identity
\[
                   b^{\mathsf T}
                   [d\odot A(d\odot\widetilde u)]=0
\]
costs \(3+(1+3+6)=13\). The correction for replacing
\(\widetilde u\) by \(u\) is zero because
\((A^{\mathsf T}Bd)_j=0\), a fourth reflected pure read.
Consequently with \(T=B_S^{-1}(A_{SS})^{\mathsf T}B_S\) acting
on \(d|_S\),
\[
                  \sum_{i\in I} s_i d_i(Td)_i c_i^t=0
                               \qquad(t=0,1).
\]
To pay the second row use \(CZ=\theta Z+\delta w+\gamma e\);
the terminal correction is zero since \(d_{20}=0\).
Thus at at most two **measured cubic-active labels** the two
mixed pools vanish separately. In a canceled pair with equal
nonzero cubic reads, and no other measured active site at that
label, this forces \((Td)_i=(Td)_l\).
Only when \(d\) on **all of \(S\)** is supported by that pair
does this reduce to the raw-tap condition
\[
                         b_l a_{li}=b_i(a_{ll}-a_{ii}).
\]
For the three-distinct-read triple in the monomial-room subcell
above, the two collapsed pools and the mixed row give
\((Td)|_{\rm triple}\in\operatorname{span}(\mathbf1,d)\).
