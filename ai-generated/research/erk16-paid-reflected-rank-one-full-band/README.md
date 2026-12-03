# Full-band reflected rank one is impossible over every paid field

Let \(K\) be any field in which \(16!\ne0\) and suppose a strictly
explicit width-24 tableau over \(K\) has ordinary order sixteen.
Use the physical origin \(o\), the physical terminal \(t\), the
actual abscissae \(c=A\mathbf 1\), and the grade convention rooted
size minus one. Define
\[
 y=1-c,\quad N=A^T,\quad d=2N(yb)-y^2b,\quad
 S=\{y_i:d_i\ne0\}.
\]
We assume exactly the following original full-band hypotheses:
\[
 b_t\ne0,\quad c_t=1,\quad d_t=0,\quad |S|\ge8,\qquad
 E_8^\perp=d\,K[X]_{\le5}(y),\qquad
 \dim F_5\ge5,\quad \dim F_8=9 .
\]
Assume here that the original fifth-grade trace fit has rank one.
Its fits are the actual \(dw=dQ(y),\ ybw=dP(y)\) for \(w\in F_5\),
with \(\deg Q\le5,\ \deg P\le4\); choose any nonzero pair
(necessarily \(Q\ne0\)). Under these hypotheses there is no
tableau. This is a written original-row argument and an exact scalar
replay. It is not a Lean theorem or an unconditional width-24 exit.

## The four genuine scalar possibilities

The [original quotient/grid proof](../erk16-paid-reflected-rank-one-quotient-grid/README.md)
gives every premise below. The distinct **numerical** labels of
\(V=ybQ(y)-dP(y)\), on its actual nonzero physical rows, form a
set \(M\) of size \(v=3\) or \(4\). The nonorigin labels are among
the seven distinct roots \(\mathcal D\) of the monic fixed polynomial
\[
 D(X)=\frac{(2X-1)(715X^6-2145X^5+2431X^4-1287X^3+
                         319X^2-33X+1)}{1430}.
\]
The origin, if in contrast, has label 1 and is physically first.
Neither 0 nor 1 is a root of \(D\); hence no nonorigin row can
share the origin's contrast label. Set
\[
 Q_0(X)=
    \left(\prod_{\gamma\in\mathcal D\setminus M}(X-\gamma)\right)
    \begin{cases}
      1,&1\in M,\\
      X-1,&1\notin M.
    \end{cases}
\]
This is an earned divisor of \(Q\), including over a splitting
extension if needed. Its degree is \(8-v\). At the physically
latest contrast, whose label \(a\) is an internal Jacobi root,
the genuine reverse port gives the two tests
\[
              \int_0^a XQ(X)\,dX=0,\qquad
              \int_0^a X^2Q(X)\,dX=0 .
\]
The physically latest contrast of a different clock \(b\) also
gives the masked test \(\int_0^b X(X-a)Q(X)\,dX=0\).
The mask kills **all** later repeats of the latest clock, not
merely one adjacent row. Every port comes from the same physical
transpose and the same original full annihilator. Integrals
mean formal paid primitives.

For \(v=3\), \(Q\) is a nonzero multiple of \(Q_0\); the first
two integrals on \(Q_0\) must both vanish. Nothing depends on
the placement of the other clock labels, or on whether the
last label appeared earlier. If there are four physical rows
and only three distinct labels, this is the **same** gate,
including when the first and the last actual contrast share
the repeated label. No assumption about the rank of a
pooled profile or the support of a grade-five mask is used.

For \(v=4\), write \(Q=Q_0(u+v_1X)\), with \((u,v_1)\ne(0,0)\).
The three true tests form a \(3\)-by-\(2\) homogeneous system
on \((u,v_1)\); its columns are the same tests on \(Q_0,XQ_0\).
In particular the minors of row pairs \((1,2)\) and \((1,3)\)
must both vanish. All four physical contrasts are distinct
in this case by the original stage budget. Since there are
at least three internal contrast labels, both the last \(a\)
and the previous different \(b\) are internal roots whether
or not the physical origin is a contrast.

## Exact arithmetic over the paid integer localization

Put \(\mathcal R=\mathbb Z[1/16!]\) and \(U=2X-1\).
The sextic part of \(D((1+U)/2)\) is proportional to
\(715U^6-1001U^4+385U^2-35\). Its squared-coordinate cubic is
\[
                 g(T)=T^3-\tfrac75T^2+\tfrac7{13}T-\tfrac7{143}.
\]
Use a finite free \(\mathcal R\)-algebra, not a characteristic-zero
splitting-field assumption. First adjoin \(T_1\) with \(g(T_1)=0\),
then \(T_2\) with
\[
 T_2^2+(T_1-\tfrac75)T_2+
                   T_1^2-\tfrac75 T_1+\tfrac7{13}=0.
\]
Let \(T_3=\tfrac75-T_1-T_2\), then adjoin \(U_i\) with
\(U_i^2=T_i\) for \(i=1,2,3\). All five defining polynomials
are monic, so the tower is free of rank \(3\cdot2\cdot2^3=48\),
without any irreducibility assumption. Its seven labels are
the midpoint and \((1\pm U_i)/2\). The replay checks the
literal product of their monic linear factors against \(D\).
In every paid characteristic the six nonmidpoint roots form
three distinct opposite pairs in \(U\) because \(D\) is simple
and \(2\ne0\). Thus every actual labelling of the six roots
over a splitting extension is an evaluation of the tower
with the three numbers \(T_i\) permuted and the signs of the
\(U_i\) independently chosen. No root order is used.

Both integral values or both minors under test are elements of
this finite free algebra. If one vanishes in the actual labelling,
its multiplication determinant is zero after specialization:
the nonzero evaluation functional sends 1 to 1 and annihilates
the image of multiplication by that element. The exact norm
is computed by the three sign products, the quadratic norm
and the cubic resultant, equivalently the determinant of its
multiplication map. The replay cross-checks the tower norm against
the direct \(48\)-by-\(48\) determinant for both entries in the
first orbit of each of the four families. All denominators are
units in \(\mathcal R\), including those of the order-eight
or lower formal primitives; this is checked for the resulting
norms as well.

The signed-permutation group fixes the midpoint and permutes the
three opposite pairs with arbitrary independent signs. The
program enumerates the ordered lists of interior labels
and partitions them into its orbits. For three labels the
last entry is just the latest label; the others are ordered
only to overcover all possibilities. For four labels the final
two appear in actual strict chronological order, so the program
covers every choice of the two genuine reverse stops. The
literal origin, when present, is first and is not part of
the interior lists. The exact coverage is:

| Numerical contrast count | Origin in contrast? | Interior ordered lists | Orbits |
|---:|:---:|---:|---:|
| 3 | yes | 42 | 4 |
| 3 | no | 210 | 10 |
| 4 | yes | 210 | 10 |
| 4 | no | 840 | 25 |

In every orbit both rational norms are nonzero. After stripping
the paid primes \(2,3,5,7,11,13\) from their absolute numerators,
their gcd is exactly one. This excludes simultaneous vanishing
in characteristic zero and every characteristic greater than
sixteen, in any field extension. There are no remaining arithmetic
prime exceptions or rank-one support exceptions under the stated
original band. The complete per-orbit receipt includes the
individual orbit sizes and a digest of the two exact rational
norms. To replay with python-flint:

    python3 replay.py
