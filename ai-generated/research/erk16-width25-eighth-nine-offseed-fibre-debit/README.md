# Eighth rank nine: an offseed annihilator leaves at most one zero signed seed pool

Let \(K\) be a field with \(16!\ne0\). Consider an original
strictly explicit width-25 tableau of ordinary rooted order
sixteen, with pure and full spaces \(F_j,E_j\) in rooted grade
\(j\) (size minus one). Use its actual \(c=A\mathbf1\),
\(y=1-c\), pointwise reflected clock \(Y\), \(N=A^{\mathsf T}\),
and true first and quadratic seeds \(s=Nb-yb,\ d=2N(yb)-y^2b\).
Suppose
\[
                         f_8=9,\quad s=0,\quad e_t\in E_8 ,
\]
where \(t\) is the physical last stage. Let \(S\) be the
numerical labels on the physical \(d_i\ne0\) rows, and set
\(n=|S|\). Assume \(n\ge8\) and that the actual annihilator
\(E_8^\perp\) has a nonzero read outside those seed rows.
Then at least fifteen **distinct numerical seed labels**
have nonzero signed \(d\)-pool, and at most one has zero
signed \(d\)-pool. In particular no such \(8\le n\le14\)
tableau exists. This uses neither a reverse rank-six premise
nor an activity, distinct-physical-row, or positive-fit guard.

## 1. A seventeen-dimensional room is uniform on every seed fibre

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives the live original last stage with \(y_t=d_t=0\),
\(\dim E_8^\perp=7\), and the true paid band
\[
    D_6=dK[Y]_{\le5}(y)\subseteq E_8^\perp,\qquad \dim D_6=6 .
\]
Thus \(E_8^\perp=D_6+K\ell\) with one extra row whose
offseed restriction is nonzero. In particular the seed-only
part of this annihilator is exactly \(D_6\). By the
[paid literal jump](../erk-written-even-literal-all-fields/README.md)
and the paid pure growth/census, \(f_5=5,\ f_6=6,\ f_7=7\).
The [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
makes the first two one-rank steps exact clock spans:
\[
                      F_6=F_5+YF_5,\qquad F_7=F_6+YF_6 .
\]
Its separation premises at grades five through seven
are the actual [explicit scalar separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean)
at \(2j\le16\).

For \(w\in F_5\), the original product \(dw\) annihilates
\(E_8\): for \(v\in E_8\), the genuine rooted product
\(w\odot v\in E_{13}\), and \(d\in E_{13}^\perp\)
by the [paid flag law](../../lean/RKCert/ReviewedNative/ReverseFlag.lean)
at \(13+1+2=16\). This product row is supported on
the physical seeds and so belongs to \(D_6\).
Consequently \(w\) has a common numerical polynomial
value \(Q(\alpha)\), \(\deg Q\le5\), at every physical
nonzero-\(d\) row with label \(\alpha\): the division is
only by each actual \(d_i\ne0\). This pointwise uniformity
does not require a zero signed \(d\)-pool.

It persists through both actual clock steps and the
space
\[
                           W=F_7+YF_7\subseteq F_8 .
\]
There is no assumption that \(F_7\) is invariant.
In fact if \(F_7\) were invariant the same outgoing
gain at \(j=7\) would force \(f_8\ge7+4=11\).
Thus \(\dim W\ge8\). Add the actual nine-dimensional
scalar space \(P_8=K[Y]_{\le8}(y)\). It is uniform
on the seed fibres and independent modulo \(F_8\)
by the explicit midpoint separation at \(2\cdot8=16\)
(the physical origin supplies the constant coefficient).
It follows that
\[
              W+P_8\subseteq E_8,\qquad
                              \dim(W+P_8)\ge8+9=17 .          \tag{1}
\]
All its columns have constant reads within each
original numerical seed fibre.

## 2. Count the zero pools as actual independent row tests

For \(\alpha\in S\), write \(\theta_\alpha\) for the
original row equal to \(d_i\) at the physical seed
sites of label \(\alpha\), and zero elsewhere. These
rows have disjoint nonempty supports. Their signed
pools are \(\theta_\alpha\mathbf1\). Let \(z\) count
the zero pools and \(u=n-z\) count the nonzero pools.
Let \(T_0\) be the span of the \(z\) rows with zero
pools. Each annihilates \(W+P_8\) by the actual
constant reads in (1).

A vector \(dP(y)\) in \(D_6\) lies in \(T_0\) exactly
when \(P\) vanishes at all \(u\) nonzero-pool labels:
those physical fibres must have zero coefficient,
and all other fibre rows are available independently.
Evaluation through degree five is injective on \(S\).
The \(u\) distinct evaluation conditions on the
six-dimensional polynomial space have rank
\(\min(6,u)\) by finite Vandermonde interpolation
(or the root bound when \(u\ge6\)). In particular
\[
                  \dim(D_6\cap T_0)=\max(0,6-u).              \tag{2}
\]
At \(u=0\) all of \(D_6\) is in the intersection;
at \(z=0\) the intersection is zero, since then
\(u=n\ge8\).

The row \(\ell\) is independent of \(D_6+T_0\),
all of whose rows are seed-supported. Therefore
\[
             7+z-\max(0,6-u)
                     =\dim(E_8^\perp+T_0)\le25-17=8.
\]
If \(u<6\), the excess on the left is
\(z-(6-u)=n-6\ge2\), a contradiction. Thus \(u\ge6\)
and \(z\le1\). The true signed moments
\(\sum_i d_i y_i^k=0\) for \(0\le k\le13\), again
from \(d\in E_{13}^\perp\), now force \(u\ge15\):
if there were between one and fourteen nonzero pools,
interpolation on just their distinct labels would kill
each of those pools separately. This proves the claim
without assuming the vanishing of any pool at \(n\ge15\).

If one zero pool is present, the bound is attained:
(1) has rank exactly seventeen, so \(\dim W=8\).
For the corresponding \(\alpha\), the individual
row \(\theta_\alpha\) does not annihilate \(E_8\).
It is seed-supported, and no degree-five multiplier
of \(d\) isolates one label among at least sixteen.
Hence \(W=F_8\cap\ker\theta_\alpha\) in this case.
This concerns one original fibre read, not the
individual axes of its possibly repeated physical sites.
