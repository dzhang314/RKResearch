# An ordinary score on the clean stages, and the first two clean clocks

**Scope.** Work over the reals in the remaining aligned, late-surplus,
full-spread, one-adjoint-escape nineteen-stage ERK12 chart
\((r,q)=(2,3)\). No fixed or nonfixed marker root, chronology, sign
of a weight, or ordering of numerical clock values is assumed.
Call a physical stage *clean* if all vectors in the invariant forward
space \(U\) vanish there. Denote the forward quadratic defect by
\(d_f=Ac-c^2/2\), the reverse quadratic defect by \(h\), and its
normalized advance by \(g\). Both forward and reverse coordinates
below are indexed by the original physical stages; clock-locality
is unchanged by reflection.

1. Either the original ordinary row \(b\), or the standard compensated
   row \(B=b+2h\) in the original defect-clock normalization, is
   supported **entirely on clean stages**. Either chosen row retains
   all ordinary tree weights through order ten and all scalar moments.
2. After removing the pinned physical terminal, at least **seven**
   distinct clean abscissae outside the six fixed roots of \(F=XD_5\)
   carry nonzero pooled ordinary score. There are at least **eight**
   unless the marker \(Q\) has an effective fixed root, and at least
   **nine** if \(Q\) is constant. Numerical clock 1 is not a root of
   \(F\); it counts only if another stage contributes at that clock.
3. In the three-layer lower core \(U=d_f\mathcal P_4(C)\), the true
   forward head \(w\) is nonzero at the first clean occurrence of each
   of the first two distinct nonzero clean clocks. The clocks may be
   negative, on opposite sides of zero, or have dirty representatives
   earlier. Consequently both are effective; if either is a fixed
   root it must be the unique root of the affine marker.

There is no claim of deleting five stages to obtain a shorter order-twelve
tableau, or of closing the whole two/three case.

## 1. Localizing the actual ordinary row

The [late-surplus forward ranks](../erk12-nineteen-late-surplus-forward-heads/README.md)
give \(f_3=2,\ f_4=3,\ f_5=5,\ f_6=7\), true full spread, and
\(F_6=U+w\mathcal P_1(C)\). The [nonneutral
classification](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md)
supplies \(Q\ne0,\ \deg Q\le1,\ \deg T\le2,\ T\ne0\). There are
\(11-\deg\gcd_{\rm distinct}(F,TQ)\ge8\) effective head labels.
These facts suffice for the [two lower-core
argument](../erk12-nineteen-full-spread-r2-lower-core/README.md):
the two true marks from \(F_4\) put it in \(U\) by degree overflow,
\(F_5\cap U=F_4+CF_4\) has rank four, and its next spread is \(U\).
The proof excluding an invariant \(F_4\), and the lower cyclic
filtration, use these forward ranks and no fourth adjoint rank.
The separate six-effective-label guard for the square of \(v=Ad_f\)
is satisfied. Thus there are five disjoint actual support indicators:
either the five \(d_f\)-blocks at distinct clocks, or the one
\(d_f\)-block and four \(v\)-blocks. The latter may share a clock with
the former, but are disjoint as sets of physical stages.

For a column \(u\) write \(b\odot u\) for the row with entries \(b_i u_i\).
The [actual adjoint calculation](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md)
gives \(\operatorname{Ann}E_9=\mathbb Rh\),
\(\operatorname{Ann}E_8=\langle h,g\rangle\),
\(\operatorname{Ann}E_7=\langle h,g,Cg\rangle\),
and \(W=\operatorname{Ann}E_6=K+g\mathcal P_2(C)\),
\(K=\langle h,Z\rangle\). The row \(h\) is localized on one clock,
with nonzero physical 18 entry; \(Z\) is localized at the reverse
doubled clock and normalized to vanish at 18. True order gives
\(b\odot d_f\in\operatorname{Ann}E_9=\mathbb Rh\). In the two-layer
case \(b\odot v\in\operatorname{Ann}E_8\), and the actual invariant
coupling \(\operatorname{diag}(b)U\subset K\) gives
\(b\odot v\in K\cap\langle h,g\rangle=\mathbb Rh\). Since \(C\)
acts as a scalar on \(h\), taking clock marks of these generators proves
\[
                   \operatorname{diag}(b)U\subset\mathbb Rh.        \tag{1}
\]
For each of the five indicators, its restriction of \(b\) is therefore
a multiple of the same \(h\). At most one can be nonzero, by disjointness.
If all vanish, \(b\) itself is clean. Otherwise \(h\) is supported on
the unique nonzero block; physical 18 belongs to it. At the first
reverse defect occurrence, physical 18, one has \(b_{18}+2h_{18}=0\).
Therefore \(B\) vanishes on this entire block as well as on the four
others. Its difference from \(b\) kills \(E_9\); as a single-clock
row killing constants it kills every scalar polynomial. It is zero
at physical 19, so the pinned terminal weight remains \(1/42\).

The compensated row itself also obeys a useful unconditional
pointwise identity \(B\odot d_f=0\). Indeed \(h\odot d_f\) kills
\(E_7\) at true cost \(2+2+7=11\) and is clock-local. A nonzero affine
multiplier of \(g\) cannot be clock-local modulo \(K\), since \(g\)
has at least five effective labels. Hence \(h\odot d_f\in\mathbb Rh\);
evaluation at 18 kills its combination with \(b\odot d_f\).
In the two-layer case \(h\odot v\) similarly kills \(E_6\), so lies
in \(K\). Consequently \(B\odot v\) is supported on the defect clock
and, since zero at 18, is a multiple of \(Z\). The only possible
exception to \(B\) itself being clean is thus a two-layer core with
the reverse defect clock equal to the reverse doubled clock. In
that exception, whenever \(B\) is not clean, (1) guarantees \(b\) is.

## 2. Count the nonfixed clean scores without discarding zero pools

Let \(\mathcal N\) be the set of effective forward head labels
(\(w^x\notin U^x\)), with monic hull \(P_{\mathcal N}\);
let \(G\) be the monic product of the shared roots of \(F,TQ\),
and \(m=\deg G\). The [Cauchy
identities](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
were re-earned without a fourth adjoint rank in the late-surplus inlet:
\[
 |\mathcal N|=11-m,\qquad
 b_{\rm ord}(X)-b_{\rm Lob}(X)
       =\frac{\nu\,(TQ/G)(X)Q(X)}{F(X)P_{\mathcal N}(X)},\quad \nu\ne0.
                                                                         \tag{2}
\]
Both rows have the same pinned terminal, which we subtract before
counting. The remaining Lobatto row is supported on the six roots
of \(F\). At an effective \(x\notin Z(F)\), the pole in (2) survives
exactly when \(T(x)Q(x)\ne0\); no other nonfixed pole is possible.
At a fixed effective label the marker \(F(c)=e_{19}+u_0+wQ(c)\)
forces \(Q(x)=0\), so such a label exists at most once.
Let \(i\) be its count and \(j\) the number of effective nonfixed
labels where \(TQ=0\). The number of actual nonfixed nonterminal
pools is exactly \(11-m-i-j\). Since \(m+j\le\deg(TQ)\), this is
at least \(11-\deg(TQ)-i\). All these pools have individual clean
nonterminal witnesses by §1. At such a witness \(wQ=F\ne0\).

In particular equality at seven forces \(i=1,\ \deg T=2,\ \deg Q=1\),
and \(m+j=3\). Thus \(TQ\) has three distinct real roots: its unique
\(Q\)-root is fixed and effective; each \(T\)-root is fixed or is
a nonfixed effective label at which the ordinary pool vanishes.
A nonzero constant \(Q\) instead gives \(i=0,\ \deg(TQ)\le2\).

## 3. A strict submatrix on actual clean indices

Suppose now \(U=d_f\mathcal P_4(C)\). Write \(D\in\mathcal P_2\)
for the true amplitude polynomial \(d_i=D(c_i)\ne0\) on each of
the five dirty blocks. The forward proof gives \(D(0)\ne0\).
On the clean indices \(d_i=0\). Write \(A_{\rm cl}\) for the
principal submatrix on the clean indices in their original order,
and \(J\) for scalar integration from zero. All clean-side
polynomial evaluations below use their actual clocks. For \(0\le k\le3\),
the full input \(C^k(D(c)-d_f)\) vanishes on every dirty stage and
equals \(X^kD\) on the clean ones. Its scalar degree and its true
pure correction both cost at most \(k+2\). Thus its actual advance
differs from \(J(X^kD)\) by a member of \(F_{k+3}\).
On the clean stages \(F_4\) vanishes, \(F_5\) restricts to
\(\mathbb Rw\), and \(F_6\) restricts to \(w\mathcal P_1(C)\).
In particular
\[
 A_{\rm cl}(X^kD)-J(X^kD)\ \in\
 \begin{cases}
 0 & k=0,1,\\
 \mathbb R w & k=2,\\
 w\mathcal P_1(C)& k=3 .
 \end{cases}                                                          \tag{3}
\]
This is a family of paid identities on a strict submatrix, not
an ordinary-order claim about that submatrix.

Let \(a\ne0\) be the first nonzero clean clock and \(z a\ne0,a\)
the second distinct one. The \(k=1\) identity gives \(J(XD)(a)=0\).
With \(D(aX)/D(0)=1-(3/2+3t/4)X+tX^2\), this parameterizes even
degree-one \(D\) (\(t=0\)). Moreover \(D(a)\ne0\): otherwise \(a\)
is a double root of \(J(XD)/X^2\), its only nonzero root. Strictly
before the first clean stage with \(c_i D(c_i)\ne0\), the exact
\(k=1\) identity would force this new clock to be that same \(a\),
a contradiction. If there were no such stage, all nonzero clean
clocks would be \(a\), contrary to §2.

If the first clean stage at \(a\) had \(w_i=0\), (3) for \(k=1,2,3\)
would make the integrals of \(XD,X^2D,X^3D\) all zero there.
Their linear combination \(\int_0^a X D(X)^2\,dX\) is strictly
positive, also when \(a<0\). Thus this first head value is nonzero.
It remains constant on clean repeats of \(a\) preceding the first
other nonzero clean clock: use (3) on \(X(X-a)D\) and
\(X^2(X-a)D\), whose clean input values vanish at both predecessor
clocks \(0,a\). Their primitives are then fixed multiples of \(w_i\)
at clock \(a\). At least one scalar integral is nonzero by the
preceding positive combination and \(J(XD)(a)=0\).

If \(w_i=0\) at the first clean stage of clock \(az\), the same two
inputs are zero at every earlier clean index and their errors in
(3) vanish at \(i\). Therefore, in normalized coordinates,
\[
 \int_0^z X(X-1)[1-(3/2+3t/4)X+tX^2]\,dX=0,\qquad
 \int_0^z X^2(X-1)[1-(3/2+3t/4)X+tX^2]\,dX=0 .                    \tag{4}
\]
The resultant in \(t\) is \(z^6 P(z)/14400\). Put \(s=z-1\);
then
\[
 P(z)=36z^4-200z^3+435z^2-420z+150
     =(6s^2-14s/3)^2+(3s-1)^2+182s^2/9>0 .                       \tag{5}
\]
This excludes a zero head at the second clock regardless of its
sign. Both labels have nonzero clean \(w\), hence effective local
head; neither occurrence can be the true terminal with \(w_{19}=0\).
Their clean marker values outside that terminal give the fixed-root
assertion. No coefficient of either equation in (4) was divided
out. The replay verifies the exact eliminant and positive identity;
the scope is a written chart restriction, not a Lean-native bound.
