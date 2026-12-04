# The doubled-clock calibration is determined by the clean hull

**Result.** In the remaining real nineteen-stage late-surplus
two-layer \((2,3)\) chart, suppose the marker \(Q\) is coprime to
\(F=XD_5\). Write \(H\) for the monic hull of the eleven
nonterminal clean labels; \(u,v=2u-1\) for the first reverse half
and double in forward units; and \(a,b\) for the next two distinct
measured labels, also in forward units. The previously local
coefficient \(\lambda\) of the two measured doubled rows is
already determined by \(H\), even if either \(u\) or \(v\) is
a fixed root of \(F\). The two unknown measured labels must
then form a **reciprocal pair with a prescribed parameter**.
This supplies an additional necessary condition, not an exclusion
of the unrestricted real nineteen-stage question.

Let \(L/F\) be the nonterminal Lobatto Cauchy row and use the
consistent normalization \(L H+T_* Q_*^2=0\bmod F\). Define
\[
              A_H(X)=(L(X)H(X)+T_*(X)Q_*(X)^2)/F(X).
\]
This is a polynomial, including at the fixed points. Then
\[
 \lambda=-4\,\frac{A_H(v)Q_*(u)}{A_H(u)Q_*(v)},\qquad
         (\lambda+2)(v-a)(v-b)=(1-u)(2v-a-b).                  \tag{1}
\]
In fact \(\lambda=1\) precisely when the exceptional measured
doubled repeat is a **forward dirty** stage. Neither the first
nor the exceptional doubled row is assumed clean.

## 1. At the doubled label the fitted coefficient holds after summing

Use the budget and notation of the [three measured
ratios](../erk12-late-surplus-two-three-three-measured-ratios/README.md).
There are exactly two nonterminal positions in excess of one
representative for each of the eleven clean labels and the five
forward dirty statuses. The reverse invariant rows are \(h,Z\)
at the primary defect clock \(\eta\) and doubled clock \(v\);
\(h_{18}\ne0,\ B_{18}=g_{18}=Z_{18}=0\). Here \(B\) is the
compensated ordinary score and \(g\) the true reverse head.
At the first measured double \(i\), \(B_i=g_i\ne0\). At its first
exceptional repeat \(k\), \(B_k\ne g_k\), by independence.
Normalize the actual \(Z\) as in the [reciprocal inlet
proof, §2](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md),
so \(B=\lambda g+Z\) on those two rows. We do **not** assert
this individual equality on all other physical rows.

On every dirty status the sums of \(g,h,Z\) vanish since they
kill its indicator. The sum of \(b\) there also vanishes:
its restriction is a multiple of \(h\) by the [two-layer carrier
theorem](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md),
and \(h\) has zero sum. Consequently \(B=b+\alpha h\) has
zero sum on each dirty status.

**Counting claim.** All clean representatives of the doubled
label lie among \(i,k\) and, only if \(\eta=v\), physical 18.
If \(\eta\ne v\), the first defect needs a separate extra at
\(\eta\), leaving at most one extra at \(v\). An unmeasured clean
in addition to two measured clean rows would use two there.
If exactly one measured row is dirty, its nonzero \(g_i=B_i\)
or \(B_k-g_k\) requires a same-status dirty companion, besides
the clean extra. If both are dirty, they cannot be the two
members of a single dirty pair, because their dirty \(B-g\)
entries do not sum to zero. Two required dirty extras are
again unavailable.

If \(\eta=v\), mark three distinct rows \(18,i,k\). A dirty 18
requires a dirty companion since \(h_{18}\ne0\); a dirty \(i\)
requires a \(g\)-companion, and a dirty \(k\) requires a
\(B-g\)-companion. Suppose there is another, unmarked clean.
With all three marks clean, this needs three clean extras.
With two marks clean, it needs two clean extras and one dirty
extra. With one clean mark it needs one clean extra, so the two
dirty marks must form a single dirty pair. If that pair contains
18, its other member cannot have a nonzero \(g_i\) or
\(B_k-g_k\), since both vanish at 18; if the pair is \(i,k\)
the \(B-g\) sum cannot vanish. Finally three dirty marks would
again need at least three dirty extras: in a single triple,
\(B-g\) vanishes at \(18,i\) but not \(k\); two disjoint pairs
would have to place two incompatible marks together. This proves
the claim. The exact replay also enumerates all status placements,
allowing up to five dirty statuses even at one numerical clock.

Summing \(B-\lambda g-Z\) at \(v\), the total on every dirty
status is zero. All its clean terms vanish by the claim and the
three known measured or initial readings. As \(Z\) has zero
sum, writing subscripts in parentheses for a **pooled** row,
\[
                       B_{(v)}=\lambda\,g_{(v)}.                 \tag{2}
\]
The sum of \(B-g\) there is zero exactly when \(k\) is dirty:
among the allowed clean rows only \(k\) can have nonzero
\(B-g\), and its entry is nonzero when it is clean.

## 2. Compute the pools even at a fixed root

The [exact Cauchy formulas, §3](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
were re-earned for the present true backward \(g\) in the
[three-adjoint inlet](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md).
With coprime \(Q,F\), \(H=G B_{\mathcal N}\): the fixed shared
roots of \(TQ,F\) and the effective forward labels are disjoint,
and their union is exactly the nonterminal clean labels.
Consequently the nonterminal ordinary Cauchy row is \(A_H/H\)
and \(g\)'s Cauchy row is \(\nu Q_*/H\), for a single nonzero
constant \(\nu\) depending only on the normalization. For every
clean label \(j\ne1\) the residues give
\[
         b_{(j)}=\frac{A_H(j)}{H'(j)},\qquad
         g_{(j)}=\nu\,\frac{Q_*(j)}{H'(j)}\ne0 .
\]
Indeed \(Q_*(j)\ne0\) at every such label since
\(F(j)=w_j Q(j)\) and \(F,Q\) are coprime. Also \(B\) and \(b\)
have the same pool. For completeness \(Z_{19},g_{19},h_{19}=0\)
as in the previous proof; none of \(u,v,a,b\) equals forward 1.

At each of \(u,a,b\) the *full pooled values* of \(B,g\) equal the
particular individual readings on the measured row. Away from
\(\eta,v\) there is only one clean representative, since another
would give a \(K\)-difference on that clock; all dirty sums vanish.
At \(\eta\ne v\) there is exactly one duplicate status, and if it
is clean its other member is 18 with both readings zero. If the
duplicate is dirty there is only one clean representative. This
also proves the assertion if a measured label itself is fixed,
where attempting to divide by \(F(j)\) would lose the conclusion.

The first half measures \(g/B=-1/4\), so
\(\nu=-A_H(u)/(4Q_*(u))\), necessarily nonzero. Substitute the
two residues into (2) for the promised \(\lambda\), with no
zero denominator. The statement about \(\lambda=1\) now follows
from the preceding \(B-g\) count and \(g_{(v)}\ne0\).
At \(a,b\) the original reciprocal law in reflected units,
\(\lambda+2=1/(Y_a-2)+1/(Y_b-2)\) for \(Y_j=(1-j)/(1-u)\),
is (1) in forward units.

## 3. A uniform pair test with no fixed-half exception

In addition to (1), define
\[
 D(Y)=(1-Y)^2(v-Y) A_H(Y)Q_*(u)
                        +(1-u)^3 A_H(u)Q_*(Y).
\]
The three original \(g/B=Y_j^2(Y_j-2)/4\) measurements and the
pool formulas give \(D(u)=D(a)=D(b)=0\), *including at a fixed
label*. The [multiplicity argument](../erk12-late-surplus-two-three-three-measured-ratios/README.md)
gives \(0,u,v,a,b\) distinct. Therefore the squarefree polynomial
\[
 P=\gcd\!\left(D(Y)/(Y-u),\,H(Y)/(Y(Y-u)(Y-v))\right)
\]
must have a monic quadratic divisor \(P_2\) satisfying
\[
                     (\lambda+2)P_2(v)=(1-u)P_2'(v).               \tag{3}
\]
Its roots are the particular measured \(a,b\), not just two
unrelated ratio collisions. This test works for \(F(u)=0\) or
\(F(v)=0\) also.

There is no need to split \(P\). Put \(d=1-u,\ s=\lambda+2\).
For any admissible first root \(Y\), the partner must be
\[
          m(Y)=v-\frac{d(v-Y)}{s(v-Y)-d}.
\]
Its denominator cannot vanish in an actual pair because
\(d(v-Y)\ne0\). This is an involution. Take the gcd of \(P\)
with the denominator-cleared \(P(m(Y))\), then discard poles
and fixed points \(Y=v\) or \(s(v-Y)=2d\). Any remaining root
has its distinct partner in the same gcd. The replay checks the
routine on planted *polynomial pairs* (not methods), including
the \(s=0\) case. At the [smooth \(M_{135}\) place](../erk12-late-surplus-two-three-finite-inlet/README.md)
the full \(A_H,\nu,\lambda\) are well-defined on all eighteen
nonzero orientations and none gives a compatible new pair.
The main gain is the independent true constraint (3) and its
applicability at fixed roots. No native Lean or new global
stage bound is asserted.
