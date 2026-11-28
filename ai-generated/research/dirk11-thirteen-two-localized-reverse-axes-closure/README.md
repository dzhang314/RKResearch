# Two localized reverse axes cannot occur in normalized DIRK11/13

**Result.** Under the characteristic-zero normalized DIRK11/13
rooted-order hypotheses below, the two-dimensional annihilator
\(U_0=E_6^\perp\) cannot split into two nonzero covectors supported
on two distinct **numerical** clock fibres. The proof works whether
the genuine reflected cubic \(G\) uses one or both fibres, and
permits unweighted physical entries of \(G\).
As a consequence the entire normalized invisible one-clock
\(\alpha=\nu=0\) case with **two numerical labels of physically
nonzero** \(\beta h\) is impossible (all \(z=1,2\) footprints).
In particular this closes the multi-label distinct-\(h\) triple
cases left by the
[early cancelling-pair and single-label-\(G\) packet](../dirk11-thirteen-invisible-two-weighted-h-easy-cuts/README.md).
It is not an unrestricted stage claim: the real DIRK11 interval
remains **13–14**.

## Abstract criterion

In a characteristic-zero field let \(N\) be lower triangular
in the literal reverse order, with scalar clocks \(Y\) and
physical weights \(b_{\rm wt}\). Define \(W,I,G,\mathcal C\)
as in §1. The inputs to the criterion are:

1. The true first scalar read \(NW(Y)=W(Y^2/2)\) and
   \(G=NW(Y^2)-W(Y^3/3)\).
2. Two physical covector spaces \(U_0\subset Z_5\) of dimensions
   two and three, both zero at the actual terminal coordinate.
   They satisfy \(G,NG\in U_0,\ NU_0\subset Z_5\).
3. The actual weighted errors \(NW(P)-W(IP)\) lie in \(U_0\)
   for \(\deg P\le3\), in \(Z_5\) for \(\deg P\le4\);
   \(\mathcal C W(P)\in Z_5\) for \(\deg P\le3\).
4. At least five distinct nonzero numerical clocks carry live
   physical output weights. The normalized ordinary rule supplies
   five live aggregate nonendpoint labels, which is sufficient.

Then \(U_0\) cannot have two nonzero spanning covectors separately
supported on different numerical clock fibres. The proof's
samples are actual physical rows, not aggregate receivers.
The normalized terminal/rank assumptions and the actual
order-eleven payments give inputs 1–4 as spelled out next.

## 1. Actual flags, first samples, and the extra reverse row

Use the
[normalized signed ranks](../causal-profile-reduction/dirk-order11-thirteen-signed-cubic-census.md):
thirteen literal lower-triangular stages with actual order at least
eleven, true forward \(C(2)\) and reflected \(D(1),D(2)\), actual
terminal \(T\) at forward one with zero literal column, and
\(\dim E_6=11,\dim E_5=9,\ e_T\in E_6\setminus E_5\).
The weighted ordinary rule has at least five **live aggregate
nonendpoint** labels; this follows already from its exact
degree-ten \(c(1-c)\) Gram tests. The coefficient field has
characteristic zero; clocks and weights need not be ordered.

Write \(Y=1-c\), \(N=A^{\mathsf T}\) in literal reverse order,
\(W(P)=b_{\rm wt}P(Y)\) and \(I\) for zero-constant primitive.
Set
\[
 G=NW(Y^2)-W(Y^3/3),\qquad
 U_0=E_6^\perp,\qquad Z_5=E_5^\perp\cap\{T=0\},\qquad
 \mathcal C=YN-NY-N^2 .
\]
The actual \(NW(Y)=W(Y^2/2)\) is paid.
The true cubic \(G\in E_7^\perp\) gives \(G,NG\in U_0\).
The genuine unary grade step and zero terminal column give
\(NU_0\subset Z_5\), with \(\dim Z_5=3\).
The weighted degree-three, degree-four primitive errors
\(NW(P)-W(IP)\) lie in \(U_0,Z_5\), respectively
(orders \(3+6+2=11,\ 4+5+2=11\)).
For a weighted degree-three \(W(P)\),
\(\mathcal C W(P)\in Z_5\), using the actual
\((CA-AC-A^2)E_5\subset F_7\) and charge \(3+7+1=11\).
This is a commutator on a zero-profile image, not an
ordinary seventh-degree primitive read.

Suppose \(U_0\) is spanned by two nonzero covectors locally
supported at two different numerical clocks. Then \(YU_0
\subset U_0\), so
\(\mathcal C G=YNG-N(YG)-N^2G\in Z_5\) by the paid
inclusions above. In the normalized tableau each local covector also sums to zero on
its own numerical clock (the pure constant is in \(E_6\)), but the
abstract argument does not need that extra property.

The first weighted nonzero reverse clock \(x\) has
\(G_{x_1}=b_{x_1}x^3/6\ne0\) at its first weighted
physical stage \(x_1\), by the genuine low moments
and its own diagonal \(x/2\). All earlier weighted
nonzero donor numbers until the first other weighted
nonzero clock \(y\) are \(x\). At every physical row
in that strict prefix,
\[
 G_i=x (NW(Y))_i-b_iY_i^3/3.
\]
Thus at weighted \(x\) stages \(G_i/b_i=x^3/6\),
and \(G_i=0\) at all zero-weight and numerical-zero
weighted rows there. At \(y_1\), if \(G_{y_1}=NG_{y_1}=0\),
then \(NG_{y_1}=0\) kills the original total \(x\)
**weighted tap**, even if some \(x\) weights cancel
in aggregate. Its remaining actual scalar moments
would force \(d_{y_1}=y/2\) and \(d_{y_1}=y/3\).
Therefore \(G,NG\) cannot both be zero there.
These observations identify the two localized
support clocks as exactly \(x,y\) (both nonzero),
with the corresponding basis covectors \(L_x,L_y\)
live at their first weighted physical rows. In
particular if \(G_{y_1}=0\), then \(G\) is **identically**
zero on \(y\): its coefficient along \(L_y\) must
vanish. In that case \(L_y\) is still live at \(y_1\)
because \(NG_{y_1}\ne0\). This does not require
either \(x\) or \(y\) to be an ordinary live aggregate
label, nor that either differ from reverse clock one.

Let \(v\) be the third distinct weighted nonzero
numerical label, outside \(x,y\), and \(v_1\) its first
weighted row. It exists by the ordinary support count.
Write \(k_x=G_{x_1}/b_{x_1}\ne0,\ k_y=G_{y_1}/b_{y_1}\),
and call a physical member at \(q\in\{x,y\}\) a
**departure** if \(G_i-k_q b_i\ne0\).
This includes a zero-weight row carrying live \(G\).
A same-clock weighted repeat with unchanged quotient
is not a departure.

## 2. There is no departure before the third weighted clock

There cannot be a departure before \(y_1\):
the strict-prefix formula handles every prior
weighted \(x\) member and every zero-weight row,
regardless of its number \(Y_i\). A departure at
\(q\) between \(y_1\) and \(v_1\) therefore has its
first weighted \(q\) member already present.
The corresponding \(G\) component at \(q\) is
live, because \(k_q=0\) would make \(G\) identically
zero on that fibre (only possible at \(y\)).

Take \(Q=Y(Y-x)(Y-y)\). Both \(W(Q),W(YQ)\)
vanish through that departure, since the only
weighted nonzero labels then are \(x,y\);
all zero-clock and zero-weight inputs vanish.
The true degree-three error on the \(q\) fibre
is one multiple of the actual \(G\) there.
The two zero-prefix \(NW(Q)\) readings,
at the first weighted \(q\) row and the departure,
therefore give \(IQ(q)=0\): subtract \(b_i/b_{q_1}\)
times the first error read from the second to
kill the weighted primitive and leave the live
departure times the single multiplier. This
works even when \(b_i=0\).

Writing \(r\) for the other member of \(x,y\), the
exact identities are
\[
 IQ(q)=q^3(2r-q)/12,\qquad
 r=q/2,\qquad IQ(Y)=Y^2(Y-q)^2/4,\qquad
 I(YQ)(q)=-q^5/120\ne0 .
\]
To see the second prefix rank, let
\(S=NW(YQ)-W(I(YQ))\in Z_5\).
On the two literal \(q\) samples its entries are
\(-b_i I(YQ)(q)\).
They separate \(S\) from the nonzero local \(G\) on
\(q\): the determinant of the two columns on those
samples is
\[
 b_{q_1}\, I(YQ)(q) \,(G_i-k_q b_i)\ne0 .
\]
The first weighted row at the **other** clock has
its own local covector live, even in the one-label
\(G\) case, so these three samples detect all
\(Z_5\). Therefore the actual
\(\mathcal C W(Q)\in Z_5\), zero on this prefix,
vanishes globally. At \(v_1\) the first live
\(W(Q)\) gives the first-support equation
\(-d_{v_1}^2 W(Q)_{v_1}=0\), hence \(d_{v_1}=0\).
The actual \(NW(Q)_{v_1}=0\) and the degree-three
error at \(v_1\) (outside both local supports)
then give \(IQ(v)=0\). This contradicts the
displayed square at \(v\ne0,q\).
Thus there is no departure before \(v_1\).
Equal normalized weighted-backup members can
interleave throughout and were not excluded.

## 3. Three literal samples determine the actual commutator

Before \(v_1\) choose the actual interpolant
\[
 P(Y)=Y(Y-v)(aY+b),\qquad P(x)=k_x,\quad P(y)=k_y .
\]
The degree-at-most-three polynomial exists uniquely:
the two affine values are \(k_x/[x(x-v)]\),
\(k_y/[y(y-v)]\) and their locations are distinct.
All these denominators are live. The input
\(D=G-W(P)\) is zero through \(v_1\): the first
two numerical fibres have had no departures,
\(P(0)=P(v)=0\), outside weights before \(v_1\)
can only have clock zero, and no unweighted
row outside the axes carries \(G\).
Thus at \(v_1\), \(NW(P)=NG=0\) and the true
degree-three error vanishes there, so \(IP(v)=0\).
Its exact primitive specializes to
\[
 IP(v)=-v^3(av+2b)/12,\qquad
 b=-av/2,\quad a\ne0,\quad IP(Y)=aY^2(Y-v)^2/4.
 \tag{1}
\]
The \(a\) guard follows from \(P(x)=k_x\ne0\).
In particular \(IP(x),IP(y)\) are live.

We find one actual row of \(Z_5\) live at \(v_1\),
where both localized \(U_0\) directions vanish:

* **Multi-label \(G\).** Let \(G_x,G_y\) be the
  actual restrictions of \(G\) to \(x,y\).
  They both belong to \(U_0\); \(k_x,k_y\ne0\).
  If \((NG_x)_{v_1}=0\), then
  \((NG_y)_{v_1}=0\) from \(NG_{v_1}=0\).
  Since there was no departure, these equations
  kill the two original **weighted taps**,
  including every exposed physical same-head
  repeat. Here an earlier unweighted row cannot
  contribute \(G\) because it too would be a
  departure. Then at \(v_1\) the first and
  second true weighted reads force both
  \(d_{v_1}=v/2\) and \(d_{v_1}=v/3\), as
  \(G_{v_1}=0\). Contradiction. Thus the paid
  \(NG_x\in Z_5\) is live at \(v_1\).
* **Single-label \(G\).** Here \(k_y=0\).
  By (1) and \(y\ne0,v\), \(P(y)=0\)
  gives \(y=v/2\). The true \(NG_{v_1}=0\)
  kills the full weighted \(x\) tap, again
  because no departure occurred, even if a
  cancelling equal-head pair was fully
  exposed at \(x\). Therefore the actual
  \(NW(YP)_{v_1}=0\): the only other weighted
  donor clocks are \(0,y,v\), and at those
  \(YP\) vanishes. The degree-four error
  \(NW(YP)-W(I(YP))\in Z_5\) has live
  value \(-b_{v_1} I(YP)(v)\) there, since
  \(I(YP)(v)=-a v^5/120\ne0\).
  This includes all the original zero-weight
  ghost positions and needs no weight mask.

In both cases the actual \(x_1,y_1,v_1\) reads
detect all \(Z_5\): \(U_0\)'s generators are live
on \(x_1,y_1\) separately, and the extra row
is live at \(v_1\), where they vanish.
The actual \(\mathcal C D\in Z_5\) by the paid
weighted commutator and \(\mathcal C G\in Z_5\).
It has zero prefix through \(v_1\), hence
\(\mathcal C D=0\) globally.

## 4. The first remaining support always contradicts the square

Some actual \(D\) is nonzero. Otherwise any live
ordinary nonendpoint outside \(x,y\) would be a
root of \(P\), and (1) shows that all nonzero
weighted labels would belong to
\(\{x,y,v,v/2\}\), at most four. There are at
least five live ordinary nonendpoint labels.
In the distinct-\(h\) triple case its first
unmatched physical head also guarantees a
nonzero \(D\), but is not needed for the count.

At the first nonzero \(D_i\), all earlier
inputs and outputs are zero; the actual
commutator is \(-d_i^2D_i=0\), giving
\(d_i=0\) and \((ND)_i=0\).
The true paid fit
\[
 ND+W(IP)\in U_0
\]
follows from \(NG\in U_0\) and the degree-three
weighted error. If \(Y_i\) is outside \(x,y\),
its \(G=0\); nonzero \(D_i=-b_iP(Y_i)\)
makes \(b_i\ne0,\ Y_i\ne0,v\). The fit then
gives \(IP(Y_i)=0\), contradicting (1).

If \(Y_i=q\) lies at \(x\) or \(y\), then
\(P(q)=k_q\ne0\): otherwise that fibre's
\(G\) vanishes identically, since its first
weighted \(L_q\) reading was live, and then
\(D_i\) is zero there too.
The fit's \(U_0\) term on this fibre is
one multiple of its genuine \(G\).
The older zero \(ND\) read at the first
matched \(q\) gives that multiplier \(IP(q)/k_q\).
Consequently on the actual first nonzero
\(D_i\), \((ND)_i=(IP(q)/k_q)D_i\ne0\),
again impossible. This includes a live
unweighted \(G\) departure and any changed
weighted quotient, with no assumed diagonal
equality among the mates.

It follows that the hypothesized two
numerically localized axes cannot exist.

## 5. Separate q=2 corollary and exact replay

For two numerical labels of physically nonzero
\(\beta h\) with grouped \(\alpha_s=\nu_s=0\),
each localized \(\beta h\) row is in \(U_0\)
and has disjoint support from the other.
Indeed in the actual
\(E_6=\mathcal P_5(c)+K g+\mathcal P_2(c)h+K e_T\)
decomposition the \(\alpha=0\) tests kill
the pure scalar evaluations, the \(\nu=0\)
tests kill the \(h\) term, the weighted cubic
is invisible, and \(h_T=0\).
The two-dimensional rank then gives the
forbidden direct sum. There is no assumption
that all other \(h\) coordinates are zero,
that any two physical rows have the same
diagonal, or that either support label is
an ordinary interior. The argument rules out the
remaining multi-label distinct-\(h\) footprints
and in fact subsumes both of the previously
frozen easy cuts without an output-weight mask.

More generally this result can be reused in
another normalized chart once its two
localized \(U_0\) axes are actually proved;
it does not assert such a localization in
the remaining zero- or one-weighted-head
cases with \(z=1,2\).

**python3 verify.py** checks the exact primitive
specialization and the 2-by-2 departure determinant.
The theorem is the pure characteristic-zero
argument above, not a positive-residue inference
or full Lean HasOrder theorem. No unrestricted
stage improvement is asserted.

The [portable Lean scalar companion](../../lean/RKCert/ReviewedNative/DIRK11LocalizedAxesPrimitive.lean)
checks the cleared endpoint, square, weighted endpoint, and departure
identities over arbitrary commutative rings on all four target releases.
The chronology proof uses a characteristic-zero field and is not a
full native tableau theorem.
