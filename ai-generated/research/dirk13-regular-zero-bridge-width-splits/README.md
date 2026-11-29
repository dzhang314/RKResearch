# The common zero-grade-six bridge obstruction across regular DIRK13 width splits

This corollary is **separate** from both the
[nine-plus-eight nonzero-bridge obstruction](../dirk13-nine-plus-eight-bridge-obstruction/README.md)
and the [eight-plus-nine zero-bridge proof](../dirk13-eight-plus-nine-ordered-obstruction/README.md).
It reuses only the latter's proved algebraic reverse lemma.

Assume an ordered field and d∈{1,2,3,4,5}. An old bank has a
degree-five decoder, d distinct true exact-copy clocks including
0, and all old output weight supported on these exact copies.
Any of the d copy weights may themselves be zero. At each copy the
decoder evaluates to its physical coordinate and its primitive is
its physical row. Take **n=12−d new rows**, all with nonzero weight,
at distinct clocks disjoint from those d copies; the last forward
clock is 1. The physical map on new rows is precisely EJ D z_old
plus N times z_new−E D z_old with causal N. No direct added live
grade-six bridge is present. With B equal to the monic nodal hull
of the d copies, assume explicitly that the true rooted input
residuals Z at size seven span B P_(6−d) on the n new rows.
Neither the copy count nor this full rank is a hypothesis on an
arbitrary real order-13 DIRK.

Then the physical tableau cannot have order 13. As in the previous
proof, D_j=NᵀW_j−W_(j+1)/(j+1) kills the size-seven band and the
successive actual scalar-star inputs. For 0≤j≤5, the final star
has scalar degree 11−j, so D_j kills B P_(11−j−d)=B P_(n−1−j).
The first read is zero on all n sites. The remaining reads vanish
at the terminal; the second read is zero, and G=D₂ is nonzero at
the last proper row and therefore all n−1 proper rows, with
G_i B_i Dproper'(x_i) constant. D₃,D₄,D₅ are respectively
G times polynomials of degrees ≤1,2,3. For m=0,1,2 the true nested
order condition D₂[(1−c)^m A z] forces H_m=Nᵀ[(1−x)^m G] to kill
B P_(8−m−d)=B P_(n−4−m). The copy-vanishing remainder has
degree ≤6+m, hence quotient by B of degree ≤6+m−d≤n−3,
within G's annihilation range. This gives H_m in G P_(m+1).
The derived normalized reverse tableau is exactly the flag of the
previous proof. There are at least five proper reverse sites.
The lemma forces normalized g=G/(w h³) to be Y^j/6 for j=1,2,3,
where Y=(1−x)/h and h is the last proper gap.

The end-game uses the origin copy, so B=X H with H monic of degree
d−1. G kills B H because d−1≤n−3. Thus the physical quadrature of

    X H(X)² (1−X)^j

must be zero after multiplying by a nonzero clock normalization.
The old-copy contributions vanish: at origin there is the X factor
and at every other old copy H vanishes. But the integrand has
degree 2d−1+j≤12 and strictly positive integral. This follows
over the reals directly and over every ordered field from the
positive-definite rational moment matrices for the weight
X(1−X)^j on polynomials of degree ≤4. `dimensions.py` checks
each of their five leading determinants and the displayed bounds.

At total width 17, the most relevant cases are:

* **9 old + 8 new**, d=4, B=X(X−a)(X−b)(X−c), true B P2 band.
  The zero bridge is essential to distinguish this result from the
  earlier nonzero-bridge theorem. For the actual nine-old Boole
  and Jacobi-compatible copy banks, omitting the extra bridge
  gives precisely this B P2 band (see the earlier physical band
  verification); both are excluded on the stated regular new sites.
* **10 old + 7 new**, d=5, B degree five, true B P1 band. This is
  conditional on having such a physical bank and band, not proof
  that any ten-stage bank has this property.
* **8 old + 9 new**, d=3, true B P3 band, recovers the source theorem.
* The same proof covers 7+10, d=2, B P4 and 6+11, d=1, B P5
  if their genuine physical premises can be met.

No unrestricted lower or upper bound changes. In particular this
does not cover a nonzero-bridge 8+9 chart, new/old-label collisions,
extra weighted old rows outside the exact copies, or an unrelated
17-stage physical allocation.
