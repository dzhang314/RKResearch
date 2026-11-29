# Two independent moving forward releases on the eight-row source do not yield a real 17-stage order-13 DIRK

**Scope.** The old eight chronological rows and degree-five decoder D are
the [literal two-clock source](../dirk13-two-free-copy-eight-bank/README.md)
at ANY nonsingular ratio r=b/a and scale a≠0. Write B=X(X−a)(X−b),
F=B², σ=F′, ℓ=[X⁵]D. For ANY nine mutually distinct new clocks x_i,
all with nonzero individual weights, ending at the true terminal 1,
consider the lower-triangular physical extension

    (Az)_new = EJ(D z_old)+V ℓ(z_old)+N Z(z),
    Z(z)=z_new−E(D z_old),     U=N Eσ−EF−6V.

E evaluates at the new clocks, J integrates from zero, N is lower
triangular, and V is unrestricted. The new sites avoid the three
integrated old sites 0,a,b and, at r=−5/3, also the extra old point
copy s=−a. No zeros or signs are imposed on the eight old weights.
No relation between the two error profiles V,U is assumed.
The real order is at most 12. The [actual order-12 benchmark](../dirk13-tilted-fourth-copy-real12/README.md)
attains this ceiling at r=−5/3. This is not a restriction on other
eight-row sources, general sixteen- or seventeen-stage tableaux,
repeated/overlapping new clocks, or earlier direct forward errors.

## Scalar tests and the actual old rank

With c the physical clock, the cubic primitive defect h=Ac²−c³/3
is zero on all nine new rows by the displayed physical formula and
old decoding. On the old rows it is a³ times the following normalized
values in chronological order:

    0, 1/384, −1/48, 1/128, −1/84, 0,
    −(3r²+8r+5)/(288r²−282r+60), 0.

The five potentially dirty sites are pairwise distinct, even when
an *integrated* copy shares one of their labels. The genuine tests
b·c^k h=0, 0≤k≤4 (rooted grades at most 8), force each dirty weight
times its own h to vanish, by Vandermonde isolation. Only 0,a,b can
carry old weight unless r=−5/3; the other potential root −1 is a
literal pole. At −5/3 the site s=−a can carry weight. It is a true
point copy for every input, but its physical row is

    A_old,s = J_s D + τ ℓ,   τ=(71/264)a⁶ ≠ 0,
    σ(s)=0,                  F(s)=(16/9)a⁶.

The remaining three old physical rows are unmodified J D copies for
every input. Direct substitution on all eight columns certifies these
identities; they do not assume positivity or integration at the fourth
copy.

Through size 6 the new stage inputs are pure, since sources of size≤5
decode exactly and have zero degree-five coefficient. For a size-six
input, with ideal monomial ηX⁵, D decodes ηX⁵−ασ. Its primitive on
every live site is the ideal primitive plus ηV+αU, extending V,U
by zero on the integrated old copies, and by V_s=τ, U_s=−F(s)−6τ at
the tilted one. The star c⁵ has α=0, η=1; another tree has nonzero α
throughout the stated domain. Genuine scalar products with c^k give

    sum_all b V c^k = sum_all b U c^k = 0       (0≤k≤6).

The upper budget is 6+6+1=13. In particular the V equation at −5/3
includes b_s τ s^k, which need not be zero. Scalar quadrature of
any polynomial through degree 12 is exact.

Write y=1−x, W_j=w y^j and D_j=NᵀW_j−W_(j+1)/(j+1). On the full
physical output L_j(z)=sum b(1−c)^j z, signed integration by parts gives

    L_j(Az)−L_(j+1)(z)/(j+1)=D_j·Z(z)    (0≤j≤6).

Indeed the polynomial primitive and input have degree ≤6+j and agree
with the physical integrated old rows; the fourth-copy correction, if
present, cancels with the full just-proved V moment against (1−X)^j.
Consequently D_j kills each actual size-m residual if m+j+1≤13,
by expanding powers into leaf grafts and applying the true order
conditions. Let P_k denote polynomials of degree ≤k.

## Ratios other than −5/3

Generically *nonunary* size-seven inputs alone give B P3 pure
residuals; the [nonunary exact minor](../dirk13-eight-plus-nine-nonzero-hermite-bridge/README.md)
isolates the only nonpole degeneracies as 3r+5 and 170r²−165r+36.
At either root of the latter quadratic nonunary size-seven rank is
three, but cumulatively including the true inputs c^k φ_7, 0≤k≤3,
gives ranks 3,5,6,7 of polynomials divisible by B and of degree
≤6+k. Thus all B P6 are paid through size 10 there. These products
reapply D to the multiplied *physical* old stages. For generic ratios,
successive stars c^k are always physical pure coordinate powers with
monic residual in degrees ≥7 and give the same inclusion. Two further
stars give B P7 and B P8 through sizes 11 and 12.

It follows D₀=0 on all nine sites. Its terminal equation gives N_tt=0,
hence D_j,t=0 for all j. Then D₁=0 on the eight proper sites, and
G=D₂ kills B P6 there. The reverse first proper trapezoidal row forced
by the two exact adjoints has G_*=w_* (1−x_*)³/6≠0. Let D8 denote
the monic proper hull. Vandermonde gives G_i B_i D8′(x_i)=constant≠0.
On the actual size-seven unary inputs multiplied by c^k, k≤3, the
residual is x^k(ηV+αU) plus a polynomial of degree ≤6+k vanishing
at all three integrated copies; this entire polynomial is in B P6.
Independence of (η,α) therefore gives G V,G U perpendicular to P3.
Barycentric duality makes both proper profiles B times a polynomial
R of degree ≤3. Pair the respective scalar moments against
(1−X)(B/X)Q, Q∈P3: the terminal dies regardless of its release value,
and scalar exactness gives ∫X(1−X)(B/X)R (B/X)Q=0. Set Q=R; positive
Jacobi Gram gives R=0, then the ordinary unweighted moment determines
the terminal release to be zero. Thus V=U=0. This restores the actual
pure Hermite size-seven rank four even at the exceptional quadratic
roots (all 48 trees are now available); the [regular pure no-go](../dirk13-eight-plus-nine-ordered-obstruction/README.md)
excludes order 13.

## Fourth-copy case r=−5/3

Put B4=B(X−s), P=τ B/B(s), v=V−P and W=U−(U_s/τ)V. Extend v,W
by zero on all four old copies. Nonunary size-seven residuals span
B4 P2. Every unary size-seven residual is a polynomial in B4 P2 plus
ηv+α[W+(U_s/τ)v]: replacing V by P and U by (U_s/τ)P agrees at
each old point, including the tilted primitive. Since the two tags
are independent, the true grade-seven span is the full physical image

    B4 P2 + span(v,W).

This equality does not require v,W to be independent as nine-vectors.
The ranks, including the separate polynomial and two formal tags, are
checked in source-rank.py. Pure stars in degrees ≥7 each add a monic
power after removing the degree-five decoder. Applying actual c^k
multiples of the grade-seven inputs gives, on the full nine,

    D_j ⟂ B4 P_(7−j),    D_j ⟂ v P_(5−j), W P_(5−j),    0≤j≤5.

Indeed the difference Z(c^k φ)−x^k Z(φ) is the evaluation of
x^k Dφ_old−D(c_old^k φ_old), degree ≤5+k, divisible by B4. Here
k≤5−j, hence the order cost is at most 7+k+j+1=13. No higher
primitive is asserted to be pure.

We will repeatedly use the following polynomial-on-proper impossibility:
if V_i=T(x_i) on the eight proper sites with T=P+B4 Q2 (Q2∈P2),
then T has degree ≤6, matches V at all four old sites, vanishes at
0 and has T(s)=τ≠0. The scalar test of V against (1−X)S, S∈P5,
kills the terminal regardless of V_t. Quadrature gives
∫X(1−X)(T/X)S=0 for every S∈P5, so T=0, a contradiction.

If D₀≠0 then its B4 P7 annihilation on nine gives
(D₀)_i B4_i D9′(x_i)=a nonzero constant; the v P5 annihilation then
gives v=B4 Q2 on all nine. This is impossible by the lemma. Thus
D₀=0 and N_tt=0. If D₁≠0 its B4 P6 and v P4 constraints give exactly
the same conclusion on eight proper sites. Hence D₁=0. Now G=D₂ has
the same nonzero trapezoidal value as above, and on eight proper sites

    G_i B4_i D8′(x_i)=H(x_i),    deg H≤1,  H not identically zero,
    G_i v_i D8′(x_i)=Q(x_i),    G_i W_i D8′(x_i)=R(x_i),   deg Q,R≤3.

The cases below use all available same-budget moments and nested reads.

### H has no zero at a proper site

Write L=B4/H on the eight proper sites, so v=LQ and W=LR.
The size-seven image projected to these sites contains L P3: if H
is affine nonconstant, HP2 and Q span P3 unless H divides Q; such
divisibility, or deg Q≤2 in the constant-H case, makes v=B4 P2 on
all proper sites, just excluded. The clock-multiplied true residuals
through size 7+k then contain L P_(3+k) on the proper sites. To see
the induction, multiply any grade-≤7+k linear combination by c;
more explicitly Z(c^m φ_7)−x^mZ(φ_7), already divisible by B4, has
degree ≤5+m, hence after division by L has degree ≤m+2. It is already
in the preceding span. No division by H at an old copy is necessary.
Thus D_j annihilates L P_(8−j) for j=2,3,4,5, and D₃,D₄,D₅
are respectively G times polynomials of degrees ≤1,2,3.

For m=0,1,2 let K_m=Nᵀ(y^m G), whose true terminal coordinate is
zero. On the proper sites, H times the correction

    Z((1−c)^m Az) − y^m N Z(z)

equals the evaluation of
H[y^m(JD+Pℓ)−D((1−c_old)^m A_old z_old)]+y^m B4 Qℓ.
Here JD acts on z_old. This polynomial has degree ≤7+m and vanishes
at all four old copies by the full physical row formula, even when H
vanishes there. That correction is consequently L P_(3+m), which G
annihilates (G⊥L P6). Applying D₂ to the indicated physical input gives
K_m⊥Z(z) for size(z)≤9−m. The clock-multiplication argument gives
K_m⊥L P_(5−m) hence K_m∈G P_(m+1) on all nine coordinates, terminal
included. On proper sites G_i L_i D8′=1 justifies these dualities.

### H vanishes at one proper site d

H is genuinely linear and G_d=0; Q and R also vanish there. At the
seven other proper sites V agrees with T=P+B4(Q/H), with Q/H∈P2;
W=B4(R/H). It must disagree at d by the polynomial-on-proper
impossibility. Thus the size-seven band, restricted to the eight proper
sites, contains B4 P2 and the undiluted point mass at d. Clock products
take the polynomial part to B4 P_(2+k) at size 7+k: the difference
Z(c^m φ_7)−x^mZ(φ_7) is in B4 P_(m+1) as above. All size-seven
dualities imply (D_j)_d=0, j=2,3,4,5. With d removed, G_i B4_i
times the seven-point hull derivative is a nonzero constant. The
polynomial moments already obtained give D₃,D₄,D₅∈G P1,G P2,G P3.

For K_m the same correction argument works without division by H:
on the seven sites carrying G, substitute T for V. The correction
is now a polynomial of degree ≤6+m divisible by B4, since T
matches the physical tilts at the old points. This is in B4 P_(2+m)
and is killed by G. Thus K_m annihilates the whole true band through
size 9−m, including the point mass at d and B4 P_(4−m). Consequently
(K_m)_d=0 and K_m∈G P_(m+1) on all nine, again including terminal.
In both cases the observed core size 7, two additional clock lifts
at most in the nested step, and m≤2 give actual physical grades ≤13.

### Fifth-stage reverse gate; why even a single zero cannot evade it

In reverse chronology, normalize Y=(1−x)/(1−x_*) at the first
proper site x_*. Write Ahat=diag(1/w)Nᵀdiag(w)/(1−x_*) and
g=G/[w(1−x_*)³]. The conclusions in either case are the nine
physical reads of the [reverse eliminant](../dirk13-eight-plus-nine-ordered-obstruction/README.md):
the ordinary primitive of 1,Y is exact; the primitive of Y² is
Y³/3+g; the primitive errors of Y³,Y⁴,Y⁵ are g times polynomials
of degrees ≤1,2,3; Ahat(Y^m g) is g times a polynomial of degree
≤m+1, m=0,1,2. The first proper stage has g=1/6. No causal taps
are identified or merged.

If a first proper zero occurs after at most three nonzero proper
rows, the three g-reads force its individual taps to each earlier
proper row to vanish, by Vandermonde on those at most three clocks.
The only surviving taps are the origin and the current row at Y≠0,
and its diagonal would have to be simultaneously Y/2 and Y/3
from the Y and Y² reads. If there are at least four earlier nonzero
proper rows, the fifth-stage proof only requires comparisons with
earlier nonzero g: on the ordinary and exceptional fourth-slope
branches its determinant is a nonzero multiple of Y²(Y−Y4)²
*independently* of the next g. It rejects any separated fifth proper
site including one with g=0. On the remaining branches the initialized
profile is g=Y^l/6, l=1,2,3; the two propagated linear identities for
g−Y^l/6 forbid even a first departure to zero at any proper site.
Accordingly the one-zero case is impossible, and the no-zero case must
have one of these three monomial profiles on all nine.

Finally G⊥B4 P5, B4=X H3 with H3 monic cubic; all old outputs with
possibly nonzero weight are at roots of B4. The exact scalar moments,
using the monomial g and testing with H3, give
∫_0^1 X(1−X)^l H3(X)² dX=0. This is impossible over the reals.
The degree is 7+l≤10, below the exact quadrature budget. No claim
that weights are positive or that the clocks lie in [0,1] was used.

## Exact replay and separate scopes

With Python 3 and SymPy, run `python3 -B source-rank.py` alongside
the earlier Boole source packet. It enumerates every old rooted stage
through size seven, checks exact function-field coefficients and the
two exceptional ratio classes over Q and a quadratic field, and
independently checks the fourth-copy primitive on all eight columns.
`source-rank.txt` is the receipt. The separate
[fixed-geometry interval gates](../dirk13-tilted-fourth-copy-grade13-gates/README.md)
measure three nonzero scalar defects of the exact real order-12
benchmark. They are not hypotheses of the present moving obstruction.
