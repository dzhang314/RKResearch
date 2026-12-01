# Original real DIRK14 M6: saturated (2,2) zero pools fail the reverse cubic gate

**Theorem and exact scope.** An original real ordinary lower triangular order-14 RK method of width 19 with full E11, original M6 double gain E7→E8, actual reverse/forward invariant-core dimensions (k,z)=(2,2), every numerical q pool zero, and **f5=4** is impossible. No assumption on F4 is made: the rank-two escaping fourth is included. The unsaturated case is separate (its existing proof is not used here). Nor does this exclude nonzero pools, other ranks, or unrestricted width 19.

Use §§1–3 of the original [seven-label and unmatched reverse flag](../dirk14-m6-two-two-zero-pool-seven-labels-unmatched/README.md). Its actual cubic d is a nonzero clock-local vector spanning true M3, and U_r has an independent clock-local axis e. In the original physical reverse order put Y=1−C, V the original ordinary weight vector in that order, N the reversed A transpose; all vectors and spaces below are in that order. N is lower triangular. Writing θ for the reflected clock of e, the true spaces have

    M4 = span(d,r),   r=q+αe,
    M5 = span(d,r,Yr) = span(d,r,q(Y−θ)).

Here M4 is genuinely unmatched. The identities use that d and e are clock-local; they hold if their clocks coincide, or at either numeric endpoint for e. The head q has seven raw supported labels, and its restriction at each label is perpendicular to the restriction of U_r. The actual terminal identity e_s=G(c)+u_s holds with G=xD and u_s∈U_f. Thus each whole non-grid block has its literal indicator in U_f, and at 1 the complete **preterminal** indicator (excluding the literal terminal) is in U_f. The ordinary pooled masses at the eight fixed Lobatto labels are positive. These statements do not assume any coordinate algebra or identify E8, E9 or E10 with the numerical spine. Saturation gives U_f⊂F5; this particular grade will be necessary below.

## 1. The literal first d pivot and a causal one-axis reverse quotient

The true D2 identity and actual cubic are

    N(YV)=Y²V/2,       d=N(Y²V)−Y³V/3.

Let i be the first physical reverse row with y_i V_i≠0. Such a row exists because the fixed ordinary pooled masses at nonzero inverse labels are positive. Earlier YV and Y²V coordinates are zero and N is lower triangular, so every earlier d entry is zero. At i, D2 gives N_ii=y_i/2 (the input y_i V_i is nonzero). Consequently

    d_i = y_i³ V_i/6 ≠ 0.

Thus i is the first nonzero coordinate of the **true physical d**, not of an aggregate class. Put s=y_i, κ=V_i/d_i; both are nonzero. Since d is clock-local, its entire support is at s.

On the raw reverse coordinate vector n define Q n=(n_i/d_i)d. It is a clock-commuting projection onto Rd. It is causal: its only input is physical i and all its nonzero outputs are at or after i. Let π retain the nonpivot coordinates of I−Q, and let E lift those coordinates with zero at i. Then πE=I, Eπ=I−Q, ker π=Rd, and the linear matrix N′=πNE on the retained reverse chronology is lower triangular. Indeed, a retained output reads its own original row and, if corrected, the earlier row i only; both use no subsequent raw input. This is **not** deletion of an RK stage, and no equal-row or weight interpretation of its entries is needed. For every polynomial p in the original inverse clock,

    Q(V p(Y)) = κ p(s) d.

In particular this discarded source uses only d; e is **not** removed and no advance N e is charged to the low grades.

Write β=πV. An off-grid block's original weight vector restricted to that block is exactly b times its actual U_f indicator, in forward notation. In saturation that indicator lies in true F5. Its ordinary product covector is therefore in M5=Ann E8 by real order 14: test its product with any true E8 vector, whose total stage grade is at most thirteen. The same holds for every preterminal numeric-one row treated together by its preterminal indicator. A **localized** member of M5 is in Rd: in the displayed true M5 write its q multiplier as an affine polynomial, and evaluate at the other raw q-supported labels, modulo their local U_r. The polynomial vanishes at at least two distinct labels and hence is zero. The coefficients of r and Yr are both zero, so there is no independent e term. Therefore β is zero at every retained off-grid block and all preterminal numeric-one rows, in their reflected order.

At each of the seven reflected G labels, β has some nonzero coordinate. Indeed, subtraction of a multiple of d preserves each local sum (d is local and kills the unit), and the removed coordinate is literally zero after I−Q. The original local sum is positive. No statement about an individual ordinary sign or the location of surviving mass at y=1 is needed.

At every retained clock with nonzero β choose the earliest physically nonzero β entry and subtract its appropriate multiple from each later same-clock entry. This invertible lower triangular same-clock shear S makes the scalar source have at most one active coordinate per clock. Replace π,E,N′,β by Sπ, ES⁻¹, SN′S⁻¹, Sβ. This changes no chronology, clock commutations or kernel, and Eπ=I−Q is unchanged. Consequently there are seven distinct nonzero inverse clocks with one weighted site each: the six proper D roots (D(1−x)=D(x)) and **the literal numeric value 1**, potentially in any position. A weighted inverse-zero site is harmless for anchored inputs. The proof does not assume that inverse value 1 is last or that it is represented by a potentially deleted original origin row.

## 2. Every low compensated reverse error stays in one true line and its clock shift

We use N′,π,E,β after the shear. Put r′=πr. The original actual spaces and ker π=Rd give exactly

    π M4=R r′,    π M5=span(r′,Y r′).

The first line is nonzero and the second has dimension two. A component proportional to e can still occur inside r′, but it provides no **independent** correction. The actual advancement N M_j⊂M_{j+1} follows from the duality M_j=Ann E_{13−j}. In particular N d∈M4, N r∈M5, and E r′−r∈Rd. Thus N′ r′ lies in π M5.

For inverse polynomial input p of degree j, the true reverse primitive

    N(V p(Y))−V (Jp)(Y),     Jp(y)=∫₀ʸp(t)dt,

lies in M_{j+1}. In fact pairing with any original E_{12−j} vector with scalar model f(c) gives the difference of ∫₀¹p(1−c)(∫₀ᶜ f(t)dt)dc and ∫₀¹f(c)(∫₀^{1−c}p(t)dt)dc, zero by Fubini. Both exact reads use total stage grade at most thirteen. The compensated error differs by −κ p(s) π N d, in the projected M4, by §1. Thus the degree-three errors lie in Rr′ and the degree-four errors lie in r′P₁. No membership of E8 in the numerical spine, and no projection by the whole U_r, is used.

Scale the retained clock and matrix by s, writing x=y/s, X for its diagonal, T=N′/s, and R=(κ/s)π N d. D2 and the actual D3 (the latter's d disappears under π) give the two exact mates

    T(β x)=β x²/2−R,       T(β x²)=β x³/3−R.

Here and below scalar notation denotes coordinatewise evaluation. If R=0, the first retained nonzero weighted x would require the same diagonal to equal both x/2 and x/3 by causality. Hence R≠0, R spans πM4, and the actual caps are

    T(β p)−β Jp ∈ R·P₀   for deg p≤3,
    T(β p)−β Jp ∈ R·P₁   for deg p≤4,
    T R ∈ R·P₁.

The first cap for constant or degree-one/two inputs uses their true lower primitive identities and the same compensation. The scaling is exact since J[p(y/s)](y)=s(Jp)(y/s). Now for deg p≤3 the commutator K_T=XT−TX−T² applied to βp lies in R·P₁: expand T(βp) into βJp plus a constant times R; the shifted input xp and primitive input Jp both have degree at most four; and TR stays in R·P₁. The three modeled terms cancel by xJ−Jx=J². Every second advance is an identity for the same compensated chronological matrix.

## 3. The genuine three weighted debut gate, including when y=1 occurs

Let a,b,z be the scaled clocks of the first three retained nonzero weighted sites. They are distinct and nonzero. A signed entry below may be divided by the ordinary β at a weighted site only; no positivity is needed. At the first weighted a, all previous scalar inputs βx,βx² vanish. Solving the two mates gives

    R_a/β_a = a³/[6(a−1)],      T_aa = a(2a−3)/[6(a−1)].

In particular a≠1 (this is the **scaled** a, not a ban on literal y=1), and R_a≠0. The degree-three read at a then calibrates

    T(β x³)=β x⁴/4 + [a(a−3)/2] R.

Before a both anchored input vectors are zero and R=0. At any unweighted or inverse-zero row between a and b, the preceding inputs, including the current row, obey βx²=a βx, so the difference of the two mates gives (a−1)R=0 there.

Set p=x(x−a)(x−b). The three exact reads give

    T(β p)=β Jp + L R,       L=(a−1)(a/2−b).

The input is zero through the second weighted row b. Since Jp(b)=b³(2a−b)/12, L=0 would force a nonzero primitive to vanish at b. If R_b=0, then b=2a; TR at b would be zero by its cap. Its only possible earlier nonzero input is R_a, so this would kill the tap from a. The two mates at b then demand both b/2 and b/3 of its single diagonal, impossible. Thus L,R_a,R_b are all nonzero.

Now K_T(βp) belongs to R·P₁ and is zero through b by causality. The two nonzero R values at distinct a,b force its affine multiplier to vanish identically. At z the actual input βp first becomes nonzero. Its first-pivot commutator entry is −T_zz² (βp)_z, so T_zz=0. Consequently both βp and βxp have zero advances through z, including their own diagonal term. Their paid primitive errors are L R and R times an affine polynomial. At a,b,z this makes the three scalar columns Jp, xJp, J[xp] linearly dependent (divide the latter's error by L and by the three nonzero ordinary entries).

The exact rational determinant of these columns is

    a³ b³ z² (z−a)(a−b)(z−b) / 1440
       · [ z(a²+b²−4ab) + ab(a+b) ].

The prefactor is nonzero. The bracket is homogeneous of degree three and therefore must vanish also at the three unscaled literal inverse clocks. All seven eligible literal nonzero clocks are the six fixed proper D roots plus 1. The bracket is symmetric in a,b; this yields 105 distinct tests (60 all proper, 45 containing 1), covering all 210 orders. Unlike the earlier proper-only gate, the new exact replay includes both placements of 1: as z and as one of a,b. No assumption is made that the first raw nonzero d clock is itself a fixed node.

## 4. Exact characteristic-zero nonvanishing and replay

The script first checks the signed determinant universally as a rational polynomial in the three indeterminates, then independently constructs and integrates the cubic and takes the exact Fraction determinant in every finite assignment and in both first-two orders. It reconstructs D from L₇, checks D(1−x)=D(x), and checks that at each listed prime the 429 leading coefficient and primitive denominators are units and the six fixed roots reduce to six different roots, none 0 or 1. The product of the 105 bracket values modulo 1237, 1361, 202751 and 202987 is respectively 1040, 1342, 127942 and 197010, all nonzero.

This is a characteristic-zero certificate, not a conjectural lifting of a tableau. In the fixed splitting field of D, each root is integral at a place over each prime because D/429 is monic there; their reductions are distinct by the checked simple splitting and exhaust the six computed roots. The additional label 1 is unchanged. Equivalently the product over all 105 assignments is symmetric in the six roots, with nonzero residue. If any actual real assignment had zero bracket, that product would be zero with zero residue. The scaled coordinates and all unknown tableau coefficients are never reduced.

```sh
bash replay.sh
sha256sum -c SHA256SUMS
```

The packet pins only the published original seven-label/unmatched flag. The full physical proof is mathematical; no new Lean theorem or unrestricted stage bound is claimed.
