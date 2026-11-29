# Genuine eighteen-stage repeated-pair real DIRK of exact order twelve

This is a literal-by-formula eighteen-stage ordinary DIRK, **not yet
an order-thirteen upper bound**. Its tenth new stage is an active
physical repeat, not a padded zero-weight row. Both repeat weights
are nonzero, and the later forward member has nonzero diagonal
while the earlier member cannot use its column. The true reflected
cubic adjoint is a zero-pooled contrast at the pair; its next
adjoint action releases a second, spread barycentric profile. The
scalar weights are exact through degree 12. A true size-thirteen
tree nevertheless fails by a strictly signed enclosure.

`replay.py` uses SymPy and python-flint. It checks the exact local
algebra by polynomial remainder, isolates every real root by
opposite signs, reconstructs all 324 physical entries, audits all
stage sums and the zero upper entries, and independently enumerates
all 7,813 order-through-twelve trees and 12,486 size-thirteen trees.
The all-tree **equality** argument is the structural proof below,
not the numerical fact that an enclosure contains zero.

## Six actual low reverse rows

In normalized reverse clock `Y=4(1−c)` use the first six physical
reverse sites

    0, 1, r, 1, u, z;   r=−4/5, u=4/121, z=−1/3.

Write `Ahat` for the deweighted reflected reverse operator. Its
genuine deweighted cubic profile is `g=0` except `g_1=1/6` at
the first physical site with clock 1 and `g_2=−1/6` at its
second copy. (These subscripts label the two copies.) The two
output weights are equal, so the weighted column `G=wg`
annihilates every scalar polynomial regardless of degree.
Set `δ=g_2−g_1`, `λ=3(r−1)(r−2)`. The independent spread
profile `h` is zero at the literal terminal and at the first
copy, and at the early rows has

    h_r=r³/[36(r−1)],    h_{1,second}=δ(r−1/2)/λ,
    h_u=u³(2r−1)(5ru−10r−3u²+5u)
        /[36(r−1)(4r²u+r²−13ru+r+4u)],
    10449677616192 h_z²−18802426320 h_z+7535125=0,
    0.00060249<h_z<0.00060250.

Use the nonzero smaller root in the displayed interval. The
first proper row has self-diagonal 1/2. At `r`, the two proper
incoming taps are `r³/[6(r−1)]` to clock 1 and `r/2−r²/[6(r−1)]`
to `r`. At the second clock 1, aggregate the two same-clock
scalar taps to `1/2−δ/(r−1)` and the `r` tap to `δ/[r(r−1)]`;
split the former by the actual `Ahat g=g/2+h` equation. Those
rows fix the affine polynomials `P,Q` from their `Y⁴` primitive
and `Ahat h` reads respectively, after subtraction of their
listed `g` contributions. At `u` use the three distinct proper
scalar power moments and the `g` split; at `z` use the first four
and the `g` split. The tap to reverse clock zero fixes each row
sum. With these literal taps the seven reads are exactly

    Ahat 1=Y,             Ahat Y=Y²/2,
    Ahat Y²=Y³/3+g,      Ahat Y³=Y⁴/4+3g/2+λ h,
    Ahat Y⁴=Y⁵/5+9g/5+h P(Y),
    Ahat g=g/2+h,         Ahat h=h Q(Y).

The replay checks all 42 entries of this read array in the
rational quotient by the displayed quadratic. For perspective,
the independent third proper-head compatibility at a still
moving `u` and `r` has numerator proportional to
`u³(r−u)(u−1)((r²−4r+1)u+r²+r)²`; the actual chosen `u=4/121`
pays its doubled root. That factorization is not needed for
verification of the frozen rows.

## Scalar attachment and four real reverse tails

Use `X=Y/4` in the scalar rule, and let `S` be the monic hull of
four distinct prescribed proper sites `X=(1,r,u,z)/4`. At the
first site use aggregate deweighted `h= h_{1,second}/2`; at the
others use the listed `h`. Put

    λ_i = X_i / [h_i S'(X_i)].

Let `T4∈P4` be the unique polynomial with
`∫₀¹ X(1−X) T4 q = Σ λ_i q(X_i)` for `q∈P4`. The moment matrix
`1/[(i+j+2)(i+j+3)]` is positive definite. Add `γ` times the
monic shifted Jacobi polynomial of degree six for weight `X(1−X)`,
with `γ=10^16`, to obtain `T6`. This changes none of the five
required moments. `T6` has six simple real roots inside (0,1) by
the certified brackets. Append its first four roots as the four
new reverse tails, scaled by four. Its last two give the old copy
clocks `a,b` by reflection `c=1−X`.

The full scalar monic hull is `Ω=X(X−1) S T6/γ`, of degree 12.
Its moment vanishes by the `q=S` identity, so the cardinal weights
are exact through degree twelve by nodal division. The cardinal
numerators `M_i=∫₀¹ Ω(X)/(X−X_i) dX` all have strict nonzero
signs. At the four specified sites, `M_i=−X_i/(γ h_i)` by the
`q=S/(X−X_i)` identities. On the four tail sites define the same
normalized profile `h_i=−X_i/(γ M_i)`; implement the repeated
clock by the two equal physical weights and the two specified h
values. Consequently the physical `H=wh`, zero at the literal
terminal, has aggregate proper-site value
`1/[γ B(c_i) D'(X_i)]`, where `D` is the monic hull of the
eight proper distinct new X sites and `B(c)=c(c−a)(c−b)`.
The active proper labels avoid the old copy clocks. The usual
leading-coefficient identity gives `H⊥B P6`, including all sign
choices without positivity of the cardinal weights.

At the four new reverse tails solve the seven displayed reads
using just the first seven independent features `1,Y,…,Y⁴,g,h`
on the first seven physical sites. The 7×7 pivot is certified
nonsingular. At the seventh physical site this includes its own
self tap, hence is causal; every later row can use the same
seven inputs. This finishes the complete weighted reverse block.

## Literal Hermite restore and exact rooted proof

Use the [exact eight-row old bank](../dirk13-two-free-copy-eight-bank/README.md)
at ratio `b/a` and scale `a`. Its denominators are certified
away from zero. Let `N` be the deweighted reverse block pulled
back by the real weights and reversed into forward chronology;
these operations implement the physical transpose and factor `1/4`.
Set `F=B²`, `σ=F'` and correct exactly one whole column of `N`:
add `(F−Nσ)/σ_first` to the earliest **forward** new column.
The checked `σ_first` is nonzero. This remains lower triangular.
The restore preserves all seven reads: `F−Nσ` pairs to zero
with `w Y^j` for `j=0,…,4` by exact scalar integration by parts
and the displayed reverse defects. It also pairs to zero with
`G,H` by their exact adjoints and the `B P6` annihilation.
Equivalently `H` and its needed scalar multiples kill both
`F∈BP3` and `σ∈BP2`, and `G` kills every scalar polynomial.
All of these are exact, not interval-zero inferences.

With `D_old` the degree-five decoder and `E` evaluation on new
sites, set the complete lower block by

    (A v)_new = E J(D_old v_old) + N(v_new−E D_old v_old),

where `J` integrates from zero. The old three outputs evaluate
and integrate the decoder literally, including their nonzero
weights. The exact Hermite restore `Nσ=F` repairs the only
size-six derivative-mode decoding deficiency of the old bank.
Thus all weighted stages have exact ordinary scalar stage
profiles on rooted inputs through size seven. Their actual
excess `Z(v)=v_new−E D_old v_old` in size seven spans `B P3`.
For sizes eight and nine the section on rooted equality of the
[eight-plus-nine proof](../dirk13-eight-plus-nine-real12/README.md)
gives respectively

    Z_8 ⊂ B P4 + N(B P3),
    Z_9 ⊂ B P5 + P1 N(B P3) + N(Z_8).

These inclusions use the same literal forward identity and the
same old bank, with no assumption of distinct *physical* sites
in the new block. They hold for the repeated pair.

For the weighted reflected primitive defect of index `j`, the
same scalar integration by parts moves it to `D_j·Z`; here
`D0=D1=0`, `D2∈span(G)`, `D3∈span(G,H)`, and
`D4∈span(G,H,YH)`. The actual `NᵀG∈span(G,H)`,
`NᵀH∈span(H,YH)`, and `Y G` is a scalar multiple of `G`.
Therefore D4 kills B P3, D3 kills Z_8, and D2 kills Z_9.
All lower grades use the exact scalar profiles and lower
budgets. The one-heavy-child weighted induction of that proof
now integrates every rooted output through order twelve;
at most one child of the relevant size can occur at this
budget. The first strict next-order replay failure is
`91 bᵀ[c⁵ A(c⁶)]−1` near `7.53485668279936·10⁻⁵`. Thus the
method has exact order **twelve**, although its degree-twelve
bush moment already agrees with order thirteen.
