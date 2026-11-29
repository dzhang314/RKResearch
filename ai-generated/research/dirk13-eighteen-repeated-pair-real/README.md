# Exact ordinary real DIRK order thirteen in eighteen stages

This gives an 18-stage, ordinary lower-triangular Runge–Kutta
method with **exact classical rooted order 13**. Combined with the
[real seventeen-stage exclusion](../dirk13-real-eighteen-lower/README.md),
it gives minimum 18 over the reals. Its coefficients are real
algebraic, specified by nested radicals, a rigorously isolated
common root of two polynomial-radical equations, four univariate
real roots, and explicit finite linear solves. There are thirteen
nonzero physical weights at twelve distinct numerical labels.
The two physical rows at the repeated label have nonzero weights
and are not identical: the later forward row has nonzero own
diagonal and the earlier cannot tap that column. The sample has
signed weights and exterior stage clocks; no stability claim.

Run `python3 -B replay.py` with SymPy and python-flint, in the
repository layout with the existing eight-row old bank. `data.py`
checks exact identities in a quadratic number field. `replay.py`
certifies the common real box, all pivots, the true 18 rows and
all 20,299 independently enumerated rooted conditions through 13.
The all-tree **equality** proof is given below; it does not credit
any interval containing zero with proving an identity. A separate
strict normalized order-fourteen bush defect is

    14 bᵀc¹³ − 1 ∈ [−4.0556425749002704339·10⁻⁶ ± 3.72·10⁻²⁶].

## Reverse setup and exact first six rows

Use eight old forward rows with a degree-five decoder, followed
by ten new rows. In reverse chronology on the ten new rows write
`Y` for normalized reflected clock and `Ahat` for the deweighted
reverse operator. The literal first six reverse clocks are

    0, 1, r, 1, u, z;    r=7/5, u=14/11, z=−3/10.

The two copies of 1 receive equal physical output weights. Define
`g` to be `1/6` at the first copy and `−1/6` at the second, and zero
elsewhere. This makes `G=wg` a weighted, local, zero-pooled cubic
adjoint. Let `δ=−1/3`, `λ=3(r−1)(r−2)`. On the first six rows
use `h=(0,0,h_r,h_d,h_u,k)`, where

    h_r = r³/[36(r−1)],
    h_d = δ(r−1/2)/λ,
    h_u = u³(2r−1)(5ru−10r−3u²+5u)
          /[36(r−1)(4r²u+r²−13ru+r+4u)],
    22702080000 k² + 44209625600 k + 199463751=0.

Take the smaller root `k` in `(−1.9428601,−1.9428597)`.
Construct the literal low rows as in the prior base but at these
new parameters: the origin reverse row is zero, the first copy
diagonal is 1/2, and the `r` row has proper taps
`r³/[6(r−1)]` and `r/2−r²/[6(r−1)]`. At the second copy,
aggregate the two clock-1 taps to `1/2−δ/(r−1)` and the `r` tap
to `δ/[r(r−1)]`; the `Ahat g=g/2+h` read splits the pair.
The `r` and second-copy rows fix two affine polynomials `P,Q`:
subtract the lower primitive and `9g/5` from the degree-four
scalar read and divide by h for `P`; divide `Ahat h` by h for `Q`.
The `u` row uses its three distinct nonzero scalar power moments
and the `g` split; the `z` row uses four and the `g` split.
Each row's tap to the original reverse zero pays its row sum.
The exact six-row replay confirms these reads, including the
**affine** `Q` and the `u=−r(r+1)/(r²−4r+1)` timing, by polynomial
remainder modulo the defining quadratic.

The full nine target reads in these same coordinates are

    Ahat 1=Y,                       Ahat Y=Y²/2,
    Ahat Y²=Y³/3+g,                 Ahat Y³=Y⁴/4+3g/2+λh,
    Ahat Y⁴=Y⁵/5+9g/5+h P(Y),       Ahat Y⁵=Y⁶/6+2g+h C(Y),
    Ahat g=g/2+h,                   Ahat h=h Q(Y),
    Ahat(Yh)=h R(Y),

with `P,Q` affine and `C,R` cubic. The actual first six rows
determine the last two polynomials by interpolation at their
four nonzero h locations `r,1,u,z`. At reverse 0 and the first
copy these higher reads give exactly their stated scalar/g terms
and zero `Ahat(Yh)`. All nine reads are thus already paid in these
six rows. Their definitions in `data.py` contain only rational
arithmetic in the single selected quadratic coefficient field.

## Exact fifth proper clock and analytic sixth proper profile

Let `κ=−h_d/δ`, so `h+κg` has equal values at the two copies of 1.
Let `p` be the degree-four interpolant of `h+κg` on the first
five *distinct* scalar clocks (including zero), and `M` their
monic hull. Let `J` integrate from zero. On all regular rows with
`g=0`, scalar inputs of degree at most five will satisfy

    Ahat f = Jf + h 𝒯 f,
    𝒯(1)=𝒯(Y)=𝒯(Y²)=0,   𝒯(Y³)=λ,   𝒯(Y⁴)=P,   𝒯(Y⁵)=C.

At a proposed new proper clock `v` and amplitude `h_v`, let
`η=(h_v−p(v))/M(v)`. In its available prefix the vectors
`h+κg` and `Yh+κg` have polynomial representatives
`p+ηM` and `Yp+η v M`. This follows from repeated-site equality,
`Yg=g`, and reduction modulo `(Y−v)M`. After the seven scalar
and `g` reads, the remaining `h,Yh` reads are equivalent to

    Jp + η JM + h_v(𝒯p+η𝒯M−κ−Q) = 0,
    I + h_v A = 0,

at `v`, where
`I=J(Yp)−Y Jp`, `A=𝒯(Yp)−Y𝒯p+(Y−1)κ+YQ−R`.
The second equation subtracts `v` times the first from the
full `Yh` read. Choose `h_v=−I(v)/A(v)`. On clearing `M A²`
the remaining first equation gives exactly a nonzero constant
times

    Y⁴(Y−1)²(Y−r)²(Y−u)²(Y−z)² q5(Y)²,

where in the exact quadratic field

    q5(Y) = Y²+Y(639723378496 k/104129066587
                   +19331042761861/15619359988050)
              −589862855667/371889523525−100172076672 k/14875580941.

This polynomial equality is replayed, not inferred from approximate
small roots of a squared polynomial. Select the smaller radical
`v∈(1.21194078,1.21194079)`; its discriminant, `A(v)`, `M(v)`,
`h_v`, and the interpolation slope `η` are guarded.

For a candidate sixth distinct proper clock `w`, set
`P1=p+ηM`, `P2=Yp+η v M`, `M6=(Y−v)M`, and write its amplitude
as `h_w`. Then through this row the same two profiles have representatives

    h+κg = P1+θ M6,          Yh+κg=P2+(η+wθ)M6,
    θ=(h_w−P1(w))/M6(w).

For the degree-six scalar test `M6` the input lives in the available
second-tail row but its primitive value is not among the prescribed
degree-five scalar reads. The `h` read fixes it uniquely when `θ≠0`.
The remaining read is equivalent to

    (h_w−P1(w))(D+h_w E) − η M6 (JP1+h_w B0) = 0,

all evaluated at `w`, where

    D = JP2−Y JP1,
    E = 𝒯P2−Y𝒯P1+(Y−1)κ+YQ−R,
    B0 = 𝒯P1−κ−Q.

Indeed the two requirements, with `Z=Ahat M6`, are
`θ Z=−(JP1+h_w B0)` and `D+h_w E+η Z=0`.
Take the negative-square-root formula `(-b−√(b²−4ac))/(2a)`
for this literal quadratic in `h_w`. The strict discriminant
and leading coefficient guards are checked on the whole common
root box. The chosen physical amplitude is near `−0.25463170`.

## Common root, scalar weights and actual triangular rows

Write `X=sY=1−c` for scalar quadrature. Use the six distinct
proper reverse labels `Y=(1,r,u,z,v,w)` and their aggregate h
values `H=(h_d/2,h_r,h_u,k,h_v,h_w)`; the first is halved
because the live repeated pair weights are equal and the first
copy has h=0. Define `ℓ_i=Y_i/[H_i ∏_{j≠i}(Y_i−Y_j)]`.
For degree-five and degree-six Jacobi polynomials of weight `X(1−X)`
require simultaneously

    Σ_i ℓ_i Jacobi_j^(1,1)(2sY_i−1) = 0,       j=5,6.

The exact centers are the finite decimal strings `W0,S0` in
`replay.py`; approximately `w=−.08319798326950550` and
`s=−.07028681465553195`. The script encloses every coefficient,
radical and derivative by outward Arb balls on the rational closed
box of sup radius `10⁻⁷⁵` around those centers. For a fixed real
preconditioner `M`, obtained as rounded dyadic midpoints from an
inverse central Jacobian, it proves `||I−M Df||∞<1/2` everywhere
and `||M f(center)||∞<radius/2`. Thus the map `x↦x−M f(x)`
strictly maps the closed box into itself and is a contraction.
The first inequality makes `M` invertible, so its unique fixed
point solves both original equations. The true branch functions
are analytic on the box by the displayed strict denominator
and square-root guards. This gives exact existence, not merely
an enclosing near-zero. The isolated pair is real algebraic
by the real-closed-field transfer for these explicit polynomial-
radical equations, sign constraints and rational box.

Let `X_i=sY_i`, `L6=∏(X−X_i)` over the prescribed six points,
and `ℓ'_i=X_i/[H_i L6'(X_i)]=ℓ_i/s⁴`. The unique degree-at-most-four
polynomial `T4` solving the positive moment system

    ∫₀¹ X(1−X) T4(X) q(X)dX = Σ_i ℓ'_i q(X_i)       (q∈P4)

also solves it through degree six: the two extra Jacobi modes
have zero right sides and are orthogonal to T4. Its leading
coefficient `γ` is nonzero. The four real roots of T4 are
guarded by disjoint strict sign brackets contained in (0,1).
Use the first two as the final two distinct reverse `X` labels;
the last two give the old forward copy clocks `a,b` by reflection.
In addition to all those sites, the literal reverse terminal
has `X=0` and the true old origin has `X=1`. The degree-twelve
monic hull is

    Ω=X(X−1) L6 T4/γ.

Since the identity for `q=L6` gives `∫Ω=0`, the twelve cardinal
weights integrate degree twelve exactly by nodal division.
The cofactor integral `M_i=∫Ω(X)/(X−X_i)dX` is strictly nonzero
at each label; at a prescribed proper label the equation with
`q=L6/(X−X_i)` gives `M_i=−X_i/(γ H_i)`. At the other two
new proper labels define their h by the same `−X_i/(γ M_i)`.
Split the live weight and h values at the repeat exactly as
specified. If `B(c)=c(c−a)(c−b)` and `K8` is the hull of all eight
*distinct proper new* `X` clocks, the aggregate physical row
`H=wh` at those sites is exactly `1/[γ B(c_i) K8'(X_i)]`.
This follows directly from `Ω'(X_i)=−X_i B(c_i)K8'(X_i)`.
Thus `H` is zero at reverse terminal and annihilates `B P6`
by barycentric leading coefficient on eight distinct labels;
`G=wg` locally annihilates every scalar polynomial. No positivity
of the signed physical output weights is used.

The seventh reverse row uses its seven available taps against
`1,Y,…,Y⁵,g`, all of which have their required values and guarded
pivot. Its other two reads follow from the exact fifth-proper
factor and amplitude above. The eighth row uses the first eight
features adding h; the last read follows from the exact quadratic
and its guarded interpolation slope. The two remaining rows
use all nine available features adding `Yh`, over the first nine
physical reverse rows (including self at the ninth). These are
fixed invertible finite solves. Their other rows/taps are zero,
so the complete restored transpose is genuinely causal.

To see the physical placement, take `W_j=w(1−c)^j` on the ten
new rows. With the reverse permutation understood, set
`Nᵀ = s diag(w) Ahat diag(w)^(-1)` and let
`F=B²`, `σ=F'` in the original forward variable. Correct the
whole earliest **forward** new column of N by
`(F−Nσ)/σ_first`; the denominator is certified nonzero. This
remains lower triangular. The correction preserves every reverse
read. For `W0,…,W5`, scalar integration by parts pairs `Nσ` to
F because the true primitive defects

    D_j=NᵀW_j−W_(j+1)/(j+1)

annihilate `σ∈BP2`. Their target spaces are, in index order,
`0,0,span(G),span(G,H),span(G,H P1),span(G,H P3)`.
For `G,H,YH` the relation follows from their exact reverse target
spaces and `F∈BP3`, `σ∈BP2` with the H degree-six annihilation.
Thus the correction preserves the nine exact reads and enforces
`Nσ=F` on all ten actual coordinates.

## Rooted equality, including the full triple-chain payment

Use the [validated symbolic eight-row bank](../dirk13-two-free-copy-eight-bank/README.md)
at the guarded ratio `b/a` and scale `a`, with degree-five decoder
`D_old`. Let E evaluate a polynomial at the ten new forward clocks.
The complete literal tableau is defined, for every input vector v,
by the old rows and

    (Av)_new = E J(D_old v_old) + N Z(v),
    Z(v)=v_new−E D_old v_old.

The old three live outputs **literally** evaluate and integrate
this decoder at their copies, so scalar integration by parts is
valid on the full array including all three nonzero old weights.
The row sum is its designated true c, since both old decoder and
new evaluation are exact on constants. All upper entries vanish
by triangularity of N and the chronology of the old block. Before
the restore, the array need not satisfy the below purity claims.

In the original rooted normalization let `Φ(T)` be the stage
vector of a tree of size m, with ideal scalar polynomial
`(m/γ(T)) c^(m−1)`, where γ is the tree density. At roots of
size at most six, old decoding is exact through size five and
can miss only a multiple of σ at size six. By `Nσ=Jσ` the folded
rows integrate the latter case too. Hence all new rows and all
three live copies have exact scalar profiles through size seven;
for size seven its decoded excess belongs to evaluated `BP3`.
For sizes m up to ten, at most one child can have size ≥7. If none
does, the actual weighted scalar profiles are exact and the
excess is a polynomial in `B P_(m−4)`. Otherwise a heavy child
of size l contributes `c^k N Z_l` with `k=m−l−1`, plus a
polynomial of degree ≤m−1 vanishing at the three old copy clocks.
The latter assertion uses the literal evaluation AND integration
copy rows, and so also holds when the two physical new rows have
the same numeric c. In particular, writing `Z_m` for the span
of genuine size-m excesses, the actual inclusions are

    Z7  ⊂ BP3,
    Z8  ⊂ BP4 + N Z7,
    Z9  ⊂ BP5 + P1 N Z7 + N Z8,
    Z10 ⊂ BP6 + P2 N Z7 + P1 N Z8 + N Z9.

Here scalar polynomial multiplication of a physical vector is
coordinatewise, and in P-polynomial notation either reflected
or ordinary c gives the same degree bounds. Physical transposition
of the nine paid reads gives

    NᵀG ∈ span(G,H),
    NᵀH ∈ H P1,
    Nᵀ(YH) ∈ H P3.

Use the **affine**, not merely quadratic, bound on NᵀH. It is exactly
why no unpaid `Nᵀ(Y²H)` appears in the full triple chain:

* `G+H P3` kills `Z7` by the degree-six scalar budget.
* `G+H P1` kills `Z8`. On its `N Z7` piece transposition puts
  every test in `G+H P3`.
* `G+H` kills `Z9`. On `P1 N Z7`, clock multiples of G are
  proportional to G and those of H are in H P1. On `N Z8`,
  their transposes belong to `G+H P1`.
* `G` kills `Z10`. Any clock multiple of G is a scalar multiple
  of G, and every applicable transpose is in `G+H`, which
  already kills `Z7,Z8,Z9`. This includes its triple-A path.

Thus the displayed defect `D_j` kills every true excess needed
when `m+j+1≤13`: the only nontrivial high-grade targets are
`(j,m)=(5,7),(4,8),(3,9),(2,10)` and smaller sizes. For `m≤6`
the actual primitive is exact at every live coordinate, already
proved. Scalar integration by parts, on the full physical
weighted array, converts each `D_j·Z(Φ(T))=0` exactly to

    L_j(A Φ(T)) = L_(j+1)(Φ(T))/(j+1),
    L_j(v)=Σ b_i (1−c_i)^j v_i.

Finally induct on m for `L_j(Φ(T))` whenever `m+j≤13`. If no
child has size ≥7, the actual scalar integrand is a monomial of
degree ≤m−1+j and the scalar rule is exact. If there is one heavy
child, the other children give a scalar factor `c^k`; expand it
in `(1−c)` and apply the just-paid identity to each resulting
unary primitive of the heavy child. Each test has
`l+j+a+1≤m+j≤13`, and the smaller child's weighted output is
handled by induction. This is exactly the continuous scalar
integration by parts and produces the ideal integral. At j=0 it
covers every rooted condition through 13, not just linear trees.
The strict size-fourteen bush above proves exactness of the
order; it is a separate certificate from the root/closure proof.

[Coefficient field](FIELD.md): the physical tableau contains a degree-four
subfield; this does not constrain unrelated 18-stage constructions.
