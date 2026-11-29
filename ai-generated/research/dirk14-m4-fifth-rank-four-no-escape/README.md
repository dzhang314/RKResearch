# DIRK14 width-19 M₄: at f₅=4 the entire forward F₄ is invariant

Continue the precise real C(2), terminal-one, full E₁₁ width-nineteen
[M₄ chart](../dirk14-m4-cubic-hiding/README.md), now with the established
f₄=2 and 1≤dim U_f≤2 from the [grade-four](../dirk14-m4-forces-quartic-rank-two/README.md)
and [three-core](../dirk14-m4-forward-core-at-most-two/README.md) packets.
Here U_f is the maximal forward C-invariant subspace of F₆.
Assume f₅=4. We prove F₄⊂U_f, hence U_f=F₄ of dimension two.
The f₅=3 cases and this invariant F₄ case remain. No integer stage
bound improvement is asserted.

We adapt the verified six-read one-leak gate to a **quotient** whose
pure core is known at grade five, not necessarily at grade four or
an algebra. This uses the true grade-nine leakage only on a two- or
three-term projected product chain, not a description of all E₁₀.

## 1. Canonical strips and the grade-nine local refund

Let z=dim U_f. The same forward band and backward comparison
as in the grade-four packet, which use only F₆,F₇ and the true
weighted reverse M₄,M₅ flags, give

    F₄ ⊂ U_f+wP_(2−z),            F₅ = U_f⊕wP_(3−z),
    F₆ = U_f⊕wP_(4−z),           F₇ = U_f⊕wP_(5−z).

The equality at F₅ holds here by its rank four, without any
invariance assumption on F₄. Choose w orthogonal to U_f in
each numerical clock fibre. The same canonical strips are

    E₈ = P₇(c) ⊕ U_f ⊕ wP_(6−z),
    E₉ = P₇(c) ⊕ U_f ⊕ wP_(7−z),
    D₁₀ := E₉+C E₉ = P₇(c) ⊕ U_f ⊕ wP_(8−z).

These dimension calculations did not require z=1,2 at the
previous contradiction; reproduce them by the exact E₇
dimension and E₈ terminal-zero orthogonality, then compare
the M₅ and M₄ annihilator intersections. The rank of D₁₀
is 17, while actual E₁₀ has rank 18. Comparing on D₁₀
therefore never compares anything in the unknown extra mode.
Write e_s=G(c)+u_s+w S(c) with G=xD the degree-seven
fixed terminal cardinal. In the strip, multiplying the
scalar part by x reduces modulo B=(x−1)G since the numerical
B(c) is in U_f+wP_(6−z). This polynomial reduction is
legitimate for degree at most eight in D₁₀.

The scalar part of any terminal-zero F₉ vector is a
single multiple of T=H₉−H₈=L₅−L₇. Equivalently, T is x(1−x)
times a nonzero degree-five polynomial J₅ orthogonal
to all degrees through four for x(1−x) dx. For any
nonzero affine polynomial L, B does not divide LT.
For if deg L≤0 this follows by degree, and otherwise
D would be proportional to L J₅. Pairing with x⁴
for x(1−x) dx gives a nonzero leading slope times
the nonzero moment of x⁵ against J₅, contradiction
to D orthogonal through degree five. That moment
is nonzero by the norm of J₅, as x⁵ is a nonzero leading
multiple of J₅ plus a lower-degree polynomial.

Two useful genuine consequences:

* If a terminal-zero F₉ vector is supported at a single
  clock t, its scalar component is zero. Compare
  (C−t) of it in D₁₀, reduce its scalar part modulo B,
  and apply the preceding nondivisibility.
* If p,p'=Cp both belong to terminal-zero F₉, their
  scalar components λT,λ'T must both vanish. Compare
  C p=p' in D₁₀: (λx−λ')T is zero modulo B, so
  λ=λ'=0.

Both comparisons use the direct sum in D₁₀ and the
true forward clock, not an arbitrary comparison in E₁₀.

## 2. An escaping genuine v∈F₄ is fixed by a scalar polynomial on w

Suppose v∈F₄ lies outside U_f. For each local u∈U_f the
product uv is true terminal-zero F₉, since U_f⊂F₅. By
the first refund it has no scalar component. Its head
polynomial has degree ≤7−z and would need to vanish at
all the other ≥8−z supported w labels (D₁₀ implies
at least 9−z). Thus uv∈U_f. This shows diag(v) preserves
U_f, so jointly decompose U_f by (c,v)-blocks. It also
implies diag(v)w is orthogonal to U_f, by symmetry of the
diagonal, and likewise for its clock multiples.

The products v C^j w, 0≤j≤3−z, are all genuine
terminal-zero F₉ because those w powers are in F₅.
Every successive pair differs by C, so the second refund
kills scalar leakage throughout. Each therefore has a
head polynomial of degree ≤7−z and no U_f component
(they are orthogonal to U_f and the head is too).
On at least 9−z supported w labels, comparing
successive shifts lowers its degree by 3−z; at
each step the difference has degree ≤8−z.
Thus there is a single polynomial P of degree ≤4
with v_i=P(c_i) at every nonzero w coordinate.
Moreover P is nonzero: if v vanished on w support,
the representation v=u+w R with deg R≤2−z and
w orthogonal to U_f would imply 0=〈C^j w,v〉
for all j. Take the linear combination R to get
0=〈wR,v〉=‖wR‖², so v∈U_f, contradiction.

## 3. Causal joint projection produces genuine three clean debuts

Use earliest chronological pivots to quotient by U_f
within each joint (c,v)-block; write π,E,Q=I−Eπ,
N=πAE, β=π1, W=πw, and x for the retained clock.
The quotient commutes with both diagonals.
In particular π(v⊙w)=v_ret⊙W=P(x)W. Thus the
projected contrast

    θ=π(P(c)−v)=β(P(x)−v_ret)

is zero on every W-active physical row. On a
W-zero row its value is β P: indeed πv=π(wR)=W R,
since v∈U_f+wP_(2−z). All scalar moments still factor
through π because b annihilates U_f, but the following
stronger low-grade separation supplies three debuts even
without considering projected weights.

There must be at least three distinct nonzero labels in
the physical support of θ. Otherwise let M=x times the
factors of the at most two nonzero labels. The actual
M(C)(P(c)−v) has grade at most seven and nonzero scalar
model MP, but its projection is zero, so numerically it
belongs to U_f⊂F₇. This contradicts true grade-seven
separation: E₇=P₇(c)⊕F₇ has rank 14 with 8 independent
scalar evaluations, hence no zero numerical pair can
carry a nonzero model through grade seven. The argument
therefore needs no factorization of P and no separate
count of the head labels beyond the already paid rank.

At a θ-active retained row we have W=0 and β≠0. From
πe_s=β G+W S its clock is a Lobatto label. A clean active
clock 1 is the literal terminal only (e_s is unchanged
by the projection since U_f vanishes at that endpoint).
Consequently among the first three different nonzero
θ-active clocks a,b,t in literal retained chronology,
a and b are two different roots of D and t is another
root or 1. For the exact six-read census this is precisely
the same grid as in the f₄=3 packet.

## 4. Preserve one actual leak through all three primitive comparisons

For a polynomial multiplier M, project the genuine
input M(C)(P(c)−v), of grade ≤4+deg M. Its primitive is
modeled by β J(MP) plus true projected pure errors
and the correction −π A Q. Its commutator is the
projection of the true F_(6+deg M) commutator
plus correction in π F₇. Indeed Q takes values in U_f
of actual grade five; the one-/two-advance correction
spaces are πF₆ and πF₇, both head-only at clean rows.
One can therefore refund the projected diagonal at
a using xθ through grade seven. At b use x(x−a)θ
through grade eight and its genuine earlier zero at a
to kill H₈ leakage, since β(a)H₈(a)≠0. At t use
x(x−a)(x−b)θ through grade nine and its two
earlier zeros at a,b to kill both leakage
coefficients. The two-node scalar matrix is the
already verified H₈,H₉ matrix with each row
multiplied by the nonzero local β, so its rank is unchanged.
These are all actual first-nonzero-pivot calculations
in the lower triangular quotient; no assertion of its
RK order is made.

For the highest three primitive inputs, the monic cubic
multipliers x³, x²(x−a), x(x−a)(x−b) differ by polynomials
of degree≤2, so their primitive differences cost only
F₇ and have no leakage. Their scalar errors share one
H₈ coefficient λ. At each chosen pivot the true
numerical advance is zero, since the preceding inputs
vanish and the diagonal is zero. Cancel only that
pivot's nonzero β. This gives the same six equations

    J[xP](a)=0,                     J[x²P](a)=0,
    J[x³P](a)+λH₈(a)=0,             J[x(x−a)P](b)=0,
    J[x²(x−a)P](b)+λH₈(b)=0,        J[x(x−a)(x−b)P](t)+λH₈(t)=0

as the independently checked f₄=3 grade-8/9 leakage gate.
Its 150 nonzero characteristic-zero determinants
(using the explicit split-prime 1361 product 941)
force P=0, a contradiction.

Therefore F₄⊂U_f. Since f₄=2 and z≤2, we have U_f=F₄
and z=2 whenever f₅=4 in this chart. In particular
F₄ is actually C-invariant. No claim is made that
F₅ is invariant or that its head w is already grade four.

## Reproduce

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The new replay checks the exact grade-nine leakage coefficient
and fixed weighted nondivisibility guard, then the bound recipe
identities. The earlier stock Lean H₈/H₉ scalar gate and 150
exact determinant checks are in the linked grade-four packet.
