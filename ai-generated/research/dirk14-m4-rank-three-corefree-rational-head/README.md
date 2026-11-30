# DIRK14 width-19 M₄, f₅=3: a fixed quintic head numerator in the core-free z=1 branch

This is a necessary residual classification, not a whole
branch exclusion. Use the real width-19 order-14 ordinary
DIRK C(2), terminal-one, full-E₁₁ M₄ chart, with
f₄=2,f₅=3, dim U_f=z=1 and reverse dim U=k=0.
The head profile can have a single pole, but its common
numerator is a fixed quintic divisor of D. We also
identify the exceptional pole clock and its reverse
marker, and a compulsory actual clean proper diagonal.

## 1. The true square and its polynomial terminal identity

By the
[cubic-line ingress](../dirk14-m4-rank-three-fifth-ingress/README.md),
h is supported at one proper clock. Its nonzero amplitude
class indicators are genuine F₆; since U_f is one-dimensional,
h is a nonzero multiple of a single literal mask.
The chosen forward head w is orthogonal to it.

In fact h w=0. The actual product is localized at the
h clock and is genuine terminal-zero F₉. Its potential
scalar trace in canonical E₉ is a multiple of
T=L₅−L₇ (shifted Legendre), a nonzero constant times
x(1−x)J₅. Multiplying the local vector by c−t_h gives
zero. Compare in D₁₀, where multiplication of the
scalar band is reduced modulo B=(x−1)G, with the
head correction from the true terminal identity.
If the scalar coefficient is nonzero, B must divide
(x−t_h) T, impossible by the six simple roots of D,
coprime to J₅. Then comparison of the remaining
localized head polynomial against the other w
labels kills it as well, since r_w≥10 and its
degree is at most six. Thus h w∈U_f, and by
orthogonality to the actual multiplicative mask
it is zero. This uses the same scalar refund as
the earlier grade-nine local comparison, not
the assumption of zero q pools.

The genuine F₄ vector Ah modulo the h line is
nonzero, by the cubic-line ingress. Remove its
h component to obtain the grade-four v=wL(c),
where deg L≤1 by the actual backward F₄ cap at
z=1. Its actual square v² is genuine terminal-zero
F₈. The canonical E₈ scalar line H₈ has nonzero
terminal value, so the scalar part is zero.
The h mask also has zero v, hence the core part
is zero. We obtain

    v²=w P(c),     deg P≤5, P≠0.

Thus L²(c)w=P(c) on every head-active entry.
Multiply this with the true terminal identity
e_s=G(c)+u_s+w S(c), with G=xD, deg S≤4.
On w support the core and terminal terms are zero.
Hence L²G+SP vanishes on at least ten distinct
w labels (the k=0 canonical D₁₂ head rank at z=1).
Its degree is at most nine. We have the exact
polynomial identity

    L² G + S P = 0.

No active entry was divided by L at a possible pole.

## 2. The three surviving rational shapes

An everywhere polynomial fit v=R(c) on w support
with deg R≤4 is impossible. Indeed subtract the
literal h-mask value from R(c)−v to make a
contrast supported just on clean rows (unmasked,
w=0), whose clocks are the fixed Lobatto set by
the actual terminal identity. The contrast has a
true grade-four representative and model R. Its
degree-one, -two and -three clock multipliers have
actual grades ≤5,6,7, respectively, because v is
genuine F₄. At least three distinct nonzero clean
active labels occur: otherwise multiply by x and
the factors of the at most two other nonzero
labels, obtaining a numerical zero of grade≤7
with nonzero model, against E₇ separation.
The exact three-refund six-read determinant
in the
[canonical clean gate](../dirk14-m4-forces-quartic-rank-two/README.md)
therefore applies unchanged (including its one
grade-eight scalar line). This contradiction
uses the grades of v, not a false grade-four
assumption on w.

If L is constant, normalize it to one by a
nonzero common change of head scales. Then
v=w=P on head support, P divides G, and the
quartic gate forces deg P=5. Here deg S=2.

If L is nonconstant, normalize L=x−ρ. The
identity forces deg P=5 and deg S=4 because
deg L²G=9. If L does not divide P, the
two powers L² must lie in S, and P divides G.
There is no head-active row at ρ in this case:
L²w=P there would contradict P(ρ)≠0. On head
support v=P/L and w=P/L².

If L² divides P, write P=L² P₀. Then
v=L P₀ everywhere on head support, including
at ρ because both sides vanish there. This
is an everywhere quartic, so is impossible.
The remaining multiplicity is exactly one:
P=L P₀, with deg P₀=4 and P₀(ρ)≠0.
Necessarily S(ρ)=0, then write S=L S₀ and
cancel to give G+S₀ P₀=0. Unless some w-active
row has clock ρ, the everywhere quartic
v=P₀ applies. At such a row v=0 and w≠0;
the terminal identity requires G(ρ)=0.
Consequently S₀(ρ)=0, and S has a double
root at ρ. We have P₀ dividing squarefree G,
and the full quintic P=L P₀ also divides G
because ρ is a G root not in P₀. This is the
single genuine exceptional clock. Off it
v=P₀ on head support. These statements do
not claim identical amplitudes at the pole.

## 3. A compulsory clean clock and exclusion of the zero factor

All three types have the same true grade-five
contrast: P(c)−L(c)v, with its actual value on
the h mask subtracted by the genuine indicator.
Call it θ. It has model P, is supported only
at clean rows, and agrees with P there. This
holds even at a possible w-active pole since
L v=L²w=P at those entries. A clean clock is
in Λ={0,1}∪roots D.

If P(0)=0, then θ is anchored at zero.
Its terminal value P(1) is nonzero because
P divides G. There must be an actual proper
nonterminal clean θ-active row: otherwise
θ would be a nonzero multiple of e_s in E₅,
contrary to e_s∉E₆. At the first such row the
true commutator on θ has grade at most seven
and no value there, since F₇ vanishes on
unmasked w-zero rows. Its first nonzero pivot
there gives zero diagonal. The primitive
of xθ has grade-seven error, also zero on
that clean row; causality and that diagonal
therefore force J[xP](a)=0 at its interior
D root a. The previous 720 fixed divisor
tests in the
[head contact packet](../dirk14-m4-invariant-fourth-corefree-active-zero/README.md)
include every such nonzero quintic divisor of G,
and rule this out. Thus P(0)≠0.

Accordingly P is a nonzero constant times
D/(x−a_*) for one interior root a_* of D,
and θ is supported only at clean 0,a_*,1.
The clean a_* must actually occur: if it
did not, xθ would be a nonzero multiple of
e_s in E₆. Each clean clock class is unique
at k=0 by the full local E₉ trace, and the
q row is zero on the h mask (true q h=0).
The three actual contrasts θ,Cθ,C²θ lie
in E₇, so a three-point Vandermonde at
0,a_*,1 makes q zero at all three clean
coordinates. In particular the origin
and this a_* indicator also belong E₇
since M₆=qP₄ is their annihilator flag.

At the actual proper clean a_* row, xθ
has its first nonzero input there. Its
primitive is exact on that row up to
the zero true F₇ head, so the diagonal is

    a_{ii}= J[xP](a_*)/[a_* P(a_*)] ≠ 0.

Both numerator and denominator are checked
in the standalone rational replay; this
value is independent of nonzero P scaling.
The h-line projected third proper row has
zero diagonal by the exact third gate, so
this compulsory a_* clean representative
cannot be any of its first three proper
reads (the first two already have nonzero
head). The quotient is a deletion of the
true single mask for these linear reads
and does not change the first
representative diagonal at an unmasked
row. In fact this is also the earliest proper
clean row (not just the first θ-active clean).
The literal terminal column satisfies A e_s=0
by triangularity and the first reflected mate
with b_s≠0. Thus A e_(a_*) is the genuine
A(xθ) divided by a_*P(a_*). Its value on
every other proper clean row of clock r is
J[xP](r)/[a_*P(a_*)], since all those
F₇ errors vanish there. The 36 fixed split
checks (six choices of omitted a_* and six
possible r) are nonzero. Causality of the
actual A e_(a_*) therefore forbids any
earlier proper clean row.

Also (1−c)(c−a_*)θ is supported just at
the literal first row, and its genuine
normalized scalar model is (1−x)D.
Thus the literal first ordinary weight
is exactly 1/56. These endpoint reads
do not assume that any dirty clock is
ordered numerically.

## 4. The exceptional pole must be a root of the actual reverse mark

In the exactly-one-factor case the forced
P(0)≠0 makes ρ proper, hence a fixed
interior D root. Now clear the h mask from
the lower contrast P₀(c)−v, call it θ₀.
It has true grade four and is supported
on clean Lobatto labels and the exceptional
unmasked label ρ, where it is constant
P₀(ρ)≠0. There are at most four distinct
supported labels, since P₀ is a degree-four
divisor of G. Multiplying by the at most
three other supported factors gives a
vector supported at ρ of grade ≤7, with
a constant nonzero value on its unmasked
entries. Thus the local q pool at ρ is
zero (q kills the true grade and the
h mask there).

The local q w pool at ρ, in contrast, cannot
vanish. First, q_i≠0 wherever w_i≠0 at k=0:
bw∈M₆=qP₄ would give b_i=0 if q_i=0,
and e_i would be in Ann(M₇⁰)=E₆+span(e_s).
The usual x(1−x) Gram and b_i=0 force
e_i∈F₆, hence into U_f by its localization,
contrary to w_i≠0 and w⊥U_f. Second, if
both local q and q w sums were zero, the
localized q row would kill the whole
local E₉ trace (unit, w, h mask), and by
C-invariance belong U=0. This would
contradict the active q coordinate.

The actual θ₀ w has genuine grade ten
and zero model, since w is pure grade six.
It is supported only at the exceptional
ρ, where θ₀=P₀(ρ). Write d=q A₁(c), with
A₁ a nonzero polynomial of degree≤1 by
the real k=0 reverse cap. Since d kills
E₁₀, the actual θ₀ w pairing forces
A₁(ρ)=0. Thus the reverse mark is
necessarily proportional to (c−ρ)q.
This conclusion is about the actual
reverse mark, not merely its numerical
support moments.

## 5. Extra head count in the constant-L pocket

Here S has degree two. Reduce powers of c
mod B=(x−1)G by the true terminal relation.
For scalar degree m≥8, the quotient
degree m−8 gives head degree at most
m−5 after the correction w (x−1)S.
Thus q=Ann(D₁₁) kills scalar powers
through degree thirteen, since the
z=1 D₁₁ head cap is degree eight.
The q pool is nonzero by the earlier
core-free count, so at least fifteen
distinct q pooled labels are nonzero.

Also bw∈M₄=qP₂ here because w is now
genuine F₄. If r_w≤12, the at least
three nonzero pooled q labels outside
w support force its quadratic multiplier
zero. Then b vanishes on w-active rows
and the h mask, so the true ordinary
rule is the fixed positive eight-point
Lobatto rule on eight clean classes.
The actual width 19 and the one
h-mask row leave at most ten active
head labels, while D₁₂ requires at
least ten. Thus in this constant-L
pocket r_w=10 or r_w≥13; the
intermediate 11 and 12 are impossible.
Neither surviving head count is
excluded by this packet.

    python3 -B replay.py
    lean -j1 PoleSquareScalar.lean
    sha256sum -c SHA256SUMS

The standalone Python checks all fixed
diagonal numerator and denominator guards
over Q and at the two split places. Stock
Lean checks the cleared terminal algebra.
The rational profile classification and
true grade arguments are mathematical.
