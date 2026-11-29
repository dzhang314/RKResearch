# DIRK14 width-19 M₄, invariant F₄: the core-free reverse forces the active-zero fourth head

Use the precise real terminal-one, C(2), full E₁₁ width-nineteen
[M₄ chart](../dirk14-m4-cubic-hiding/README.md), with f₄=2,f₅=4
and hence F₄=U_f, dim U_f=2. This result additionally assumes
**zero reverse invariant-core dimension k=0**, not zero forward
core. In this case only one of the two earlier
[head chronologies](../dirk14-m4-invariant-fourth-five-head/README.md)
can survive: first three distinct proper active, then active
zero, then a new proper **active** fifth. The actual active-zero
fourth physical diagonal is nonzero. This does not exclude that
remaining chronology, the k=1/2 branches, or the wider stage interval.

Write q for the genuine reverse head in the M₄ band, and
d=D₃ for the actual earlier error line. Here M₄=qP₂(y),
M₃⊂qP₁(y), so in forward clock variable d is either a
nonzero multiple of q or of (C−ρ)q for a real ρ.
Both alternatives are covered separately below.

## 1. Exact numerical C-orbits and the square probes

As in the f₄=3 packet, write
D₁₀=E₉+C E₉, D₁₁=D₁₀+C²E₉, D₁₂=D₁₁+C³E₉.
This is a numerical C-orbit notation, not a new identification
of genuine grades twelve or thirteen. At k=0 their annihilators
are qP₁, span(q), zero, respectively. Indeed this is the
intersection of the successive C-shifts of Ann(E₉)=qP₂
on at least seven supported q labels. These spaces have ranks
17,18,19, and their exact canonical direct decompositions are

    D₁₀=P₇(c)⊕U_f⊕wP₆(c),
    D₁₁=P₇(c)⊕U_f⊕wP₇(c),
    D₁₂=P₇(c)⊕U_f⊕wP₈(c).

As before use the genuine terminal relation
e_s=G(c)+u_s+w S(c), G=xD, deg S≤3,
and the numerical relation B(c)=(c−1)G(c)
in U_f+wP₄(c) to reduce the scalar polynomial modulo B.
Rank and separation make all those sums direct. In particular
at least nine distinct numerical labels carry some w entry.
The two genuine U_f masks are disjoint from w, as proved
in the previous packet. The canonical dimensions here
do not assume E₁₀ equals D₁₁ unless indicated.

Both w and Cw are genuine F₅. Thus w²,Cw²,C²w² are
genuine terminal-zero F₁₀. Every such vector that lies in D₁₀ has scalar component

    x(1−x)(A J₄(x)+B₀ J₅(x)),

where J_j is the monic orthogonal polynomial for x(1−x) dx.
Indeed that component vanishes at both endpoints and is killed
by the moments through degree 3; its quotient by x(1−x)
has degree≤5. The D₁₀ head/core columns come from at most
three clock advances of F₇ and are genuine F₁₀. We will
not infer grade-ten purity for D₁₁ head columns merely
because of their numerical membership in E₁₀.
The monic J₆ is D/429. Modulo D we have
xJ₄=J₅+J₄/2+(2/33)J₃ and
xJ₅≡J₅/2+(35/572)J₄.
These exact orthogonal polynomials and recurrence constants
are independently verified by the replay. Consequently
one paid comparison of consecutive grade-ten vectors in
D₁₀, using the canonical numerical C-extension D₁₁,
rules out the J₄ scalar coefficient of the earlier vector.

### If d is proportional to q

Here use Z=w². Both Z and CZ belong to D₁₀: they and their
next C-shifts annihilate q because q spans the actual M₃
and w²,Cw²,C²w²∈F₁₀. Thus each annihilates qP₁, exactly
the D₁₀ annihilator. They are terminal-zero F₁₀. Comparing
CZ in D₁₁ as above kills the J₄ coefficient of the first
scalar trace, leaving λ x(1−x)J₅. It also reduces the
earlier head polynomial T to degree at most five:
C of a degree-six T has degree seven, the scalar modulus
adjustment has head degree≤4, and CZ actually lies in D₁₀.

Now the true terminal identity times w gives w²S=−wG.
Substitute the representation of Z and reduce the scalar
λ x(1−x)J₅ S modulo B in canonical full D₁₂.
Every used head term has degree≤8 (T S has degree≤8
and G degree seven); the modulus adjustment adds head
degree at most six. Thus D divides λ J₅ S. As D and J₅
are coprime and 0≠S has degree≤3, λ=0. Nonzero S follows
from G of degree seven and at least nine w-support clocks.
Since w²=0 on U_f's support, its U_f part also vanishes.
Therefore

    w²=w P(c),    deg P≤5,   P≠0.

On all nonzero w entries we have w=P(c). The terminal
relation now gives G+S P=0 on at least nine numerical
labels, hence identically (degree≤8). In particular
P divides G up to its nonzero leading constant.

### If d is proportional to (C−ρ)q, nonconstant

Use Z=(C−ρ)w² and CZ, both genuine terminal-zero F₁₀.
For j=0,1,2, q·C^j Z=0 since the actual corresponding
w² square is in E₁₀ and is annihilated by d.
Thus both Z and CZ belong to D₁₀. Each has the
displayed eligible scalar trace. Compare CZ in D₁₁:
the first scalar trace of Z is λ x(1−x)J₅
(the J₄ coefficient is zero). The same comparison
bounds its head polynomial T by degree five:
C of the head w T initially has degree≤7,
the scalar modulus correction adds head degree≤4,
and CZ lies in D₁₀ of head degree≤6. Directness
in D₁₁ eliminates the degree-seven head coefficient.

Multiply the terminal representative by w. It gives
G(c)w+w² S(c)=0, since the two masks and terminal
entries of w are zero. Thus numerically

    Z·S(c)=−w (C−ρ)G(c).

On the left the head T S has degree≤8, and reducing
the scalar λ x(1−x)J₅ S modulo B adds a head of
degree at most six (the quotient by B has degree≤2
and the B-relation head degree is at most four).
The right is also head degree≤8. Compare in full
canonical D₁₂: D divides λ J₅ S. But D and J₅
are coprime (also independently exact checked)
and 0≠S has degree≤3, so λ=0. Here S=0
would make G vanish on at least nine w labels,
impossible. The U_f part of Z again vanishes
as w is zero on the masks. We have obtained

    (C−ρ)w²=w P(c),    deg P≤5,   P≠0,

and hence (c−ρ)w=P(c) at each nonzero w reading.
Multiplying the original terminal relation on w
support by c−ρ gives the polynomial identity
(x−ρ)G+S P=0 (degree≤8 and ≥9 supported labels).

If P did not divide G, it would be P=(x−ρ)P₀
with P₀ dividing G and deg P₀≤4. The divided
identity is G+S P₀=0. Also S(ρ)≠0: if ρ were
not a G root this is immediate; if it is a G
root, P not dividing the squarefree G makes
P₀(ρ)=0, whence S(ρ)≠0 by simplicity. Thus w=P₀(c)
on all head support, including ρ (on that label
use the genuine terminal identity and nonzero S).

This last everywhere quartic fit is impossible.
Use the literal original masked contrast θ=P₀(c)−w
cleared by the two F₄ indicators. It is supported
on clean nodes where w=0 and no U_f mask, all
on the fixed Lobatto set by the terminal identity.
There are at least three nonzero θ-active labels:
otherwise multiply θ by x times the at most two
nonzero factors, a real grade≤7 input with numerical
zero and nonzero model, impossible by the true
E₇=P₇(c)⊕F₇ separation. The three chronological
diagonal refunds and six-read one-leak gate now apply
unchanged (see Sections 3–4 of the f₄=3 packet).
Indeed xw∈F₅, C²w∈F₆, C³w∈F₇, so the
multipliers of degrees 1,2,3 have genuine grades
5,6,7 with model P₀ of degree≤4. Differences of
the highest three monic cubic masks still produce
only F₇ primitive errors, the same shared H₈ leakage.
Its fixed 150 nonzero determinants contradict P₀≠0.
We conclude that also in the affine-d alternative,
**P divides G**.

## 2. The finite omitted-root test eliminates the other head type

Let the compressed forward bank and the first four head states
be as in the nested five-head packet. At nonzero retained
clocks its w values are the actual above amplitudes; at its
unique normalized active-zero row the normalization does not
change x_i/w_i=0. For each first-four active state we therefore
have

    ρ_i P(x_i) = x_i                           (constant d/q),
    ρ_i P(x_i) = x_i(x_i−ρ)                    (affine d/q),

where ρ_i=x_i/w_i as before. Both identities continue
to hold at an active zero, since both sides are zero there.

If the fourth/fifth configuration is the unequal repeated
proper type, its true four-site contact gave the nonzero
moment fit B_j^(4)=λ t^(j+2)/(j+2) for j=0,…,5,
with t the repeated clock. If the fourth is active zero and
the fifth proper is dormant, we still have the same moment
fit. This assertion in the active-zero case does **not**
use a fourth diagonal refund: at the fifth its degree-five
anchor x∏first4(x−x_i) has nonzero pivot and its cubic
commutator has four earlier w-active roots, so its diagonal
is zero. Its row kills the three head inputs w,xw,x²w
and is therefore proportional to δ₄ on the earlier
head-scaled coordinates. The ordinary scalar primitives
through degree six give exactly the claimed fit, with
λ nonzero by the first test.

Since deg P≤5, each such moment fit gives
J[xP](t)=λ⁻¹ Σ_i ρ_i P(x_i)/V'_4(x_i)=0:
the sum is a highest divided difference of a polynomial
of degree one or two on four distinct nodes. In the
dormant case t is a genuine nonterminal clean root of D.
The fifth cannot be the terminal: later there is a fifth
distinct nonzero unmasked clock, because scalar order
thirteen cannot live on fewer and we have only four so
far (the masked classes' b pools are zero).
For the repeated proper type with both amplitudes nonzero,
the constant-fit branch already forbids unequal amplitudes.
In the affine-fit branch they can differ only at t=ρ.
At both active copies, different w with e_s=0 and u_s=0
gives G(t)+w_i S(t)=0; hence G(t)=0, and t≠0 makes it
an interior D root. A repeated dormant clock is clean
and likewise nonterminal. Thus t is an interior root in
all stated tests.

The exact replay rules out J[xP](t)=0 whenever
P is any nonzero constant times a divisor of G of degree≤5.
It includes even divisors vanishing at t and divisors
through 0. The split prime 1237 has six distinct
interior D residues 184,435,507,731,803,1054.
There are 6 × Σ_(j=0)^5 binom(7,j) = 720
ordered root/divisor choices, all nonzero,
with product 708 modulo 1237. The fixed linear
factors are integral at the prime, since 429 is a
unit, and their distinctness is preserved by the
unit discriminant. The primitive divides only
integers through 7. It tests a characteristic-zero
scalar polynomial identity, not reduced unknown
stage coefficients. Both cases are therefore impossible.

This proves the only surviving prefix in k=0 is
three distinct proper heads, one active zero, and
a fifth new proper **active** head. No overall
exclusion of this prefix is asserted.

## 3. The actual zero diagonal in that surviving prefix is nonzero

This supplement applies whenever that prefix occurs,
even without the fixed-factor derivation of this packet.
Use the normalized head bank on its five active states,
with fourth clock zero and fifth clock t≠0. Its fifth
diagonal is zero by the degree-five anchored pivot
through four earlier active labels. Let η be its
fourth diagonal. Write δ_m for the highest divided
difference on m labels, ρ_i=x_i/w_i, moments
M_j=δ₅(x^jρ) and B_j=δ₄(x^jρ). The vector ρ has zero
at the fourth clock zero. As before δ₅ N_normal
is κ₅ δ₄ on the first four; κ₅≠0 by Vandermonde
and the proper first readings. Put T=1/κ₅ so
B_j=T M_(j+1)/(j+2).

At the first four rows δ₄ N_normal has column-four
coefficient η/V'_4(0), since actual triangularity
gives that sole diagonal contribution. Its restriction
to the first three kills x (the fourth input clock
is zero) and on 1 is −η/V'_4(0) by the pure head
output in degree≤2. Hence on those three values
it equals k δ₃ − η/V'_4(0) times interpolatory
evaluation at 0 (degree at most two). This last
evaluation on x^jρ is −V'_4(0) B_j, by the literal
three-node Lagrange weights; δ₃ gives B_(j+1).
It follows, with no fourth-diagonal assumption, that

    ((j+2)k−1) B_(j+1) = −(j+2) η B_j,   j=0,…,3.

Compare it with the five-site recurrence as in the
other packet. The brackets now are

    [((j+2)k−1)t+(j+3−T)η] M_(j+2) =0.

Backward recurrence at t≠0 gives M₅≠0. If the bracket
slope kt+η is nonzero, vanishing at j=3 forces
M₂,M₃,M₄=0 and then M₁=M₀=0, contradicting the
five-node Vandermonde as before. Hence η=−kt
and (T−1)k=1. In particular η≠0. This is the
original physical diagonal at that first active
zero: clearing masks used a principal submatrix,
diagonal similarity did not alter it, and copying
later identical states into their first chronological
representative cannot change that earlier diagonal.

## Reproduce

    python3 -B replay.py
    lean -j1 ActiveZeroScalar.lean
    sha256sum -c SHA256SUMS

The replay checks the fixed Jacobi recurrence,
all 720 exact finite tests and the added zero
diagonal scalar identities. The stock Lean
module checks the latter identities only.
