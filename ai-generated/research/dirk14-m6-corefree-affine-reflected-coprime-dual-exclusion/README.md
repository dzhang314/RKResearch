# Original real DIRK14 M6: the affine reflected cell with both pole factors coprime to the fixed quintic is impossible

**Exact scope.** In a real ordinary order-14 DIRK on 19
physical stages, full E11 and its original M6 double gain
E7 to E8, suppose k=0,z=1 and d=q L_r with L_r=x−ρ
genuinely affine. Use the fixed quintic P and true f4=2,
f5=3 of the
[affine reflected reduction](../dirk14-m6-corefree-affine-reflected-fixed-quintic-reduction/README.md).
This packet excludes when P is coprime to **both** L_r
and the actual forward L_f of v=w L_f. L_f can be constant
or affine. Coincident forward and reflected inactive
numerical poles are **allowed**. If either factor has a
root of P, including actual overlap at a fixed proper
pole, this proof does not apply. Other M6 ranks and the
unrestricted real stage interval remain open.

## 1. The exact residue law and a paid extra E8 model

Let M=L_r L_f (degree one or two, scalar factors allowed).
The genuine grade-five R=P(c)−L_r(C)v−P(τ)H is clean-only,
with pointwise qR=0, supported on literal origin, first
proper clean a, and literal terminal. H is the actual
singleton mask, bH=qH=wH=0 pointwise. At every actual
head row q is live; all q-live rows are off zeros of M
by q L_r v=qP and coprimality. At every head w=P/M,
including coincident numeric clocks with a separate clean
or mask, and on any q-live clean P is zero.
There are 15 raw q-live rows, all at distinct labels:
the full clock trace is (1,H,w), and a regular head has
one nonzero w amplitude at its clock. Let K be the hull
of the m head labels, P_T the hull of t present P-root
cleans and P_U=P/P_T. Then m+t=15, these roots are
disjoint and are precisely the q-live labels.

The actual signed measure λ=q/M has nonzero pooled
support. Its true q and qw moment budgets kill M P11
and P P8, respectively. They span P13 by degree,
coprimality and dimensions 12,9 with intersection
of dimension 7. Therefore λ_r=η/(P_T K)'(r),
η!=0. This is a measured numerical law, not a
positive-weight claim.

At this gain E8 **is not** B8. Its annihilator is the
actual M5=q L_r P2, whereas Ann B8=q P3.
Define a numerical head vector Z by

    Z_i = w_i P(c_i)/L_r(c_i) on heads;    Z_i=0 on all other rows.

This is legitimate even when L_f and L_r are the same
inactive affine factor. It is in **actual E8** by its
genuine annihilator: (q L_r Z)_i=λ_i P(c_i)² on
q-live rows, including present P-root cleans on both
zero sides, so it kills the three q L_r P2 reads.
Moreover q Z=λ(P²/L_r)!=0: polynomial division gives
degree at most nine plus the nonzero remainder
P(ρ)²/L_r. The λ(1/L_r) read is nonzero, since otherwise
λ/L_r would kill L_r P13 and 1, hence all P14 on just
fifteen labels. Thus E8=B8⊕R Z. We have **not**
asserted Z∈F8.

The weighted actual bv belongs to M4=q L_r P1:
write bv=q L_r B(c), deg B<=1. At a present P-root
clean v=0 and L_r q!=0, so B=P_T B1. At a head,

    b Z = λ L_r B P ,

using v=w L_f; at every other row both sides are
zero (P=0 at a q-live clean). Thus even this extra
specific numerical vector pairs to zero with bP5:
the right polynomial degree bound is 1+1+5+5=12.
All other pure modeled columns in B8, namely H,w P5,
are genuinely in F8 and kill bP5. Consequently the
scalar component of every **true** F8 vector in the
E8 decomposition is orthogonal to P5, anchored at
the origin and in P7: it is a multiple of H8=L6+L7.
This pays the scalar clean leak without borrowing
v² as a surplus generator or assuming f5 saturation.

## 2. Genuine two-cut product, with a reflected factor only in the ratio

As before use T=J[xP], S_int(x)=∫_x^1(1−t)P(t)dt.
The true F=A(CR)∈E7 and normalized K_A(CR)∈F8
are zero on the whole strict prefix before the first
proper clean a, and the first physical diagonal is
δ_a=T(a)/(aP(a))!=0. Its literal square value gives
the nonzero scalar H8 term of the commutator.
Normalize by that term. Their actual strict-prefix
head polynomials, clearing the stated denominators,
are

    N = M T+P U4 = Ω A_*,
    J8 = L_r² L_f H8 + P L_r U5 + ζ P² = Ω C_*.

Here the E7 head cap is four, E8 is B8 plus Z, and Ω
is the hull of all earlier head labels. In the second
formula the ζ term is the genuine numerical model Z
after multiplication by L_r² L_f, not a true higher
stage operation. Thus deg A_*<=9−j, deg C_*<=11−j,
where j=deg Ω. Write K=ΩΛ; Λ is the hull of late
head labels, including any head physically later than
a but sharing its numerical clock.

The actual b/q ratio on each head is L_r² B_1/P_U.
Consequently the ordinary numerical deviation from
Lobatto is the residues of

    η L_r³ L_f B1 /(P K).

Indeed the law is true at each head by the λ residues
and the fact that the only potentially coincident
clean weights 0,a,1 are fixed. The difference from
the actual deviation is supported only at roots of P.
The displayed rational residues have zero moments
through thirteen by numerator degree <=5−t and
denominator degree 20−t. The actual deviation has
the same moments, so the difference vanishes.
Thus present/missing P-root reads are b_r−β_r^0 or
−β_r^0 respectively, without inventing receivers.

The genuine reverse grade-six weighted input b(1−C)R
has actual A^T output b S_int+q R5, deg R5<=5, by
the same E6 integration-by-parts argument and zero
literal terminal coordinate. It is a nonzero multiple
of the raw row at a because the literal origin row is
zero and the terminal coefficient is zero. Its vanishing
at all later head rows yields

    L_r² B1 S_int+P_U R5=Λ B_*,
    deg B_*<=j−5 .

At every root r of P, compensation gives

    (L_r² B1 S_int+P_U R5)(r)
        =−β_r^0 P'(r) K(r) S_int(r)/(η M(r)).

For a present clean this follows from the raw reverse
zero R5(r)=−b_r S_int(r)/q_r and the ordinary deviation;
for a missing clean from P_U(r)=0 and the missing
ordinary mass. All divisions here are guarded:
q_r!=0 on a present P-root clean and M coprime P.
Multiplying with N(r)=M(r)T(r) gives the **same**
fixed quartic product as before:

    η A_* B_*=F_a,    F_a(r)=−β_r^0 P'(r)T(r) S_int(r).

Both sides have degree at most four, and every displayed
value and the leading quartic coefficient are nonzero
by the verified fixed arithmetic. Thus 5<=j<=9,
deg A_*=9−j, deg B_*=j−5. The different E8 model
only changes the second read, giving

    C_*(r) T(r)=L_r(r) A_*(r) H8(r)     (P(r)=0).

## 3. Exclude five by the true unsaturated fifth

Since actual f5=3, F5=R H+v P1. For any Z_0 in P6,
the map from R_0∈P5 with R_0(0)=0, and J_0∈P1, by

    L_r R_0+P J_0=Z_0

is an isomorphism: both dimensions seven, and any kernel
would have R_0 a constant multiple of P by coprimality,
killed by the origin anchor. This works even if ρ=0.
If j=5 choose the separate Z_0 values Ω and xΩ,
and call their pairs (R_0,J_0),(R_1,J_1).
The corresponding actual grade-five columns are
R_i(c)+v J_i(c) with the mask corrected. They vanish
on the whole strict prefix before a (multiply head
values by L_r only where nonzero). At the same actual
nonzero clean diagonal, their genuine F7 commutator
forces R_i(a)=0 by the literal diagonal square.
Subtract the x-shift of the first polynomial equation
from the second. Then R_1−xR_0 is P times an affine;
the two anchors at 0,a force it zero. Since deg R_1<=5
this gives deg R_0<=4. At the five P-roots,

    R_0(r)=Ω(r)/L_r(r)=L_f(r)T(r)/A_*(r).

Here A_* is proportional to F_a. The degree-five
and degree-six coefficients of the seven-node anchored
interpolation of these samples must both vanish.
This is precisely the already verified fixed 2×2
determinant for a nonzero affine-or-constant L_f
in §4 of the
[seven-head chronology proof](../dirk14-m6-corefree-fixed-quintic-seven-head-chronology/README.md).
It contradicts j=5, without a sale of a true grade-five
w square or a Fubini primitive gate.

## 4. The true grade-six test excludes counts six, seven and eight

For each j=6,7,8 consider the independent map from
R0∈P6 with R0(0)=R0(a)=0, and D3∈P3, to

    M R0+P D3 ∈ P8.

Both spaces have dimension nine, and its kernel
would require R0=P times an affine, hence zero.
Set this polynomial equal to Ω of degree j. Thus the
actual grade-six column Xi=R0(c)+w D3(c)−R0(τ)H
vanishes on the entire strict prefix through a.
At all five P-roots R0(r)=T(r)/A_*(r), with the
0,a anchors. Its actual grade-seven A-image vanishes
on the earlier head rows and has model J R0 plus
head cap w P4. Clearing M gives degree <=9 and
divisibility by Ω, so the values A_*(r) J R0(r)/T(r)
must interpolate **one** polynomial of degree <=9−j.
This is true regardless of a common inactive pole
and uses no equality of E8 with its numerical B8.

For j=7 this is the exact fixed quadratic-factor
test of §3 of the
[constant-reflected endpoint](../dirk14-m6-corefree-constant-reflection-complete/README.md):
the primal binding there is not used, just its
monic factor field arithmetic for these five values.
For j=6 take a real root t of the linear B_* and
normalize F_a to monic F. The samples are generated
by B=x−t and A=F/(x−t); the interpolation coefficient
of degree four must be zero. For j=8 similarly take
t from the linear A_*, use A=x−t, B=F/(x−t), and
the degree-two coefficient must vanish. In both
cases the anchored R0 uses the five samples
T(r) B(r)/F(r), and the synthetic quotient expressions
are legitimate at F(t)=0. The new replay obtains each
coefficient as polynomial in t and verifies it is
coprime to F at every fixed omitted a; no division
by a variable t or moving stage is used.

## 5. Exclude nine by the paid grade-eight ratio

For j=9, A_* is constant, deg C_*<=2, so
(x−ρ)h modulo P must have degree <=2, where h
is the fixed interpolation of H8/T with leading
h4!=0. Its degree-four coefficient vanishes only
when ρ=h3/h4−P4. Substituting this fixed value,
the degree-three coefficient is nonzero by the
new exact test. This uses the E8 refund in §1,
which included even coincident inactive factors.
All cases are now excluded.

## Fixed-field replay

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The optional FLINT backend agrees with independent
Fraction specialization, modular Euclidean gcd and
quotient-column rank. At each of four split primes
the six reductions of D are distinct and each
possible omitted a is checked. The characteristic-zero
lifting is the same monic quotient argument in the
constant-reflected endpoint: roots of D/429 are
integral after inverting 429 and reduce to these six
distinct residues at any prime lying over the
tested prime; all needed fixed denominators and
leading coefficients of F_a,h are units. The
monic F quotient used for each coefficient gcd has
dimension four; multiplication surjective modulo
that place proves invertibility over the fixed
splitting field, so no actual algebraic or real
common root exists. The fixed ratio nonvanishing
also lifts directly by its checked nonzero residue.
No unknown tableau clock, factor parameter or
entry is reduced. This is exact mathematics and
arithmetic, not a native theorem about all RK.
