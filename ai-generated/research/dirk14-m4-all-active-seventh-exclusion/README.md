# DIRK14 width-19 M₄ invariant F₄: no fresh active fifth after active origin

Use the real order-14 ordinary DIRK width-19 C(2), terminal-one,
full-E₁₁ M₄ chart with f₄=2, f₅=4. This packet excludes the
active-origin fourth followed by a fresh proper active fifth,
for **every** reverse-core dimension k≤2. It makes no
assumption on the reverse marker, or on ordinary weight signs.
Here origin in the heading refers to clock zero with nonzero
head, not the actual dormant first stage.

Together with the
[Gaussian dormant-fifth exclusion](../dirk14-m4-dormant-fifth-gaussian-exclusion/README.md),
the [repeated-fifth seventh exclusion](../dirk14-m4-repeated-fifth-seventh-exclusion/README.md),
and the [early triple argument at k=2](../dirk14-m4-two-axis-early-triple-exclusion/README.md),
this closes the f₅=4 portion of this M₄ chart. At k=0 the local
E₉ trace forbids a third amplitude; at k=1 and d∈U the
genuine square does, and at k=1 and d∉U the
[visible marker exclusion](../dirk14-m4-one-reverse-axis-visible-head-exclusion/README.md)
was already proved separately. This does **not** settle f₅=3,
another surplus or the unrestricted width-19 question.

## 1. The actual linear bank and the normalized first five

The two F₄ indicator classes have been removed and the
retained complementary states are as in the
[paid invariant-mask bank](../dirk14-m4-invariant-fourth-five-head/README.md).
The first five head-active rows have clocks a,b,c,0,t,
where the four proper values are distinct and nonzero.
The fifth diagonal is zero, by the degree-five
commutator and the four initial head readings. This
proof takes place in the exact compressed linear bank,
not in a claimed compressed order-14 tableau. In
particular these rows need not be consecutive raw
physical rows if k>0.

Normalize clocks and matrix by t, which can have either
sign. Use the exact scalar derivation in the
[first-five packet](../dirk14-m4-corefree-first-five-exclusion/README.md):
its two zero-prefix reads use only the stated active
initial geometry and primitive error caps. The normalized
four proper clocks are roots of C₄=(x−1)C₃, where

    C₃=x³−U x²+V x−Z,
    J₀=L+1, K₀=3L+5, M₀=4L+5, H₀=2L+5,
    U=12L/(5J₀), V=36L²/(5J₀M₀), Z=24L³/(5J₀K₀M₀),
    l=(L+5)/6, k₀=−L/30, m=−L/15.

Use J for the left primitive and Q=J[x C₃]/x, a
polynomial of degree four. After one common nonzero
head rescaling, the true w at those four proper
positions is Q. In particular Q is invertible modulo
C₄: it is nonzero at all the four distinct roots.
The appearance of x in this polynomial description
does not prescribe the head amplitude at active zero.

Previously established pivots are L,J₀,K₀,M₀ nonzero.
The real cubic discriminant in the
[affine sixth proof](../dirk14-m4-corefree-affine-sixth-exclusion/README.md)
gives L>−5/4, so L+5 and H₀ are nonzero. Also L−5
is nonzero because C₃(1)≠0. The exact identity

    Q(1)=(L−5)(2L−5)/(5J₀K₀M₀)

then requires 2L−5 nonzero. All these guards are about
the actual shape, never inferred by reducing an unknown
tableau parameter.

On an unmasked nonterminal proper row, the real terminal
identity e_s=G(c)+u_s+w S(c), G=xD, becomes

    D(t x)=Σ(x) w,

where Σ has degree at most two. Indeed the active origin
gives S(0)=0, and we absorb −S(t x)/(t x) and the common
head rescaling into Σ. At each of the first four proper
positions w=Q, so Σ is exactly
[D(t x) Q^{-1}] mod C₄ and its cubic coefficient is zero.
This terminal fit is valid whether or not there are
additional zeros of S, head activity at a D root, or
non-Lobatto actual stages.

## 2. The sixth cases, including proper repeats and dormant rows

The scalar sixth chronology of the
[affine sixth proof](../dirk14-m4-corefree-affine-sixth-exclusion/README.md)
does not use the fixed divisor until after the fresh
active case. Here the same exact anchors xC₄,x²C₄
have head error caps degree two and three, both
with a factor x fixed by the active origin. Their
primitive values are

    J[x C₄] = A₁ J[x C₃]+k₀ x² C₄,
    J[x² C₄] = A₂ J[x C₃]+(d₁x+d₂−k₀) x² C₄,
    A₁=l x+m−1,
    A₂=R₂−(l x+m),
    R₂=−5(L+5)x²/[7(L−5)]+L(L+5)x/[7(L−5)]−2L²/[35(L−5)],
    d₁=2L/[7(L−5)],  d₂=−L²/[35(L−5)].

On a new proper sixth row the degree-five commutator
is in wP₃ and has zero readings at all five
earlier active labels, so it refunds that diagonal.
At a repeat the anchors are zero through the sixth
without a diagonal refund. Thus the actual sixth
has both primitive profiles proportional to xw times
A₁,A₂. A sixth unequal proper repeat forces
A₁=A₂=0 at the older proper root, hence L=5/3,
and the repeated normalized clock is then 1.
A fresh proper sixth instead must have

    u=(35−L)/(5(L+5))

by the exact cross and the fresh nonzero label.
These conclusions pay only the linear state bank.
Additional zero-amplitude zero rows and normalized
active-zero repeats do not introduce a new retained
state. There are still additional head labels, so
the sixth and seventh, when reached, are nonterminal.

For an unequal proper repeat at 1 the two terminal
reads require D(t)=Σ(1)=0. At L=5/3 the first three
proper roots of C₃ therefore give

    D(t x)/(x−1) = Q(x) Σ₁(x)  modulo C₃,   deg Σ₁≤1.

For each of the six fixed t roots of D, the determinant
of the three coefficient columns D(t x)/(x−1), Q, xQ
modulo C₃ is nonzero at both split primes. Thus the
repeat is excluded. The division by x−1 is exact.

For fresh dormant sixth the first primitive requires
J[x C₄](u)/u=0, hence D₅(L)=0, where

    D₅=29578L⁵+68475L⁴−212200L³−617750L²+183750L+1071875.

This follows from the exact first primitive evaluated
at u; its other factors at a fresh nonzero clock are
nonzero. The true dormant sixth at physical clock
r=t u is a D root, so t=r/u. Now the first-five
fit requires linear dependence of the four columns
D(t x), Q, xQ, x²Q modulo C₄. The corresponding
determinants are units on all six split r choices
in the quotient by D₅(L). Its leading coefficient
is a unit; all rational guards including u≠0 are
paid in that quotient. This excludes any characteristic-
zero root of the stated system. None of these tests
uses a sign assumption on t or the physical order of
its normalized proper labels.

## 3. The two exact active-sixth terminal equations

Only a fresh active sixth at u remains. In particular
L−35≠0 and 3L−5≠0 (u is neither zero nor 1).
Write

    Q₁=J[x C₄]/x=A₁ Q+k₀ x C₄.

The sixth has w_u=Q₁(u)/A₁(u); indeed
A₁(u)=(5−3L)/30 is nonzero. The exact fifth shape
also yields

    C₃(u)=−G₆(L)/(125J₀(L+5)³K₀M₀),
    G₆=1296 L⁶−13753 L⁵−14775 L⁴+191950 L³
                  +250250 L²−643125 L−1071875.

Thus G₆(L) is nonzero because u is fresh.

Set Y=L t. Two necessary polynomial equations
E(L,Y)=0 and F(L,Y)=0 are obtained as follows.
For d_i=[x^i]D, let r_i=[x^i Q^{-1}] mod C₄.
The cubic coefficient of Σ and the sixth
terminal condition are, before clearing,

    Σ_i d_i t^i [x³]r_i=0,
    Σ_i d_i t^i (A₁(u)u^i−Q₁(u) r_i(u))=0.

Define E,F to have coefficients satisfying the
exact rational-form equalities

    d_i [x³]r_i
      = E_i L^i · 25 J₀K₀M₀/[144 L⁶(L−5)(2L−5)],
    d_i (A₁(u)u^i−Q₁(u)r_i(u))
      = F_i L^i · (3L−5)G₆/
                  [33750000 L⁶(L+5)⁸(2L−5)K₀M₀].

All shown multipliers are nonzero. The integer
coefficient construction in replay.py is checked
against these very formulas by rational-function
arithmetic over Q(L), including the inverse
of Q modulo C₄. For reference E, ascending in
Y, has coefficients

    [5J₀(L+5)H₀K₀M₀, −54J₀(L+5)H₀K₀M₀, 1350J₀H₀K₀M₀,
     −19800J₀K₀M₀, 178200J₀M₀, −926640J₀, 432432].

In particular its Y-degree-six leading coefficient is
a nonzero constant and later will preserve integrality.

The exact characteristic-zero resultant is

    Res_Y(E,F)
      = −6565616040742073287091159040 ·
        L⁶(L+5)⁷(3L+5)⁴(4L+5)⁵(2L−5)⁶ · R₃₈(L),

where residual38.json contains the ascending coefficients
of the degree-38 polynomial. This identity does not rely
on a CAS or a detected modular factor. The j-th coefficient
of E has degree ≤6−j in L, and for F it is ≤11−j.
Every term of the fixed 6+6 Sylvester matrix uses total
coefficient index 36. Thus the resultant has degree at
most 66; so does the displayed right side. The replay
uses exact integer Bareiss determinants and compares at
67 distinct integer L values (including the pivots).
This proves the polynomial identity. All displayed
pivot factors have already been excluded, so any actual
L must satisfy R₃₈(L)=0.

## 4. Paying the seventh leakage and excluding every fresh candidate

At p=197,251,271 the reduction of R₃₈ has degree 38
and is irreducible. The replay checks this without
factorization or a CAS: x^(p^38)=x in the quotient and
the two proper Frobenius tests at 2,19 have gcd one.
The nonzero leading coefficient means the actual L
is integral at a place above p. Likewise Y is integral
there because E is leading-constant in Y and 432432
is a unit. In F_p[L]/(R₃₈) the two reduced constraints
E,F have a **linear monic gcd in Y**; thus the actual
residue Y is fixed there. All subsequent denominators
are checked as units on this full algebraic residue
fibre. We do not assume that either L or Y is a
rational stage parameter.

Let C₅=(x−u)C₄, the hull of the five proper active
clocks through the sixth. Their actual head values
have polynomial representative

    W=Q+(k₀ u/A₁(u)) C₄,

because this agrees at the four old proper sites
and equals Q₁(u)/A₁(u) at u. The residue calculation
gives gcd(D(t x),C₅)=1. Thus none of the old
proper active readings is at a physical D root.
Any unequal-repeat proper seventh would force
G=S=0 at the repeated clock by subtracting its
two actual terminal equations, impossible. Active
zero is already represented by the one normalized
active-zero state, and dormant zero is skipped.
A seventh proper state exists because r_w≥7 and
only six distinct head-active clocks have appeared.
It must be fresh, and need not be head-active.

The degree-six anchor xC₅ has first nonzero input
at this new label. Its actual grade-eight
commutator in the compressed bank may contain
one scalar line H₈(t x), where H₈ is shifted L₆+L₇,
and head cap wP₄. These are the same canonical
E₈ scalar and head bounds used in the repeated-
fifth proof. Removing the two genuine F₄ masks
cannot add a scalar contribution in a two-step
commutator (all clearing corrections are F₆ or
below). Ordinary same-state copies preserve both
steps. At an active origin a first-step anchored
model primitive vanishes, as does H₈(0); the
head errors scale with w. Consequently the
normalization/merge of active zeros also preserves
the tested grade-eight commutator and the
degree-seven primitive used below; no higher
rooted certificate is assumed for the reduced bank.

By causality the commutator error is zero at
the first six states. The origin forces its
head polynomial to have factor x. At the
five older proper active states, if its scalar
coefficient were nonzero, H₈(t x)/(x W) would
have to fit degree at most three. The replay
checks that the x⁴ coefficient of its unique
remainder modulo C₅ is nonzero in every
residue fibre. This nonzero scalar determinant
therefore pays the actual characteristic-zero
refund: the scalar line vanishes, then the
head polynomial vanishes, so the seventh
diagonal is zero.

Now the inputs xC₅ and x²C₅ have zero numerical
advance through this fresh seventh. Let

    J₆=J[x C₅],  J₇=J[x² C₅],  H=H₈(t x),
    B₂=A₂−u A₁.

The degree-six primitive has only its cubic
head error, with factor x. The previous five
proper head reads determine the quadratic
factor B₂ via the two already-paid earlier
primitive profiles. The degree-seven primitive
can have a scalar line ηH; the zero active
origin again gives an x factor in the head
error. On the five previous proper active
states the equation is

    J₇+ηH=x W B₃,          deg B₃≤3.

The same nonzero x⁴ remainder of H/(xW)
makes its coefficients unique: η cancels the
x⁴ coefficient of [J₇/(xW)] mod C₅, and B₃
is the resulting remainder. Thus both
actual seventh primitive reads imply

    J₆/x = w B₂,        (J₇+ηH)/x=w B₃.

Divisions by x here are symbolic in the
primitive profiles, and the fresh read is
proper nonzero. The new w is *not* divided
by, and may vanish. Eliminate it by multiplying
with the terminal identity D(t x)=Σ(x)w.
The two resulting polynomials

    Σ J₆/x−D(t x) B₂,       Σ(J₇+ηH)/x−D(t x) B₃

already vanish on every root of C₅ by the
true first-six data. Their monic quotients
by C₅ have degrees at most three and four.
A fresh proper seventh must be a common
finite root of those quotients.

Their fixed 7-by-7 Sylvester determinant
is nonzero at each of the three degree-38
residue field checks. The replay uses
division-free determinant evaluation there.
All operations commute with reduction
under the stated guards, including the
monic division by C₅. Thus the characteristic-
zero resultant cannot vanish. This test does
not assume the unknown seventh clock is
integral at a chosen prime. A common root
would force the exact fixed-size resultant
zero even if a specialized degree dropped.
This excludes the last active-sixth type and
therefore the full active-origin/active-fifth
branch.

    python3 -B replay.py
    lean -j1 ActiveSeventhScalar.lean
    sha256sum -c SHA256SUMS

Standard-library Python verifies the symbolic
scalar formulas, exact integer resultant
identity, and complete residue-field dispatch.
Stock Lean checks the scalar comparison and
terminal multiplication only. The paired
rooted grade and chronology arguments are
mathematical, not an end-to-end Lean proof.
