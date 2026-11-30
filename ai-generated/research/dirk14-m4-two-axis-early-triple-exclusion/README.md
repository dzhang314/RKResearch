# DIRK14 width-19 M₄, f₅=4 and k=2: no early third amplitude at the repeated fifth clock

Use the real terminal-one C(2) width-19 order-14
full-E₁₁ M₄ chart with f₄=2, f₅=4 and reverse
invariant-core dimension k=2. This is the
local complement to the
[repeated-fifth seventh obstruction](../dirk14-m4-repeated-fifth-seventh-exclusion/README.md).
It rules out the third distinct unmasked head state
at the repeated fifth clock if it would occur as
the retained sixth or seventh. Those are all the
additional initial cases needed to apply the
seventh proof at k=2. No restriction on a later
third amplitude alone is asserted.

## 1. A short physical local row

The exact invariant F₄ linear bank begins in this
type with four distinct proper head-active clocks,
then a repeat of the fourth, with different w.
Consider a third unmasked amplitude at that same
clock t as retained sixth, or as retained seventh
after some permitted sixth. Take the three actual
physical representatives at t with pairwise
distinct w-values a,b,c. Their original-physical
covector ℓ supported on those rows, with entries
(b−c,c−a,a−b), kills the localized unit and w.
It kills the two mask indicators because its
support is unmasked, so the exact local E₉ trace
gives ℓ∈M₄. As it is itself C-local, ℓ∈U. But

    ℓ⋅w²=(a−b)(a−c)(b−c)≠0.

This is a three-row physical calculation. It does
not merge the unequal w values or depend on their
ordinary weights.

## 2. Two untouched pooled labels pay the actual reverse slope

Since A is lower triangular, Aᵀℓ is supported
in the original forward prefix through the third
amplitude. In that prefix there are at most
eight different numerical clocks: at most two
mask clocks, dormant origin, and at most five
distinct nonzero complementary clocks (four
from the beginning, at most one from the
intervening sixth). The exact mask-complement
state compression never drops a new proper
label, and any other removed zero or same-state
copy adds no new clock. This count is valid
even if the physical prefix contains extra
same-state copies or the mask clocks coincide
with an unmasked clock.

The true Aᵀℓ belongs to M₅=U+qP₁(c). The
invariant fourth
[zero-pool exclusion](../dirk14-m4-zero-pooled-reverse-head/README.md)
forces the actual q pool nonzero. There are
at least eleven such distinct pooled labels:
q annihilates E₉, which includes the nine-degree
scalar powers. Hence at least two distinct
nonzero pooled q labels are entirely outside
the counted prefix. The local U sums are
zero on any whole numerical clock block
because U annihilates the unit and is C-local.
Summing Aᵀℓ outside the prefix therefore
forces its affine q multiplier zero at each
of those two labels, so that multiplier is
identically zero.

The
[two-reverse-axis result](../dirk14-m4-two-core-chronology/README.md)
proved that the slope map of Aᵀ on U
modulo U is nonzero, with kernel the actual
d=D₃ line (reverse y=1−c instead of c does
not change that kernel). In particular
Aᵀℓ∈U forces ℓ∈span(d). The genuine d
annihilates E₁₀, which contains w² because
w is F₅. This contradicts the nonzero
three-amplitude determinant above.

The only use of the at-most-two-amplitudes
premise in the repeated-fifth seventh proof
was to discard a further unequal state at
the *same* repeated clock as sixth or
seventh. All its other exits already
cover unequal repeats at the other clocks,
active zero, and fresh proper states.
The present argument replaces exactly
that premise at those two positions.
Together they exclude the repeated fifth
throughout this k=2 chart without claiming
that every numerical clock globally has
only two physical amplitudes.

    python3 -B replay.py
    lean -j1 TripleAmplitude.lean
    sha256sum -c SHA256SUMS

The polynomial/local slope algebra is
checked in stock Lean. The rooted pay and
untouched-pool chronology are mathematical.
