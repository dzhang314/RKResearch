# Literal four-row compensation identities for ERK12

The strict original Fin18 transpose at r=14 reads only q=15,
p=16, and t=17. This module establishes the exact row-by-row
values of h, G=A-transpose h, J=original reflected cubic seed,
and K=A-transpose G needed at the last three nonunit coordinates.
It takes the literal terminal y_t=0 and h_t=0 as two separate
inputs. The first kills the weighted terminal contributions to h
and J; the second kills the terminal contribution to G, and
strictness alone gives G_t=0 for K. Thus G_p=K_p=K_q=0, and
K_r=A_(q,r) A_(p,q) h_p. No block-local or earlier-row
assumptions, scalar positivity, or cut-13 claim are used.

Separately, h,G belong to the original primitive step two, and
G,J,K belong to primitive step three. This is a flag-membership
statement; any annihilator credit is paid by the actual original
order at the later use, not assumed for a modified tableau.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv pins the direct published input. With required
public and Mathlib objects on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightFourTail.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightFourTail.lean

All three printed theorem endpoints use
[propext, Classical.choice, Quot.sound]. Exact worker build ran
2.336 s; only redundant rfl tactic lints.
