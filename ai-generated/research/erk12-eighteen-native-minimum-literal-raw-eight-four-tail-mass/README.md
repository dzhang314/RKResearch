# Paid late pair and four-tail compensation with exact literal masks

There are two independent conditional scalar exits, using the
literal original four-row read record. First, an entire allowed
clock pool lying in the physical q,p pair has nonzero h mass or
nonzero G=A-transpose h mass if its signed original b mass is
nonzero and h_p is nonzero. The proof tests whether q is in the
pool and accounts for both the singleton and duplicate masks.

Second, consider an entire allowed pool containing r=14 and
otherwise contained in q=15,p=16, excluding physical terminal 17
and every earlier row. If its clock is off unit and its actual
ordinary b mass is nonzero, the total G,J,K masses cannot all be
zero. The exact K=A-transpose G block read is f*e*h_p, with
f=A_(q,r), e=A_(p,q). This is independently paid after the
separate terminal h and clock reads in FourTail. Its vanishing
sets f*e=0. The G sum then kills the explicit compensated
quadratic donor scalar M, and the cubic J sum forces the
nonzero b mass times the cube of the reflected clock to vanish.

The theorem accepts nonzero aggregate b as an explicit premise,
not as a consequence of each selected weight being nonzero.
It never silently ignores a pre-cut allowed representative.
The actual fresh-pool census and cut-13 exit are not asserted
by this standalone module.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv pins the two exact sibling objects/raw sources.
Put those and their published dependencies on LEAN_PATH:

    sha256sum -c SHA256SUMS
    python3 check-block-sums.py
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightFourTailMass.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightFourTailMass.lean

The optional Python replay uses SymPy exact expressions; it is
not a Lean trust dependency. It checks three pair masks and four
fourth-last masks. Both Lean endpoints print only
[propext, Classical.choice, Quot.sound]. Worker wall time 2.146 s.
