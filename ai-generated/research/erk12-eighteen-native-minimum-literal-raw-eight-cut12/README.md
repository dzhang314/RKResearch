# Complete actual cut-12 exclusion in the literal exact-eight entirely raw chart

The original strict characteristic-zero Fin18 HasOrder12 chart,
with pure sextic rank six, the coordinate axis at the actual last
active row in E6, entirely raw F6, and exactly eight original
internal zero weights, cannot have its third measured nonzero
living clock at zero-based physical index 12. Here the measured
rows satisfy the actual EarlyThreeLivingDonorRows conditions.

If primitive step two lies in the allowed dual, use the independently
checked no-step-two exit. Otherwise one of the two fresh nonunit
allowed blocks is quiet. Its whole original pool is the repeat at
s=13 and r=14. The second fresh block is confined to the literal
q/p pair and earns a genuine primitive-step-two mark. The already
measured third clock differs from both new labels, since its measured
row itself is an allowed member outside the fresh four-position tail.
Thus its whole original allowed pool is also quiet. The original
grid gives its actual nonzero signed weight.

The measured chronology excludes **any** allowed member of the
third pool before index 12: physical origin has clock zero, and
every earlier living row has zero or one of the first two distinct
measured labels. This includes any extra earlier living row and
does not restrict raw internal peers. Therefore the checked
four-late-donor quiet-pool contradiction applies to this third
pool whether or not q/p reuses its clock. There is no assumption
about a previously visited label reused at q/p, or a premise that
earlier reuse has zero compensation. No invariant step-four action
is assumed. Cut11 and other tableau strata are not asserted.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv pins the four direct public project inputs; no
unpublished earlier-compensation source is required. With their
exact objects and pinned Mathlib on LEAN_PATH:

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    f=ERK12WidthEighteenMinimumLiteralRawEightCut12
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$f.olean" "$f.lean"

All three printed endpoints use [propext, Classical.choice,
Quot.sound]. Worker elapsed 2.126 seconds without lints.
