# Two actual living ERK receiver clocks force seven earlier raw rows

In any strict characteristic-zero field tableau with original rooted order at least four and all grade-six pure defects vanishing on the actual living stages, let i and j be the first physical living stages of their first two distinct nonzero abscissae x and y. The exact premise is that every earlier living stage before i has clock 0 and every earlier living stage before j has clock 0 or x. The temporal order i<j is separate from numerical order; no sign restriction.

If there are exactly six original internal zero weights before i, a grade-three vector lifts from the normalized seven-stage order-six prefix with a single nonzero original predecessor coordinate, at the latest original raw site r with c(r)=x and A(i,r)≠0. Its model has zero constant, and the paid first three moments determine a nonzero multiple of X(X²−xX+x²/5). Multiplying by X−x makes the physical marked column vanish throughout the prefix before i and on every original living predecessor of j. If its original row-j tap were zero on every intermediate raw node with clock different from x, the paired A-advances would both vanish, contrary to the two exact primitive factors at y. Hence there is a genuine raw site k with i<k<j, b(k)=0, c(k)≠x, and A(j,k)≠0.

Consequently, whether or not the first has exactly six, at least seven sites {k : k≠0, k<j, b(k)=0} precede the second distinct nonzero living stage. These are individual original stage weights, not clock-pool masses. This theorem needs no literal terminal-axis or alignment guard, and makes no global stage-bound claim. A stronger two-intervening-raw argument via a double primitive is separate.

Both checked endpoints use only propext, Classical.choice and Quot.sound. Rebuild the tracked original-prefix base, normalized terminal-axis/marker, and cubic packets before this one; the direct public reviewed dependency is pinned in PUBLIC_DEPS.tsv.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
