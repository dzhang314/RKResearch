# The second distinct living ERK receiver needs two intervening raw rows

In the exact first-six case, the physically first nonzero living clock and the first occurrence of the second distinct nonzero living clock must have two actual original zero-weight rows strictly between them. All grade-six homogeneous defects vanish on all living stages and the exact chronology guards exclude any third prior living label. No sign, rank-six original or last-active-axis condition is used. The global rooted order assumption used to select the actual old cubic model is at least four.

There is at least one intervening raw site by the previously checked single-tap lemma. If there were only one, the genuine grade-four vector obtained by marking the old lifted cubic with C−xI would be supported there on the entire original pre-second prefix. Its first strict advance is zero before and at that site by causality, then zero at each remaining living predecessor by the paid scalar primitive at 0 or x. Thus the actual second advance is zero at the second receiver. But the paid double primitive is the exact nonzero multiple κ y³(y−x)³/30 for y≠0,x. This is the two-raw contradiction.

The optional written exact-eight path audit and general even-order template in TRANSFER-NOTE.md are separately labelled. The two exported Lean endpoints use only propext, Classical.choice, Quot.sound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
