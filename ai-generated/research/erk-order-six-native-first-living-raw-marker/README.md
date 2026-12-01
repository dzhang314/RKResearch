# A grade-three original coordinate on the equality prefix

Every strict ordinary order-six method with seven stages has a live literal final weight and final clock one. Its grade-three genuine numerical space has dimension six, and the second reflected adjoint spans its one-dimensional annihilator. That adjoint is nonzero because its input b(1-c) has nonzero total and its last nonzero coordinate cannot have clock one; its own terminal component vanishes at the unit clock. Hence the actual seventh coordinate vector belongs to the genuine grade-three space.

At exactly six nonorigin original zero-weight predecessors of the first living nonzero clock, apply this result to the normalized strict predecessor tableau after the same tracked compression into original origin. For each rooted generator, the full copy map on all original predecessor indices reproduces the original rooted input times a common scalar, including the previously omitted living stages at clock zero. By linearity the grade-three terminal coordinate of the compressed method lifts to a genuine grade-three original vector. Its restriction to the entire original prefix is the coordinate of the latest raw predecessor: the top fibre is a singleton. No stage after the first live receiver is claimed to have a clipped coordinate. The full original stage order is not replaced by any projected tableau assumption.

This is the rigorous structural input to the separately planned second distinct live receiver lemma. It does not itself report that original second-clock conclusion. Both printed endpoints depend only on propext, Classical.choice, Quot.sound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
