# Six original raw predecessors force a same-abscissa tap

For an original strict tableau over a characteristic-zero field, suppose all grade-six pure defects vanish on all stages with nonzero original output weight. Let i be the first such original stage with nonzero abscissa. If there are exactly six raw indices strictly before i excluding literal physical zero, the latest original raw predecessor r is nonorigin and satisfies c(r)=c(i) and A(i,r)≠0. If all actual same-clock taps from such raw predecessors vanish, there must instead be at least seven such indices before i.

Select the original origin and the six raw predecessors, in actual chronological order. All other earlier stages already have rooted profiles equal to original origin through size six. The quotient map tracks their fibre aggregation through every rooted profile, and the last retained original raw has a singleton fibre. Its actual normalized weight is exactly A(i,r)/c(i), with no added term. The compressed order-six method has seven stages. The even midpoint bound forces its first reflected residual to vanish. A zero final weight would retain a genuine order-six six-stage prefix, contradicting that same bound. The compressed final abscissa is therefore one: since fibre aggregation preserves original row sums, it says exactly c(r)/c(i)=1.

No full-tableau HasOrder or terminal-axis assumption is made; the premise is the stated original pure defect condition and physical earliest receiver. The two main endpoints and two tracked auxiliary endpoints use only propext, Classical.choice, Quot.sound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
