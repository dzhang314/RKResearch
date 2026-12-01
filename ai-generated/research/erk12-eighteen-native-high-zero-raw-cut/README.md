# High physical zero counts force an entirely raw sextic at width eighteen

All statements concern the original strict width-eighteen tableau of ordinary rooted order twelve. The field has characteristic zero. A zero means a literal original b(j)=0, not a signed aggregate. The total count is the cardinal of these output sites. The internal count omits index zero even if it is raw.

At pure sextic rank six, either eleven total zeros or ten internal zeros make the entire F6 vanish at every original nonzero-weight coordinate. Indeed, if some sextic pure is visible, the entirely-raw-quintic implication proves that some quintic pure is visible as well. Their raw ranks are then at most four and five respectively. The published original mask rank budgets give at most ten total zeros and nine internal zeros, a contradiction. This conclusion needs no literal terminal axis or alignment. A second formulation accepts the independent real sharp-rank-seven contradiction as one exact input.

For eleven total zeros the rank-six guard disappears without using the large real sharp exclusion: the published sharp living census already gives at most ten zero weights in rank seven. Thus over every characteristic-zero field, eleven total literal zeros alone force the raw kernel condition.

In every entirely raw case there is a first original row with b(j)≠0 and c(j)≠0, and it is preceded by at least six internal raw sites. For this claim only coordinates strictly before that row and distinct from zero are counted. All prior living stages are at clock zero, and only those exact rooted-profile copies can be merged to origin in the normalized ordinary order-six prefix. The final eleven-total consequence needs no alignment, sign, terminal, pure rank or axis guard. The separate stronger real ten-internal statement additionally joins the already published sharp exclusion; this file does not build that independent DAG. Neither this packet nor the generic raw-prefix floor changes the overall stage interval.

All audited endpoints use only propext, Classical.choice, Quot.sound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
