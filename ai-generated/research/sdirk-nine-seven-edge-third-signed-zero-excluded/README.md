# At the ordinary rank-two third singleton, the signed first-pair parameter cannot vanish

Over a characteristic-zero field, let a strict SDIRK tableau have ordinary order at least nine, width at most thirteen, exact active dependency depth seven, ordinary cubic pure rank two and its unique incoming interior singleton at height three. **Its signed first-pair parameter $\beta'$ is nonzero.** This conclusion has no assumption on the slack start, individual output weights, pooled signs or cross-height distinctness.

The [opposite-rank theorem](../sdirk-nine-seven-edge-third-singleton-opposite-rank/README.md) supplies signed cubic rank two. In normalized reverse coordinates $M=N^\mathsf T$, $N=A/\gamma-\mathrm{Id}$, $H'=\operatorname{diag}((1-c_{\rm RK})/\gamma-1)$, take the actual signed starting weights $b$. The parameter here is the one from $H'd'=\beta' M d'$ for the signed quadratic defect, equivalently $1+2a-a^2$ at either shifted first reverse donor. It is not the ordinary parameter, a fitted signed transport coefficient, or an output weight.

If $\beta'=0$, the [unique-mate theorem](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md) forces **one physical stage earlier than the sink** with exactly its abscissa. Its incoming height must belong to $\{2,4,5\}$. This is a statement about individual stages, not cancellation of equal-clock masses. Each of these three possible locations has now been ruled out under the same hypotheses:

| Earlier height | Physical proof and boundary covered |
|---|---|
| 2 | [A second cannot be the mate](../sdirk-nine-seven-edge-third-second-sink-match-excluded/README.md). The original height-two clock is marked individually, including the rank-low fourth lines and the infinite signed scale. |
| 4 | [A fourth cannot be the mate](../sdirk-nine-seven-edge-third-fourth-sink-match-excluded/README.md). The true fourth nodal contains the terminal root; the other fourth shift, the fifth constant and the signed scale are all projectively retained. |
| 5 | [A fifth cannot be the mate](../sdirk-nine-seven-edge-third-fifth-sink-match-excluded/README.md). The true fifth nodal fixes its constant; the monic fourth quadratic and signed scale remain free until the complete projective fibre is solved. |

The three exits exhaust the actual earlier height; hence the assumed zero parameter is impossible. None of the three assumes a nonzero individual matching-stage weight. In particular the [terminal gauge](../sdirk-nine-seven-edge-third-terminal-profile-gauge/README.md) and [pooled-weight theorem](../sdirk-nine-seven-edge-third-sink-pool-nonzero/README.md) are not needed for this join.

This leaves the nonzero **signed** parameter open on this chart. It gives no exclusion for another ordinary cubic rank, another singleton position, another dependency depth, or width thirteen generally. The genuine real strict SDIRK order-nine interval remains 13–14. The join is a written logical corollary with exact arithmetic proofs in the four pinned dependencies; their portable finite arithmetic is not an end-to-end native `HasOrder` proof. Run `python3 -B check.py` to check the four manifest pins and the location partition.
