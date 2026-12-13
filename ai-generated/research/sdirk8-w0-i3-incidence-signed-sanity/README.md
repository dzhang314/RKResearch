# Exact signed SDIRK8 incidence replay for the W=0 I3 case

Two integer calculations checked all 64 coefficients of the signed width-16 quotient expression and found zero in both. They agree at 1,792 coefficient checkpoints. One uses graded rows and the quartic relation for the radical; the other uses ordered mark operations and the separate quadratic relations. Both reuse the same pinned inputs. No additional coefficient tapes are emitted.

The first attempt stopped at an undersized input register cap. The revised driver adjusts five input-specific power bounds using the pinned literals' lengths and leading digits. The formulas, operation caps, 20,480-bit global cap, and 30-second/256 MiB limits did not change. The revision completed once: 384,845 scalar products, no packed products, 60 exact input divisions, and 6,228 peak integer bits.

This is an **exact arithmetic replay**, not a Lean proof of the terminal zero. The existing Lean reduction to that zero remains separate. No other SDIRK8 branch or stage count is claimed.

```sh
root=$(pwd -P)
packet="$root/ai-generated/research/sdirk8-w0-i3-incidence-signed-sanity"
(cd "$packet" && sha256sum -c SHA256SUMS)
sha256sum -c "$packet/INPUTS.sha256"
out=/tmp/sdirk8-w0-i3-incidence-signed-sanity-replay
(ulimit -v 262144
 exec timeout -k 2s 30s python3 -I -B "$packet/replay.py" \
   --repo "$root" --out "$out" --selector w0-i3-signed-width16)
cmp "$packet/receipt.json" "$out/receipt.json"
```
