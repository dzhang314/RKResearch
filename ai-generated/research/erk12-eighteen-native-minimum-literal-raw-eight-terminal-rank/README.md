# Terminal-safe fifth primitive rank and arbitrary invariant subspaces

A literal actual last-active E6 coordinate axis cannot already
be in E5 in the originally entirely raw minimum sextic chart.
Its degree-five scalar model would vanish at all six original
living nonunit scores, yet read one at terminal. This uses
the ordinary pure/numerical splitting and the original signed
grid, not an assumption that all physical clocks are distinct.

In the literal exact-eight internal-raw chart the independently
checked first-seed alignment means every original fifth primitive
reverse row reads zero at the true last-active coordinate.
The genuine fifth numerical annihilator has dimension seven;
the absent axis costs exactly one when its coordinate is
required zero. The actual fifth primitive flag therefore has
rank at most six.

The independently checked fourth primitive flag has rank five,
so it is the full original E6 annihilator. For **any** subspace U
of that annihilator stable under the original reflected clock,
U kills constants and is mask-invariant. The native signed
moment theorem certifies at least three failing clock blocks,
with no placement restriction. U and its true transpose image
lie in the fifth primitive flag, and all primitive residuals
through input degree five are paid there. Applying ordered
Hermite gain on the actual reverse ordering gives rank at least
rank(U)+3 in that flag. Consequently rank(U) <= 3.

The statements exclude an invariant four-plane, not cut11 or
the remaining literal branches. The follow-on step-two
containment is not part of this exact source packet.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With PUBLIC_DEPS.tsv boundary objects and Mathlib on LEAN_PATH:

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while IFS= read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean"
    done < ORDER.txt

All four printed endpoints are standard-only [propext,
Classical.choice, Quot.sound]. Worker elapsed 13.317 and
4.216 seconds respectively, with no lints; first process
user time was 2.377 seconds.
