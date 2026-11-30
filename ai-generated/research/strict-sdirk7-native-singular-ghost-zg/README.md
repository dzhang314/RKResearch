# Strict SDIRK7: native rear G chronology and singular Z/G exclusions

`actual_kappa_zero_rear_live_arithmetic_of_replays` begins with the
**original** `HasOrder 7` on a lower-triangular width-eight tableau,
common nonzero diagonal, and \(\kappa(u)=1+2u-u^2=0\) for the literal
first front gap \(u\). With explicit exact receipts, it proves the
third-from-last actual weight is nonzero and the rear phase is A.
No other ghost, weight, visibility, clock separation, or near-tap
condition is assumed. The theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`. The compiled corollary consumes
three isolated exact arithmetic leaves. The remaining rear-A
spectral fibres are not excluded by this result.

## Raw G chronology, without a ghost divisor

Use zero-based indices; write \(y_i=1-c_i\),
\(\delta=c_7-c_6\), \(v=\delta/\gamma\), and
\(d=A_{6,5}b_6\delta\).
`actual_terminal_ghost_phase` assumes only the literal \(b_5=0\)
in addition to order and strict common diagonal. Terminal chronology
pays \(b_6,b_7,\delta\ne0\). If \(A_{6,5}=0\), the exact adjoint
at coordinate 5 gives \(A_{7,5}=0\); then the classical full-rank
invisible-eigenvector obstruction would kill the physical coordinate
axis. Thus \(d\ne0\).

With the true reflected quadratic row \(D_2\), the actual reads are
\((D_2)_5=2d\), \((D_3)_5=3d(2\gamma+\delta)\), and
\((A^TD_2)_5=d(4\gamma-\delta)\). They use the cancellative
column equation \(A_{6,5}b_6+A_{7,5}b_7=0\), never dividing by \(b_5\).
The paid original \(D_3=yD_2+A^TD_2\) gives
\(y_5=\gamma+2\delta\). Then the actual \(D_2\) clock recurrence
forces \(4\gamma^2\delta=(\gamma^2+2\gamma\delta-\delta^2)(2\gamma-\delta)\),
so \(j(v)=v^3-4v^2-v+2=0\). These two native proof steps are distinct.
`actual_terminal_ghost_contacts` uses the actual backward quadratic
row word with scalar profile \((Y-1)(Y-1-v)\), which vanishes on
coordinates 6 and 7 by their genuine clocks and on 5 by \(b_5=0\).
The existing supported word theorem supplies the four grade-six
pairings directly from the original order. No order of a reflected
tableau is assumed.

## Exact finite exits and replay

The [independent Z/G arithmetic](../strict-sdirk7-singular-ghost-zg-exact-units/README.md)
replays the four direct characteristic-zero quotient identities.
`SDIRKSevenSimpleGhostSound` interprets those whole identities over
any actual characteristic-zero solution using the monic front
quadratic and, in G, the monic \(j(v)\) cubic. In Z the (v\) symbol
is absent from the original scalar contractions; its unused tape
variable is given value zero with a trivial cubic. There is no
assumption of real reduction modulo a prime or leading coefficient
specialization. Z/Z uses the already native contradiction; only
AZ, ZG and AG supply new arithmetic leaves.

```sh
sha256sum -c manifest.sha256
E=../strict-sdirk7-singular-ghost-zg-exact-units
python3 -B "$E/ghost-simple-units.py" .. "$E/ghost-simple-units.json" --verify
python3 -B emit-simple-data.py "$E/ghost-simple-units.json" \
  SDIRKSevenSimpleGhostData.lean --verify
```

With prior program paths on `LEAN_PATH`, the portable sequence is
`SDIRKSevenSimpleGhostProgram`, `SDIRKSevenSimpleGhostData`,
`SDIRKSevenSimpleGhostLeaf`. All three pass 4.34.1, 4.35.0, 4.36.0,
and 4.37.0-rc1; the compiled three-case leaf took under one second
on each. The native sequence with prior published import objects
and the native visible-ghost packet is `SDIRKSevenTerminalGhostRead`,
`SDIRKSevenTerminalGhostCross`, `SDIRKSevenSimpleGhostSound`,
`SDIRKSevenSimpleGhostActual`, then optionally
`SDIRKSevenSimpleGhostActualCompiled`. All use one direct pinned Lean
4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Nonpinned releases are
only claimed for the stock arithmetic. The next genuine chart is rear
A with singular front or fully hidden cubic; this is not a native
proof of the unrestricted strict SDIRK7 stage floor.
