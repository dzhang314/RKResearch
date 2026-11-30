# Native four-live-label terminal-ghost mask reduction

This packet concerns an actual width-eight strict SDIRK tableau
of ordinary order seven over a characteristic-zero field, with
a nonzero common diagonal. The live support is covered by at
most four abscissa labels and physical weight \(b(5)=0\), with
zero-based indexing.

An actual cubic-pure third stage forces front A and the scalar
cubic \(4u^3-12u^2+3u+2=0\), with \(u\) the true first normalized
gap. The four-label terminal-ghost chart also pays \(D(z,v)=0\),
the literal rear ghost cubic \(j(v)=v^3-4v^2-v+2=0\), and the
un-deflated grade-six crossing \(Q(z,v)=0\) for front A/rear G.
Use \(\alpha=4u\) and the free integer basis
\(\alpha^i v^j\), \(0\le i,j<3\), of the two monic cubic relations.
The direct exact cofactor checks
\(U D+V Q_{\rm tape}=n\ne0\) in that ring over characteristic
zero, with \(Q_{\rm tape}=5040\cdot36\cdot128\cdot2\,Q\).
No assumption of irreducibility or field reduction is needed.

Together with the no-Z terminal-ghost subcase, this rules out
a physically live third coordinate in the **fully hidden cubic**
chart: a live coordinate is then cubic-pure. Fully hiding also
forces the literal first two weights zero. The paid four-ghost
cap thus forces the unique zero mask \(\{0,1,2,5\}\) and actual
front A. No contradiction for this remaining mask is claimed.

From this directory, verify the exact data with Python 3, SymPy
and python-flint:

`python3 -B four-pure-third-ag.py .. four-pure-third-ag.json`.
Optional `--generate` independently regenerates the integer cofactors;
`--emit /tmp/SDIRKSevenFourClockPureAGData.lean` emits the native source.

After strict-sdirk7-native-four-clock-zg and
strict-sdirk7-native-hidden-simple, compile
SDIRKSevenFourClockPureAGProgram, SDIRKSevenFourClockPureAGData,
SDIRKSevenFourClockPureAGLeaf, SDIRKSevenFourClockPureAGSound,
SDIRKSevenFourClockPureAGCompiled in this order. Proofs use pinned
Lean 4.36.0 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The exact normal form
program/data/leaf also compile on all four stock releases.

`no_actual_four_live_pure_third_G_of_replay` and
`actual_hidden_four_live_G_mask_of_replays` are standard-only
with explicit checked arithmetic inputs. The optional fully assembled
literal mask theorem `actual_hidden_four_live_G_mask`
uses the two isolated characteristic-zero cube-tower checks.

