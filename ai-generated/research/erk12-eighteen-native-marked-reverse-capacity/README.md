# Exact actual reverse capacity with a marked missing axis

Over any field, start with original strict HasOrder p, first reflected
seed zero, actual last-active coordinate t, and t's axis outside the
original numerical E_j. If p pays j+n+2 and the width has no more
room than dim(E_j)+n+1, the actual paired and all-monomial flags at
n both fill the terminal-zero part of Ann(E_j). All earlier flags
coincide and have exact rank equal to their level. Width is exactly
dim(E_j)+n+1. No preliminary full annihilator saturation is used.

Direct public imports: RKCert.ReviewedNative.TerminalCapacity and
RKCert.ReviewedNative.ReverseMeasuredCapacity.
Pinned replay: 3.636 s wall, only standard axioms.

Lean 4.36.0 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, single-thread. Standard
axioms are propext, Classical.choice, and Quot.sound.
