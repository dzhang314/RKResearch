# Verified CRT ingress A coordinates

The one approved run of the immutable phase-A source manifest
`2c41768a5c27ed65042a4fbbd9a6899de3e37679d00b632122d7a68b0ffd7ce5`
finished in 0.242 s, below its 30 s cap, with empty stderr.
It checked the three pinned mathematical inputs, all declared
coordinate units, both proper-clock root equations, the free
quadratic root equation, and the exact monic quartic division
and recombination. The role coordinates were recovered over
the full simple-good degree-4788 CRT modulus, with the
degree-1572 complement retained. Its exact coefficient digest
is in the bank record, not a claim that these complementary
factors cannot occur.

The full literal stdout is the ordered concatenation of
`stdout-head.txt`, `G.stdout`, `r.stdout`, `u.stdout`, `sigma.stdout`, `pi.stdout`, `stdout-tail.txt`.
It has 61,889 bytes, SHA-256
`3c5090ede3e0983ecd5a0122955c44794c4889e90f07e29e741f3984e02e4f26`.
Each coordinate file carries one exact complete polynomial
record with trailing linefeed. The ordered coordinate bank
digest and the quartic/complement coefficient digests are
preserved in
`BANK.json`.
The empty original stderr is stored literally.

Nothing in this run evaluated \(M,F,K\), certified rank, or
excluded any parameter factor. Those are separate later work.
