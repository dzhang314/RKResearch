# Canonical F at the one surviving shallow filled residue field

One unexecuted test of the **single** degree-thirteen scale factor retained by the [immutable filled receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-fixed-selector/OBSERVED.txt), in branch II of the [fixed filled proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-factor-projection/README.md). The receipt has no branch-I support and says nothing about characteristic-zero lifts of this degree-thirteen support. This selector runs no other field, prime, clock factor, filled case, or old midpoint branch. The unrestricted real interval stays **19–20**.

Write the sole observed scale factor \(h\) in ascending order as \((9,7,22,20,44,26,12,14,41,43,40,30,1,1)\). Its irreducibility is checked in place: \(h\) divides \(t^{47^{13}}-t\), and its gcd with \(t^{47}-t\) is one. As \(13\) is prime, these conditions prove irreducibility and cover all conjugates through the one quotient field; no numerical root or embedding is preferred.

In that field independently compute \(E_0,E_1\) from the exact prior formulas, check \(E_1\ne0\), and take \(v=-E_0/E_1\). Compare that value to the negative constant of the observed monic linear \(v\)-gcd, and verify both the true \(Q_v\) and original shallow \(P_v\) reads. Check the named scale guards and \(v,1+v\) units; thus \(r=2v/(1+v)\) is integral in the residue sense and neither forbidden value \(0,2\). No guard on \(W\) from filled branch I is imported. The checks characterize only a necessary residue pair, not a real tableau.

Finally recover the [canonical primitive integer \(F\)](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md) from its pinned exact \(G/t\) before reduction (same canonical prefix cutoff as the earlier fixed-cubic check). Evaluate only
\[
                 \sum f_{ij}t^i(2v)^j(1+v)^{36-j}\pmod h .
\]
The displayed polynomial has the same vanishing as \(\bar F(t,r)\) at every allowed root of \(h\) because \(1+v\) is a unit. A nonzero residue in this field excludes **all** degree-thirteen conjugates, hence the named surviving filled support; zero leaves it necessary only. Other actual guard failures would stop the check, not be treated as exclusions. The only non-small work is the already pinned exact F prefix, not a new tableau calculation.

One 30-second wall cap. No alternate input, residue field, or retry.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 30s python -B replay.py
