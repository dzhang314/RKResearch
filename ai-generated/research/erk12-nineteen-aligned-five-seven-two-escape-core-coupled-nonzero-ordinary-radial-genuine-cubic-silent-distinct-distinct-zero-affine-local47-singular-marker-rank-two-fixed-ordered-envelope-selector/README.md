# Held eight-ID selector for the remaining singular rank-two orbits

**Held source, no execution.** One fixed, enumerated ordered representative per invocation in the shared paid real regular width-nineteen zero-affine \(F\) chart: nonzero residue rank two and singular off-filled marker. This wrapper adds no general selector, no batch loop, and no alternative field, prime, or clock input. The two already tested intra-quadratic pairs are used **only** to verify the orbit partition and cannot be invoked here. No new exclusion or unrestricted real ERK12 change (**19–20**) is asserted.

## Exact enumeration and local orientation

The field \(K=\mathbb F_{47}[a]/(a^2+8a+34)\) and exact geometric pipeline are those of the [pinned first selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md). The marker names are \(m=1/2,\ a,\ a'=-8-a,\ b=1-a,\ b'=9+a\); Frobenius is checked on all five values in that field. The exact ordered representatives are:

| Immutable ID | Match marker \(\alpha\) | Other marker \(\beta\) |
|---|---|---|
| mid-plus | \(m\) | \(a\) |
| plus-mid | \(a\) | \(m\) |
| mid-minus | \(m\) | \(b\) |
| minus-mid | \(b\) | \(m\) |
| plus-minus | \(a\) | \(b\) |
| plus-minus-conjugate | \(a\) | \(b'\) |
| minus-plus | \(b\) | \(a\) |
| minus-conjugate-plus | \(b'\) | \(a\) |

Together with the non-selectable intra-plus and intra-minus representatives these give ten distinct simultaneous-Frobenius orbits of size two, checked as a partition of all twenty distinct ordered marker pairs. Counts are for the chosen orientation representative, not for a separate run on its conjugate.

The [proved two-slot formula](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits/README.md) says to take \(L=w(s)\ell_\alpha-\ell_\beta\), with \(\ell_i=\bar D/(Z-i)\), \(s=y/\rho\), \(\rho=1-\alpha,\ y=1-\beta\), and \(w=s^3(6s^2-15s+10)\). The wrapper checks the forward normalization against \(y^3(6y^2-15\rho y+10\rho^2)/\rho^5\), that the two exact monic quotients have the required support, and the original divided relation on the two supported slots, with its actual orientation and sign. It separately checks the five reads by combining their synthetic division recurrence. The only forward division is by the nonzero reflected marker \(\rho\); the inverse ratio is used only to check opposite orientations differ. No \(B_4\), original pivot or old tableau coefficient is inverted. A vanishing bracket or unexpected support check is a failed run, not an empty certificate inferred without a proof.

## Same bounded projector

The wrapper calls the unchanged exact scale-envelope and matching-pair logic of the pinned selector. It uses only the previously published low triples and scale/fibre receipts, with no original \(F,M\) parameter reconstruction. The scale projection remains degree at most 44; it is filtered and factored over this \(K\), preserving linear splits, and its \(r\)-support is reduced only by genuine same-pair zeros of the canonical common matrix. It does not use a new deflation identity or a raw base-scale deletion. Remaining or vertical support is OPEN, not a stage tableau. Any checked EMPTY result concerns only the selected representative and its Frobenius conjugate.

One representative per process, at most 20 seconds internally and hard 25 seconds outside, with the inherited 1 GiB / 64 KiB file / 32 KiB stdout caps and lifetime-only successful finalization. The possible final path argument selects only the same verified research directories. Code and payloads are immutable, no fallback. Example for the **one** first representative:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 25s python -B replay.py mid-plus
