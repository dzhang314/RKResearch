# Held minus-marker rank-one analogue

**Held source only.** Test the one remaining nonmidpoint rank-one orbit \(Z^2-10Z+43=0\) at \(47\) in the shared paid real regular width-nineteen zero-affine \(F\) chart, with nonzero canonical residue rank one and singular off-filled marker. The already run plus orbit is not invoked. This wrapper changes only the fixed marker data and corresponding labels of the [pinned same-pair selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md). No execution and no assertion of emptiness are made here; unrestricted real ERK12 stays **19–20**.

Let \(a\) be the chosen root of \(Z^2-10Z+43\) in \(K=\mathbb F_{47^2}\). The true canonical rank-one direction is the monic \(\ell=\bar D/(Z-a)\). Since \(\bar D\)'s coefficients below the monic leader in descending order are \(21,45,29,3,21\), the original read recurrence is
\[
       B_4=1,\quad B_3=a+21,\quad B_2=aB_3+45,\quad
       B_1=aB_2+29,\quad A=aB_1 .
\]
Using \(a^2=10a-43\) gives the exact read vector
\[
                  (30a+26,\ 30a+12,\ 31a+2,\ a+21,\ 1).
\]
The selector still verifies it by actual monic division, not by substituting these read values into a different implementation. The second fixed root is covered by coefficient Frobenius, which fixes every archive polynomial over \(\mathbb F_{47}\). Counts, if nonzero, are for the chosen marker only.

Only the fixed marker minimal polynomial, its direct root check, the exact read assertion, and their descriptive labels change. The wrapper verifies the original source and manifest and makes these seven exact once-only substitutions before compiling. The source inherited without changes uses the same exact degree-\(\le44\) line projection, same scale-envelope union over \(K\) (including any linear split factors), same archive fibre reductions at each certified finite scale field, and same subtraction of genuine common **pairs**, not merely matching scales. It retains a vertical factor or lack of bounded projection as OPEN and does not infer any physical lift from nonempty support. Its scale/rank sources and old field verifications are unchanged.

The purely static wrapper cannot select an alternative line, seed or prime, and it does not alter the original driver or its receipt. Internal 20 seconds and hard outer 25 seconds, 1 GiB, 64 KiB file and 32 KiB stdout are the original fixed limits. No new canonical prefix, sweep, retry or broad reconstruction is present.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 25s python -B replay.py
