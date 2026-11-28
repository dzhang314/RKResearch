# Seven high labels with one true zero-score ordinary singleton

In the [pure five-opening decoder](../erk10-five-opening-nonsplit-kernel/README.md),
there is no ten-high ERK10 continuation over \(\mathbb F_{13}\)
with seven distinct nonzero high clocks, unique first reverse
endpoint, and exactly one zero physical score occurring at an
ordinary **singleton**. All other high physical scores are
live. This covers arbitrary placement of that genuine unscored
row. It does not treat a zero physical score at a repeated
clock, a zero high forward clock, another coefficient field,
or a different opening, and is not an unrestricted stage bound.

The [seven-label scalar census](../erk10-fifteen-f13-seven-and-endpoints/README.md)
leaves the six zero-mass extensions of the unique six-site
live rule. The ghost singleton is precisely the one zero-mass
label, so every remaining ordinary pool has nonzero mass.
Its reverse ordinate \(g\) is in \(\{2,5,6,8,9,12\}\).
There are five live ordinary labels, an initial live endpoint,
and three repeated physical slots among the live ordinary
labels. The older all-live rule may not be applied to the
unscored row as if its weight were a unit.

## Why its actual grade-four jump is retained

Use the true strict reverse \(K=B^T\), the grade rank cap,
and the actual paid \(K\mathbf{w}=Y\mathbf{w}\)
from the [plateau theorem](../erk10-five-opening-plateau-endpoint/README.md).
Take a reference diagonal \(S\) with entry \(s_i=w_i\)
at live indices and **\(s_g=1\)** at the unscored row.
Then \(L=S^{-1}KS\) exists and all normalized nominal
inputs are \(\boldsymbol\omega\odot\mathbf{y}^{\odot k}\)
with \(\boldsymbol\omega=S^{-1}\mathbf{w}\).
At the ghost all of them are zero. The six grade-three
positive probes on the six ordinary labels kill every D3
aggregate (the first endpoint is individually zero).
The ghost is a singleton, so its D2 and D3 values are
actually zero too.

The next grade can and does allow \(\mathbf{r}\)
to leak. At each of the six ordinary labels its raw pool is
\(\lambda\gamma_y\), with
\(\gamma_y=[(1-y)\prod_{z\ne y}(y-z)]^{-1}\).
In particular its **normalized** value at the ghost is
\(r_g=\lambda\gamma_g\), not zero unless \(\lambda=0\).
The one-active/one-line representation forces the
same marked restriction on \(\mathbf{v}\) as in
the earlier seven-label proof. The two-active representation
uses the true primitive response residuals of the two
active planes. Three active labels force D4 pure by
\(\mathbf{u},Y\mathbf{u},Y^2\mathbf{u}\).

Importantly, every source column for the actual grade-at-most-four
row equations is either nominal or in D3. The ghost has zero
in those columns even when \(r_g\ne0\). Hence for each **live**
row, remove the ghost predecessor column in its six reads:
no response changes. This is a necessary local equation,
not physical stage deletion or a claim about grade five.
The first nonzero r among live rows still suffices to
normalize its direction. In the leaking case every live
pool has \(\lambda\gamma_y\ne0\), so some live r is
nonzero; in the pure case \(r_g=0\), so a nonzero D4 line
must also be represented among live rows. Clock order of the
remaining live prefix and all actual live score ratios are
unchanged by this local projection.

The three decoders now run the genuine one-/two-/three-active
row equations on the nine live rows. Their aggregate equations
use the cofactor on **all six** ordinary labels including the
ghost, even while its zero predecessor column is absent.
The eligible ghost positions are not constrained for this
necessary prefix search. The full constructive completion
would reinsert the ghost at each physical position, with
its actual response \(\lambda\gamma_g\), one affine solve
for the ghost row, and unrestricted taps onto its zero
low-input column in later reverse rows. The latter taps enter
the grade-five top donor \(L\mathbf{r}\) if \(r_g\ne0\).
Grade-five output tests multiply by \(s_i\) rather than
\(w_i\), so the genuine unscored row is not suppressed in
those tests. Its reference diagonal also enters the actual
forward cubic constraint and the physical tableau reconstruction.
There is no attempted division by \(w_g=0\).

## Exact result

All six permitted meshes have the same live-prefix counts.
Neither the leaking nor the pure one-/two-active cases,
nor the pure three-active case, reaches **six live rows**.
This is before any constraint on the physical ghost position,
forward cubic gate, or terminal rooted reconstruction.
No actual F13 tableau or integral 13-adic lift follows.

To replay, put the existing seven-label packet containing
core.py and the three active-case modules on PYTHONPATH:

    export PYTHONPATH=../erk10-fifteen-f13-seven-and-endpoints
    python3 -B ghost_one.py 1
    python3 -B ghost_one.py 0
    python3 -B ghost_two.py 1
    python3 -B ghost_two.py 0
    python3 -B ghost_three.py
    sha256sum -c sources.sha256

The scalar support/masses are already native on the four
target Lean versions in the seven-label packet. The reference
diagonal, short-word proof and finite chart exclusion here
are mathematical and exact computational, not end-to-end Lean.
