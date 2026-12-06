# Exact linear relative error envelope

The [mathematical definition and proof](THEORY.md) give an exact worst-case
relative one-step error for every real constant linear system whose
dimensionless generator lies in a specified Euclidean operator-norm disk.
This is not merely a scalar spectrum test, and its worst case is attained
by a real system of dimension at most two.

The independent frozen design (DESIGN.md) compares 68 exact/certified
stability polynomials on nine previously archived affine matrix structures,
two existing states each and three norm radii. It adds no new ODE
formulation count. There are 544 certified disk envelopes, including
absolute and relative centered and tangent-disk error, and 3,672 distinct
matrix/state/radius observations. All 7,344 absolute and relative bounds
were checked. For the subset of independent external method families,
the no-fit pairwise log-error-ratio skill of the relative disk maximum
at radii 1/4, 1, 4 is approximately .973, .959, .910 respectively,
compared with .972, .937, .897 for the absolute coefficient L2 metric
and .844, .654, .451 for the leading chain error. These are conditional
linear-system results, not a universal scalar ranking or a claim about
nonlinear accuracy. The radius specifies a reference class.

## Reproduction

Run `python replay.py --repo .. --out fresh.json.gz` from this directory
with the archived dependencies installed (gmpy2, python-flint and the
preceding source packets). The script verifies its pinned source hashes.
The uncompressed output SHA-256 must equal
`c47a24f00af9046995d7ce1e605d94c18bf839cc23570d6ecf8bd9b904495763`.
The parent independently reran the script and obtained this hash.
The exact maximization theorem uses von Neumann's contraction inequality;
the enclosed numerical study uses interval arithmetic and Bernstein
subdivision. See replay.txt and observations.json.gz for the precise
results.
