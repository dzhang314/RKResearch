# The exact Lobatto parameter is impossible without a terminal restriction

In the normalized real width-twenty DIRK14 seven-pair chart with ranks
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight physical ordinary
weights, and weighted literal first class, the proper hull
\(W_\theta=J_7+\theta J_6\) cannot have \(\theta=-1\).
This theorem concerns the exact parameter, not a nearby congruence.

At this parameter the eight weighted abscissae are the literal
origin, the six distinct interior Lobatto nodes, and \(1\), since
\(J_7-J_6=(15/56)(x-1)L_7'\).
This is a statement about the quadrature support, not the clock
of the last physical stage. We distinguish when the proper
base-live class at \(1\) debuts.

## 1. If \(1\) is among the first five proper debuts

The [preceding p19 packet](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-nearby-lobatto-nineteen/README.md)
excludes this configuration at the exact parameter.
Its first-five inclusion branch uses the two ordinary scalar
columns, without dividing by the lifted node minus \(1\)
or by \(\theta+1\). It includes the actual sixth-row check
when \(1\) is fifth and no pair has yet completed.

## 2. If the first five proper debuts are interior

The arguments through the fifth in the pinned
[fixed Lobatto proofs](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-lobatto-complete/README.md)
use the fixed grid, literal weighted origin, original projected
bands and the first five actual proper labels being interior.
Those hypotheses hold here regardless of the literal terminal
clock. The same compensation allows masked rows at arbitrary
clocks, including a masked clock numerically equal to \(1\).
These arguments exclude an early-dead head and all completions
before the fifth, and give \(R_4=M=N=E=0\) with unit fifth
scalar coefficient \(T\). Their first-five rank check also
excludes any fixed unmasked completion before the sixth.

Each remaining masked completion before the sixth is at a
zero of the scalar \(P\)'s quadratic head multiplier. This
quadratic is nonzero: otherwise the primitive on the five
rows would be a multiple of \(v\), which would force \(T=0\).
Distinct dirty clocks thus allow at most two completions.
The two-mask affine test needs at least one of the fourth,
fifth or sixth proper heads to vanish. We verify that
condition separately in each order of debuts.

### Clock \(1\) sixth

The original no-completion, one-masked-completion, and
two-masked-completion sixth equations are genuine physical
equations with the actual sixth label now \(1\).
The replay makes this substitution at the fixed split
primes \(3203,4253\) for every interior first-five role.
It does not substitute \(1\) for a free completed clock,
and it does not assume the sixth head integral.
In the one-mask integrality test we use the complete
degree-four bound for \(G_iH_j-H_iG_j\), where
\(G_i,H_i\) are the two quadratic sixth determinants.
The interior-only cancellation of the degree-four term is
not assumed. Taking the degree-four coefficient
is valid even for a polynomial whose leading term
specializes to zero. The other exact sixth equations
and degree bounds are unchanged.

If the sixth head vanishes, the required two-mask
condition holds. If it is live, the class at \(1\)
cannot be an ordinarily weighted exterior singleton:
such a singleton is itself the actual weighted
debut and \(F_7\), containing the sixth head, is
zero at every actual weighted row.
Two completed masked pairs mean at least two of
the seven dirty pairs are unweighted. At most
five dirty pairs can then carry an ordinary
weight. The eight distinct ordinary weights
therefore include at least three weighted exterior
singletons.
If the class at \(1\) has live head, at most one
such singleton is at an endpoint, the origin.
At least two are interior, and only one interior
proper label is still to debut. Since the first
three heads are live, one of the fourth and fifth
interior heads must vanish. This verifies the
two-mask condition without a terminal restriction.

### Clock \(1\) seventh

All first six proper labels are the six interior
nodes. The three original sixth computations
use exactly these labels; no other proper class
has debuted yet. Their equations are the same
in this order even if the literal terminal row
is not at \(1\).
With two masked completions there are at least
three weighted exterior singletons as above,
at most two of them at endpoints. At least
one is interior. The first three heads are live,
so one of the fourth, fifth or sixth heads is zero,
as required by the original two-mask test.

The first-five, sixth, and seventh cases exhaust the
possible proper debut positions of \(1\).

## Replay

The wrapper checks the pinned one-exterior base
and the one-mask and two-mask source extensions.
It changes the sixth role to \(1\) and, for the
one-mask integrality check, uses the degree-four
coefficient described above. Both arithmetic
modes run the resulting exact endpoint tests.
The verified first-five and all-interior sixth
cases are pinned inputs. There is no change
to the unrestricted real stage bound and no
claim of a Lean-native proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
