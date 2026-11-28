# Native exact order and the two-literal local-ring bound

The rooted-order proof for the actual [late-zero tableau](tableau17-late-zero.json)
is now checked end to end. The Lean declaration
`RKResearch.Certified.DIRK12LateZeroSeventeenFlag.exists_exact_localization`
specializes that literal to every nonzero commutative ring inverting
its coefficient denominator. It proves ordinary lower triangularity,
the diagonal identities $A_{00}=0$ and $24 A_{11}=1$, and exact order
twelve.

The integer replay uses the reviewed `ScaledIntegerFlagReplay` criterion.
The generated basis grades have dimensions `[0,0,0,1,2,3,5,8,11,13,14,15]`.
The order-13 obstruction uses the bush and mixed tree, with reduced
defect numerators $1122346847$ and $-672994403$. Their integer
combination is
$$
125639985\cdot1122346847+209528698\cdot(-672994403)=1 .
$$
The scaled identities, not merely the numerator arithmetic, are
checked. This makes exactness survive even in the presence of zero
divisors.

The separate endpoint
`RKResearch.Certified.DIRK12LateZeroLocalPortfolio.exact17`
combines this with the previous rational 17-stage witness. It proves
existence of an exact order-12 tableau over every local coefficient
ring in which $12!$ and $13\cdot17\cdot23$ are units. In particular
this includes local rings of residual characteristics 19 and 151
without a Henselian assumption. It does not claim a single tableau
for all such local rings, or apply the local-ring unit argument to
arbitrary rings.

Run `bash replay-native.sh` here to regenerate and compare the literal
flag data, build the proof shards, and check a fresh typed import
against the full local-ring statement. The complete Lean proof was
checked on pinned **Lean 4.36.0**, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with only the standard
Lean axioms. The separate Init-only denominator and Bézout file
also passed **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1**. The latter
are arithmetic checks, not cross-version builds of the Mathlib
proof.
