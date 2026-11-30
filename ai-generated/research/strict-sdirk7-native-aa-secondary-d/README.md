# Native stripped symmetric Legendre contact for actual strict SDIRK7 A/A

The complete arithmetic proof uses a primitive symmetric
polynomial \(D(S,W,z)\) with \(S=u+v,\ W=uv\). This packet binds
its exact \((11,11,11)\)-degree coefficient data to the *raw*
doubled Legendre contact from the original guarded
\(\operatorname{HasOrder} 7\) tableau. It uses neither a global
cross-bank distinctness premise nor the order of a reverse method.

The checker verifies the full polynomial identity
\[
 D_{\rm raw}(z,u,v)
   =32\,u^3v^3\kappa(u)\kappa(v)d(u)d(v)\,D(u+v,uv,z).
\]
Here \(\kappa(t)=1+2t-t^2\) and \(d(t)=2H_t(1)\) are the literal
arithmetic first-pair seed and doubled normalizer. The exact
generator compares with the normalized \(D\) in the
[complete written proof](../strict-sdirk7-eight-complete/README.md)
and checks its 897 nonzero terms. The Lean front checks every
integer coefficient of the difference in three variables.
It is not a sample, determinant pivot, or real-root test.
The same complete identity holds before assuming any of the
stripped factors are nonzero.

`coeffTrivMap` adds a third layer to the generic Horner
evaluation in the [primary projection](../strict-sdirk7-native-aa-primary/README.md).
The raw check uses the original doubled arithmetic polynomial
and both Legendre orientations. Native `raw_program_ring`
from the four-sum packet is its exact field binding. The only
factors removed at an actual tableau are the derived
nonzero strides, the two literal nonzero first-pair seeds
and the two literal nonzero normalizers. In particular,
`aa_legendre_guard_ne_zero` proves the cancellation from
the actual ingress; it does not take \(\kappa\) or \(d\) as
extra arithmetic premises.

The inspected scope of
`actual_guarded_AA_secondary_d_of_literal_coefficients` is
the same visible all-live A/A chart and literal seed/stride
hypotheses as the [A/A ingress](../strict-sdirk7-native-aa-ingress/README.md).
Its one explicit arithmetic premise is
`secondaryCoeffPassed = true`, and its only axioms are
`propext`, `Classical.choice`, `Quot.sound`.
`SDIRKSevenAASecondaryDCompiled` is the optional isolated
`native_decide` leaf. Its convenient actual corollary
adds precisely that one named finite axiom.
There is no claim about the secondary H resultant, a leading
coefficient of Q, or the unrestricted stage lower bound here.

## Replay

```sh
sha256sum -c manifest.sha256
python3 -B generate-secondary-d.py .. --verify SDIRKSevenAASecondaryDData.lean
```
Requires Python 3, SymPy and python-flint 0.9, the adjacent
A/A ingress and the complete proof dependencies. Stock order:
`SDIRKSevenAASecondaryDData`,
`SDIRKSevenAASecondaryDProgram`, optionally
`SDIRKSevenAASecondaryDCompiled`. Direct upstream stock
is `SDIRKSevenAAPrimaryCoeffProgram`. Native order:
`SDIRKSevenAATrivEval`, `SDIRKSevenAASecondaryDBinding`,
optionally `SDIRKSevenAASecondaryDEndpoint`; the preceding
`SDIRKSevenAACoeffEval` is the native upstream entry.
Verified directly with Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The optional stock coefficient check took about \(0.6\) seconds
and the final actual binding about \(10\) seconds wall.
