# Native secondary H and the actual generic strict SDIRK7 A/A spectral state

This packet establishes the exact secondary projection in the
guarded actual A/A chart of the
[complete written proof](../strict-sdirk7-eight-complete/README.md).
It uses a 3-by-3 determinant rather than directly expanding the
original 14-by-14 fixed-size Sylvester determinant. It deliberately
keeps the leading-degree-drop branch explicit in Lean. No unrestricted
native stage lower bound or joint spectral fiber exclusion is claimed.

## Nine division-free steps

Use \(S=u+v,\ W=uv\) and the already checked exact
\(Q(S,W,z)=\sum_{j=0}^3 q_j W^j\),
\(D(S,W,z)=\sum_{j=0}^{11}d_j W^j\). Put \(\ell=q_3\).
Start with the quadratic \(d_9+d_{10}W+d_{11}W^2\) and running
factor \(\alpha=1\). At each remaining coefficient \(d_j\), in order
\(j=8,\ldots,0\), update the coefficient triple
\((a,b,c)\) and the running factor by
\[
 (a,b,c,\alpha)
 \longmapsto
       \bigl(\alpha\ell d_j-cq_0,\ 
             \ell a-cq_1,\ 
             \ell b-cq_2,\ 
             \alpha\ell\bigr).
\]
At a true root of \(Q\), the new quadratic value is
\(\ell W\) times the preceding value plus \(\alpha\ell d_j\).
Thus the final quadratic \(T\) has true value
\(\ell^9D(S,W,z)\); this calculation uses no inverse, including
at \(\ell=0\). Lean checks the induction over the remaining
coefficient list and the exact split of the 12 literal coefficients.

Consider the cubic-list Bézout determinant on \(Q,T\), padding
\(T\) by one zero cubic coefficient. Exact integer arithmetic gives
\[
    \det B_{\rm ez}(Q,T)=-1024\ell^{19}H(S,z).
\]
The right-hand \(H\) is the same primitive bidegree-\((33,92)\)
polynomial of 3101 nonzero terms as in the written argument.
The independent generator checks the **whole** polynomial identity;
the exact left determinant has 6977 nonzero coefficients of
bidegree at most \((33,206)\). The optional Lean arithmetic
leaf checks every integer coefficient of that full difference,
including zeros, using the independent generic coefficient-list
evaluator. It is not a pointwise sample or a modular resultant guess.

At the actual product \(W\), \(Q\) and \(D\) vanish. The actual
quadratic \(T\) also vanishes. The checked cubic-list Bézout
lemma annihilates the determinant without using a nonzero
cubic leader. Only on the explicit \(\ell\ne0\) branch do we
cancel the factor and obtain \(H(S,z)=0\). No division by
a \(W\) minor, a middle clock, a sign of the horizon, or a
Sylvester leading denominator is used in this step.

## Exact native scope

`actual_guarded_AA_spectral_ingress_of_replays` starts from
the original `HasOrder 7` tableau with all the stated common
diagonal, visible all-live A/A, border-seed, and spacing guards
of the [A/A ingress](../strict-sdirk7-native-aa-ingress/README.md).
It gives the normalized \(D=0\), \(F(S,z)=0\), \(S\notin\{0,1,3,4\}\),
and the honest split \(\ell(z)=0\) or \(H(S,z)=0\).
It introduces no new assumptions of cross-bank clock separation
or reversed ordinary order. Its four explicit finite premises
are the literal primary, four-sum, D, and H Booleans. Its axioms
are exactly `propext`, `Classical.choice`, and `Quot.sound`.
For the H conclusion alone, the optional
`SDIRKSevenAASecondaryHActualCompiled` adds exactly the two
named arithmetic compiler leaves for D and H.

The [separate small degree-drop proof](../strict-sdirk7-eight-real-aa-zero-q-leader/README.md)
excludes the retained \(\ell=0\) case mathematically by an
independent rank-54 exact unit calculation, **not yet by a
native Lean lift**. No positivity or sign of \(\ell\) is
assumed here. The larger joint \(F,H\) finite algebra and the
remaining geometric guards still need their own native work.

## Replay

```sh
sha256sum -c manifest.sha256
python3 -B generate-secondary-h.py .. --verify SDIRKSevenAASecondaryHData.lean
```
The independent program uses Python 3, SymPy, and python-flint
0.9 with the adjacent A/A ingress and complete-proof sources.

Stock build order:
`SDIRKSevenAASecondaryHData`, `SDIRKSevenAASecondaryHProgram`,
optionally `SDIRKSevenAASecondaryHCompiled`.
Its direct upstream stock module is
`SDIRKSevenAASecondaryDProgram`. Native build order:
`SDIRKSevenAASecondaryHMap`, `SDIRKSevenAASecondaryHActual`,
`SDIRKSevenAAGenericSpectralIngress`, and optionally
`SDIRKSevenAASecondaryHActualCompiled`.
The direct upstream native modules are
`SDIRKSevenAASecondaryDBinding`, `SDIRKSevenAAPrimaryIdentity`
and `SDIRKSevenAAFourActual`; the optional D compiler leaf is
imported only by the optional H conclusion.

Verified with Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in bounded
single-thread direct checks. The optional stock coefficient
check took about 16.4 seconds wall; the native map,
actual H, spectral ingress, and optional native endpoint
took about 1.9, 4.7, 1.2, and 1.0 seconds, respectively.
