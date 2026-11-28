# Native Lean certificate for the literal eighteen-stage DIRK12

The theorem
\(\mathtt{RKResearch.Certified.DIRK12RationalEighteenFlag.exists\_exact\_localization}\)
constructs a lower-triangular tableau of width 18 over a nontrivial
commutative ring \(R\) in which the following integer is a unit:
\[
D=349241073553308482762149533600000000000.
\]
It proves \(\operatorname{HasOrder}(12)\) and
\(\neg\operatorname{HasOrder}(13)\) for the same matrix and weights,
with \(A_{00}=0\) and \(60A_{11}=1\) (zero-based indexing).
Thus this is genuinely ordinary DIRK, not ERK or a common-diagonal
method. There is no characteristic, field, ordering, or reduced-ring
assumption beyond the nontriviality and the single unit hypothesis.
The exact factorization of \(D\) is also kernel-checked. This is the
arithmetic scope of the literal, not a \(12!\)-only stage upper.

The structural replay reuses the generic
\(\mathtt{ScaledIntegerFlagReplay}\) already checked at width 20.
The literal integer matrix \(DA\), weights \(D\mathbf b\), and
graded flag bases are generated from \(\mathtt{tableau18.json}\).
The flag sizes for grades 0 through 11 are
\[
0,0,0,1,2,4,7,10,12,14,15,16.
\]
The kernel checks literal row sums, scalar moments,
primitive defect membership, the two raising actions, paid
coordinatewise products, and literal annihilation of the flags
by \(D\mathbf b\). Nonunit pivot scales are only used over
\(\mathbb Q\) to derive integer identities; they are not inverted
in \(R\). The generic rooted-tree induction and integer transport
prove all conditions through order twelve. This is not an imported
claim about the scalar fit or about the Python enumeration.

For either of two size-thirteen trees \(t\), put
\[
E(t)=t!\,(D\mathbf b)\cdot\mathbf{\Phi}_t(DA)-D^{13}.
\]
These are the thirteenth bush and the mixed Butcher product
of the size-three and size-ten bushes, respectively of density
13 and 130. The kernel checks
\[
246343680\,E(\text{bush})=67D^{13},\qquad
1034643456\,E(\text{mixed})=-1003D^{13}.
\]
If both order-thirteen conditions held over \(R\),
the left sides would be zero. Cancellation of the unit
\(D^{13}\) and the integer identity
\((-494)\cdot67+(-33)\cdot(-1003)=1\) would give \(0=1\).
In particular neither single next defect is required to be a unit.

Run \(\mathtt{bash\ replay\mbox{-}native.sh}\) here to regenerate
the data, build in dependency order, and replay the independent
imported type check. Verified with Lean **4.36.0** and Mathlib
\(\mathtt{fc4f59e577feb1a4956671bc04ac18aaaf8cd842}\).
The Mathlib-dependent theorem has not been tested on the other
Lean releases. Its audited axioms are only
\(\mathtt{propext}\), \(\mathtt{Classical.choice}\), and
\(\mathtt{Quot.sound}\).

The independent cold rebuild regenerated the integer flags and compiled all six modules; see the [typed import audit](native-type-audit-4.36.0.txt).
