# Native Lean certificate: ordinary DIRK12 in nineteen stages

The theorem
\(\mathtt{RKResearch.Certified.DIRK12FactorialNineteenFlag.exists\_exact\_factorial}\)
constructs a lower-triangular 19-stage tableau over every **nontrivial
commutative ring** in which \(12!\) is a unit. It proves
\(\operatorname{HasOrder}(12)\) and the negation of
\(\operatorname{HasOrder}(13)\) for the same literal tableau. The first
diagonal coefficient is zero and \(60 A_{22}=1\) (one-based indexing), so
this is genuinely implicit with nonconstant diagonal. The theorem makes no
claim that 19 is a stage minimum.

The data module is generated from \(\mathtt{tableau19.json}\), pinned by
\(\mathtt{tableau\mbox{-}source.sha256}\). The common integer denominator is
\(D=16907942895782400000\); its divisibility by \((12!)^5\) and
nondivisibility by \((12!)^4\) are separate kernel checks. The integer
defect flags in grades 0 through 11 have generated basis sizes
\(0,0,0,1,2,4,7,11,13,15,16,17\). Kernel checks verify the actual
integer row sums, scaled scalar moments, primitive-defect memberships,
two degree-raising actions, paid Hadamard products, and annihilation by
the actual weight vector. Quotient coordinates are used only in the
certificate search: integer membership equalities suffice in
\(\mathtt{ScaledIntegerFlagReplay.transport}\), and their pivot scales need
not be units in the target ring. The generic rooted-tree induction hence
covers all rooted order conditions through 12; this is not a finite-field
test or an enumeration trusted by Lean.

For order 13 the witness uses the 13-node bush and the mixed Butcher
product of the 3- and 10-node bushes. For either tree \(t\), write
\[
E(t)=t!\,(D\mathbf b)\mathbin{\cdot}\mathbf{\Phi}_t(DA)-D^{13}.
\]
The kernel checks
\[
139676866560 E(\text{bush})=496733 D^{13},\qquad
27935373312 E(\text{mixed})=-485825 D^{13}.
\]
If both vanish in the target, the unit \(D^{13}\) annihilates neither
integer factor unless that factor is zero. The integer Bézout identity
\[
(-208128)496733+(-212801)(-485825)=1
\]
then contradicts nontriviality. This argument does not require either
individual next-order defect to be a unit. The independent arithmetic
packet also reports a different pair, the bush and the tall tree.

From this directory, use \(\mathtt{bash\ replay\mbox{-}native.sh}\) to
regenerate and compare the literal data, build the listed modules in
dependency order (the generic transport is the one used at width 20),
and run the [typed import audit](native-type-audit-4.36.0.txt). The separate
import passed on rebuilt native modules. Verified with Lean **4.36.0** and Mathlib
\(\mathtt{fc4f59e577feb1a4956671bc04ac18aaaf8cd842}\). The concrete
Mathlib-dependent certificate has not been tested on the other releases.
The audited theorem uses only \(\mathtt{propext}\),
\(\mathtt{Classical.choice}\), and \(\mathtt{Quot.sound}\); the concrete
arithmetic is checked by the kernel, not an external evaluator axiom.

The separate [Init-only arithmetic checks](portable-arithmetic.lean) for
the denominator and the two coprimality arguments passed Lean 4.34.1,
4.35.0, 4.36.0, and 4.37.0-rc1. See the [transcript](portable-arithmetic.txt).
That portability check does not include the Mathlib-dependent order proof.
