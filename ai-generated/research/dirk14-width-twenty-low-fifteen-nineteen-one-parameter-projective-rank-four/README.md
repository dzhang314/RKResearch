# Projective one-parameter screen for the two rank-four weighted-zero reductions

Use the normalized real width-twenty DIRK14 seven-pair window with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\). Consider either of these original rank-four configurations:

1. Exactly eight distinct ordinary weighted clocks, one at zero in a separate actual class, with the literal first class unweighted.
2. Nine ordinary weights giving eight numerical clocks, with the repeated proper clock carrying a noncancelling pool.

In both cases the eight numerical ordinary support clocks are zero and the seven nonzero roots of \(W_\theta=J_7+\theta J_6\). Suppose the group of the proper hull over \(K=\mathbb Q(\theta)\) is transitive on ordered tuples of four distinct roots (in particular \(S_7\) or \(A_7\)). Then **neither configuration is possible for rational \(\theta\)**. More generally the proof excludes a real parameter with this Galois premise if it has a place at either \(17\) or \(19\) where the projective residue \([1:\theta]\) is over the prime field. This is not the weighted-literal-origin rank-five case.

## 1. Projective roles and the necessary values

In either characteristic \(p=17,19\), the full list of primitive univariate reductions of the proper hull is
\[
                  J_7+tJ_6\quad(t\in\mathbb F_p),\qquad J_6 .
\tag{1}
\]
The last corresponds to a nonintegral parameter using the scaled polynomial \(W_\theta/\theta\). The [projective lift argument](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-projective-seventeen/README.md#1-primitive-projective-reduction-and-lifts-of-finite-residue-roots) applies verbatim to degree seven: under homogeneous factorization, a nonintegral actual root reduces to infinity. Any finite residue root in (1) has an integral actual lift, and four distinct finite residue roots have distinct lifts. Finding one nonzero witness on four ordered nonzero residue roots therefore suffices. Precompose the valuation on the splitting field by the automorphism sending the actual four roles to lifts of that witness. For the sparse-v case the role distinguished as the repeated proper clock is to be sent to the distinguished residue role. No numerical root order or actual stage order is changed.

For the separate weighted-zero configuration use the [proper-only fourth determinant](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-separate-weighted-zero/README.md). Its appropriate residual values on the four chosen proper roots are
\[
             v_r=\left[\mathcal J\!\left(x\frac{W_\theta(x)}{x-r}\right)(1)\right]^{-1},
\tag{2}
\]
up to one common nonzero scalar. The \(x\) accounts for the weighted zero node in the interpolation factors. A scaled nonmonic hull in (2) multiplies all the resulting \(v_r\) by the same inverse scalar, preserving the residual line and the vanishing of the fourth determinant. This allows evaluation in (1) without reducing any ordinary weight at zero, and without any division by a difference of omitted nodes. Synthetic division by the linear factor and primitive evaluation commute with reduction on chosen integral roots. The witnesses check four distinct nonzero role residues and unit denominators in (2) and in the fixed role computations.

For the repeated proper clock use the [sparse-v factor identity](../dirk14-width-twenty-low-fifteen-nineteen-nine-weights-repeated-proper-clock-sparse-v/README.md): the homogeneous role product \(e^{11}\mathcal A(\tau/e,a/e,t/e)\mathcal H(\tau/e,a/e,t/e)\) must vanish, where \(\tau\) is the repeated proper, \(a,t\) are the two other first-three proper clocks and \(e\) is the fourth. This has **no ordinary weight denominator** at any root. The required two unequal physical residual values at \(\tau\) were used in the true sparse-v trace before reduction, not imposed on the characteristic-\(p\) weights.

## 2. Exhaustive projective finite witnesses

For every residue hull in (1) the replay factors its polynomial over the prime field, and over a splitting extension of the requisite degree. It verifies the linear factors with multiplicity. It then finds:
* in the separate-zero configuration, a four-node witness with a nonzero fourth determinant, using the right side of (2);
* in the sparse-v configuration, four nodes at which both factors \(\mathcal A,\mathcal H\) are nonzero.

Both modes cover all \(18\) projective points at \(17\) and all \(20\) at \(19\), and agree on their two witness digests at each prime. In the separate-zero mode the witness determinant is checked with cleared equations or with the actual normalized finite fourth residuals. In the sparse-v mode the explicit factors are checked, and the direct mode also evaluates the defining sparse \(3\)-column determinant. In each case the transported actual necessary vanishing would contradict the nonzero witness. Every rational \(\theta\), whether integral or not at the checked prime, reduces projectively to one of (1).

## 3. Consequence for the normalized weight-count dispatch

The [nine-weight dispatch](../dirk14-width-twenty-low-fifteen-nineteen-nine-weights-cancelling-pool-complete/README.md) excludes cancelling pools and seven numerical pools. At an eight-pool repetition with nonzero pool, a repetition at zero reduces by a valid concentration to case 1, while an off-zero repetition is case 2 directly. Nine distinct ordinary clocks are covered by the separate [projective-nine screen](../dirk14-width-twenty-low-fifteen-nineteen-nine-distinct-projective-nineteen/README.md). Consequently, throughout this shared normalized rank window, any nine-weight tableau with rational pooled support hull would have a proper-root Galois group **not** transitive on ordered four-tuples. This combines the eight-proper-root and seven-proper-root group hypotheses only in their corresponding count cases.

For the eight-weight rank-four mask, [eight distinct nonzero weights](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-projective-seventeen/README.md) and the present separate-zero case similarly leave only rational hulls with a failure of four-transitivity. None of these conclusions classifies exceptional Galois groups, handles algebraic parameters without suitable residue places, or changes the unrestricted twenty-stage question. The general eight-weight **rank-five** case with weighted literal origin is not claimed here.

## Replay

The executable reuses the pinned extension-field fourth engine and the pinned sparse-v factor identity. Their relevant arithmetic is replayed on all projective one-parameter reductions. This is a written proof with exact arithmetic, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
