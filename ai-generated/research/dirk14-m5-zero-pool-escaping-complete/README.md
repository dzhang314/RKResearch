# Original real DIRK14 M5 (2,2) zero pools: the fourth space must be invariant

**Theorem (scoped).** In an original real ordinary width-19
DIRK tableau of order 14 with full-\(E_{11}\) and the true
\(M_5\) double gain \(E_8\to E_9\), assume reverse and
forward invariant core dimensions \((k,z)=(2,2)\)
and every numerical \(q\)-pool zero.
Then necessarily
\[
                       f_5=4,\qquad f_4=2,\qquad F_4=U_f.
\]
In particular the **escaping** fourth is completely
excluded in this zero-pool rank cell, including
the actual unmatched fixed-grid overlap.
The remaining invariant fourth is not ruled out.
No nonzero-pool \(M_5\) case, other rank pair or other
gain placement is excluded here. The unrestricted
real interval remains 19–21.

## 1. Physical and rank dispatch

The
[original full-\(E_{11}\) dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
binds all uses below to the original tableau's
\(C(2)\), literal terminal at one, \(Ae_s=0\), genuine
\(D_1,D_2=0\), exact \(M_5\) ranks, and its true
forward/reverse strips. In this cell \(F_4\) and \(F_5\)
have caps of dimensions three and four, respectively,
and the true lower pure ranks grow strictly from
\(f_3=1\). The only possibilities are
\((f_4,f_5)=(2,3),(2,4),(3,4)\).
The [unsaturated fifth proof](../dirk14-m5-two-two-zero-pool-unsaturated-exclusion/README.md)
excludes \(f_5=3\). The
[full fourth proof](../dirk14-m5-two-two-zero-pool-full-fourth-exclusion/README.md)
excludes \(f_4=3\) independently of the fourth reverse
roof. Thus the only remaining rank pair is \((2,4)\).

If \(F_4\ne U_f\), the true ingress of the
[escaping disjoint proof](../dirk14-m5-two-two-zero-pool-escaping-disjoint-exclusion/README.md)
makes \(h\) clock-local, proves \(hw=0\) and excludes
pointwise \(U_f/w\) disjointness.
In a surviving overlap \(h\) has just one nonzero
amplitude, so the overlap is on its \(h=0\) complement
in the actual second pure direction \(Z\).
The clock \(\tau\) of that direction may coincide
with the mask clock; the proofs separate its physical
\(h=0\) rows, not only its numeric label.

## 2. Complete dispatch of the escaping overlap

* If \(G(\tau)\ne0\), apply the
  [complete off-grid exclusion](../dirk14-m5-offgrid-overlap-complete/README.md).
  Its genuine grade-nine localized head forces
  \(M_4=U_r\), and the virtual half-clock proof
  excludes every discarded-correction chronology.
  This includes a preterminal numeric clock 1, with
  the literal terminal kept separate.
* If \(G(\tau)=0\) and \(M_4=U_r\), apply the
  [matched-roof exclusion](../dirk14-m5-zero-pool-escaping-matched-roof-exclusion/README.md).
  Its clock-local greedy trace and reverse shear
  do not assume numerical trace is literal classes.
* Suppose \(G(\tau)=0\) and \(M_4\ne U_r\).
  The [local classification](../dirk14-m5-zero-pool-escaping-grid-escape-classification/README.md)
  proves \(bw,bU_f\in U_r\), node-local true \(d=D_3\),
  and reduces the physical local square to
  \(v^2-P(\tau)v=\kappa Z\).
  If \(\kappa\ne0\), the three-amplitude case is
  impossible by paid ordinary and genuine grade-nine
  signed reads; any surviving geometry has
  \(Zv\in E_9\setminus D_\infty\).
  If \(\kappa=0\), the two sides \(v=0,P(\tau)\) are
  distinct, and:
  - a constant \(Z\) on the \(P(\tau)\)-side is
    incompatible with true overlap;
  - constant \(Z\) on the zero side with variation
    on the \(P(\tau)\)-side forces \(Z=0\) on the zero
    side, and is excluded by its own causal forward
    quartic argument, through grade eight only;
  - variation on both sides gives the true localized
    \(Zv\in E_9\setminus D_\infty\).
  Thus in the only two remaining local geometries
  the grade-nine product genuinely detects a reverse
  axis at \(\tau\) independent of \(d\).
  Neither geometry establishes \(E_9=D_\infty\);
  its extra axis advance pays only \(N\ell\in M_6\).

  In both genuine escapes the same actual local
  numerical quotient and shear of the classification
  give one ordinary receiver per grid clock. The
  inverse \(\theta=1-\tau\) is one of the six proper
  inverse grid knots or 1, never inverse zero.
  If its ordinal position is one of the first three
  proper retained reverse receivers, the
  [early-\(\theta\) exclusion](../dirk14-m5-zero-pool-grid-escape-early-theta-exclusion/README.md)
  uses genuine causal local repairs preserving
  quadratic headed reads. Every remaining proper
  placement and weighted-origin value
  \(\theta=1\) is covered by the
  [late-\(\theta\) exclusion](../dirk14-m5-zero-pool-grid-escape-late-theta-exclusion/README.md).
  It retains the actual two quadratic correction
  parameters and removes exactly the known impossible
  \(B_i=B_j=0\) intersections in the resulting
  Sylvester system. The distinction between actual
  raw and retained receivers is unchanged.

These are exhaustive alternative decisions for the
escaping fourth. The invariant fourth remains an
original-tableau case, not a degenerate instance of
either late or early correction proof.

## 3. Reproduce

```sh
bash replay.sh
lean -j1 M5ZeroPoolEscapingJoin.lean
sha256sum -c SHA256SUMS
```

The join introduces no additional scalar determinant.
The runner checks every direct mathematical pin,
then replays the canonical off-grid input and the
three independently checked unmatched endpoints.
It supports the same split-root environment as those
packets. The new module checks the elementary integer
rank census and ordinal split only. The actual
physical joins above are mathematical proofs.
