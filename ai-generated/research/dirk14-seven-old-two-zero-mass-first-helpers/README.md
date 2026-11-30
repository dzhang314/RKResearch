# An exact order-eight real 20-stage method with two physical zero helpers

This is a new literal 7+13 DIRK architecture:
a [moved degree-four seven-old bank](../dirk14-seven-old-two-proper-repeats-p4/README.md),
two **first-forward late rows of zero output weight**,
and eleven later active rows. It produces a real
20-stage tableau of exact ordinary order eight, with
a 13-site signed scalar rule integrating degree thirteen.
It is not a DIRK14 upper and does not improve that width
bound. It differs from the width-21 scheme, where all
late weights are live and the old rank has only one
restore mode.

## Literal helper action, not diagonal conjugation

In the seven old coordinates let \(D\) be the actual
independent degree-four decoder; let \(\sigma_i\),
\(i=0,1,2\), be the three exact size-six deviations,
which are spanned by
\[
   X^5-D(c^5),\qquad D(Ac^4-c^5/5),\qquad D(A(ch)).
\]
All three and their primitives vanish at the weighted old
copies \(c=0,1\). Use the literal late rule
\[
          (Av)_L=E J_c D(v_o)+N(v_L-E D(v_o)).
\]
The first two late clocks are exactly \(1/5,2/5\).
Their rows of \(N\) are zero, and their output weights are
exactly zero. They are actual physical rows, supplying
nonzero restore evaluations. Their respective true
size-seven deviations have rank two. The next clock
\(3/5\) solves all three restore equations on those two
donors and self. The evaluation matrix of \(\sigma\)
on these first three clocks is live. Each further
row uses its self tap \(1-c\) and the same three initial
donors to restore the three modes. These are raw row
solves; the two zero weights are never used as divisors.

All late stages are pure through size six; all *active*
late stages are pure through size seven. Consequently
every ordinary rooted condition through fourteen whose
root children have size at most six is already paid:
each child primitive is pure at every weighted stage,
and the remaining product is integrated exactly by the
degree-thirteen scalar rule. This is a genuine shallow
root family, not every order-fourteen condition.

## Scalar sites and raw first primitive

The initial twelve scalar sites are the two old copies,
\(3/5\), and \(k/20\) for
\(k=1,2,3,5,6,7,9,13,15\). With their monic hull \(M\),
choose the thirteenth as
\(\int_0^1 X M(X)\,dX/\int_0^1 M(X)\,dX\).
The denominator, all site separations and the thirteen
cardinal-integral weights are checked exactly. The
fourteenth scalar moment is exact because the full
monic hull integrates to zero.

For all later late columns outside the first three
restore donors, the diagonal \(1-c\) makes the true
raw \(D_0=N^T b_L-b_L(1-c)\) zero there. Exact scalar
integration by parts and the weighted restores give
\(D_0\cdot\sigma_i=0\) on the three basis modes.
Their live first-three evaluation matrix forces \(D_0=0\)
also on those coordinates, including the two original
zero-mass helpers. The replay verifies the actual
full-tableau identity \(b^TA=b^T(1-c)\) on all
twenty original input columns.

The sole additional order-eight form is the unary primitive
of a size-seven child. The true first primitive identity
reduces its weighted test to degree-one padding of the
already pure weighted child. All **200** ordinary rooted
checks through eight are independently verified on the
literal original rows. The exact mixed order-nine witness
\(63 b^T[c\odot A(c^6)]-1\) is nonzero. Further high
adjoint constraints, including the full order-nine
problem on moving \(N\), are not implicit in these checks.

    python3 -B replay.py
    sha256sum -c SHA256SUMS
