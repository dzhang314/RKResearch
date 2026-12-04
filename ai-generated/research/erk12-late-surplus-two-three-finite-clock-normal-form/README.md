# Changing the second stage without changing order: a finite-clock normal form

**Chart consequence.** Every real nineteen-stage order-twelve method
in the late-surplus full-spread one-adjoint-escape \((2,3)\) chart
can be converted into a real nineteen-stage order-twelve explicit
tableau with clock vector in a fixed **finite set of algebraic
vectors**. Except possibly for a matched copy at stage 18, only
\(c_2\) is changed. We do **not** claim the actual clock vectors
before the change form a finite set, that all tableaux lie in one
orbit, that the normalized coefficient matrices are algebraic or
finite, or that any such method exists. The useful statement for
nonexistence is that a candidate with arbitrary second clock implies
one with normalized clocks. The transformations below preserve
strict explicitness and ordinary order, rather than sorting or
identifying stages by their abscissae.

Two elementary change-of-coordinates results do the work. In both,
matrices act on stage columns, and \(\mathbf b^\top\) is the output
row. The statements below are over the reals; they also hold over
characteristic-zero fields with the displayed nonzero divisors.
The powers of \(\mathbf c\) are componentwise.

## A single stage violating the quadratic stage condition

Let a strictly explicit tableau have ordinary rooted-tree order
at least \(p\ge3\). Suppose \(c_2=\theta\ne0\) and
\[
 \mathbf d\coloneqq A\mathbf c-\tfrac12\mathbf c^{\odot2}
                 =-\tfrac12\theta^2\mathbf e_2.
\]
Choose any \(\theta'\ne0\), put \(\rho=\theta'/\theta\), and
define \(S\mathbf v=\mathbf v+(\rho-1)(v_2-v_1)\mathbf e_2\).
Then \(A'=SAS^{-1}\), \(\mathbf b'^\top=\mathbf b^\top S^{-1}\)
have order at least \(p\). Their clock vector differs only in
\(c'_2=\theta'\); in fact \(\mathbf b'=\mathbf b\) because
\(\mathbf b^\top\mathbf d=0\) implies \(b_2=0\).
The diagonal of \(S\) is nonzero and \(S\) is lower triangular
with \(S\mathbf1=\mathbf1\), so \(A'\) remains strictly explicit.

To prove order, associate to a rooted tree its usual stage weight
and its exact scalar polynomial: the one-vertex tree gives
\((\mathbf1,1)\), extension acts as \((A,J)\) where \(J\) is
integration from zero to \(X\), and rooted sum is entrywise
multiplication in the first component and polynomial multiplication
in the second. At grade \(m\) take the span of the pairs through
\(m\), with grade meaning the number of vertices minus one.
The output condition is \(\mathbf b^\top\mathbf v=\int_0^1 q\)
for each pair \((\mathbf v,q)\) through grade \(p-1\). In
particular \((\mathbf e_2,0)\) is a genuine grade-two linear
combination, by the formula for \(\mathbf d\).

Pull the new columns back by \(S^{-1}\). Extension becomes exactly
\(A\), and direct multiplication gives
\[
 S^{-1}\big((S\mathbf v)\odot(S\mathbf w)\big)
 =\mathbf v\odot\mathbf w+
        (\rho-1)(v_2-v_1)(w_2-w_1)\mathbf e_2.                  \tag{1}
\]
A grade-zero argument is constant, making the correction zero.
With two positive-grade arguments their combined grade is at
least two, when the correction is already available with scalar
model zero. Induction by extension and rooted sum therefore realizes
every pulled-back new pair in the old span through the same grade,
with the **same scalar model**. The established ordinary order
gives the result. In the new tableau the quadratic defect is
\(-(\theta')^2\mathbf e_2/2\); applying the inverse transformation
proves equality of all these filtered spans after transport.

## A second copy, with the last stage compensating the highest-grade product

More generally let \(2<j<s\), \(p\ge4\). Suppose that \(c_2=c_j=\theta\ne0\),
that \(c_s=\beta,\ b_s\ne0\), and that
\[
 \mathbf d=-\tfrac12\theta^2(\mathbf e_2+\mathbf e_j).
\]
Assume the old stage weight vectors at 2 and \(j\) agree on all
rooted trees through grade \(p-3\). For any \(\theta'\ne0,\beta\),
define \(\rho=\theta'/\theta\) and
\[
 \tau\coloneqq-
    \frac{(\theta'-\theta)b_j}{(\beta-\theta')b_s},\qquad
 S\mathbf v\coloneqq\mathbf v+
  (\rho-1)(v_2-v_1)(\mathbf e_2+\mathbf e_j)
                     +\tau(v_j-v_2)\mathbf e_s .
\]
Then \(SAS^{-1},\mathbf b^\top S^{-1}\) have order at least \(p\)
and the same clocks except that both 2 and \(j\) are at \(\theta'\).
Again \(S\) is invertible lower triangular and fixes \(\mathbf1\).
The pure grade-two direction is now \(\mathbf u=\mathbf e_2+\mathbf e_j\);
in particular \(\mathbf b^\top\mathbf u=0\).

When two inputs have zero \(j\)-minus-2 difference, so does their
product. Its transported product is exactly (1) with \(\mathbf u\)
in place of \(\mathbf e_2\). Thus all pairs through grade \(p-2\)
pull back to the old filtered spans, by the same induction: both
arguments of a nontrivial rooted sum then have grade at most \(p-3\).
This covers extensions used at the highest grade as well. At grade
\(p-1\) the only nontrivial product not yet treated consists of
a grade-\((p-2)\) input \(\mathbf v\) and a grade-one input,
a combination of \(\mathbf1,\mathbf c\). Constants add no correction.
For \(\mathbf c\) the exact calculation, valid for **any** \(\mathbf v\),
is
\[
\begin{aligned}
 S^{-1}\big((S\mathbf c)\odot(S\mathbf v)\big)
       -\mathbf c\odot\mathbf v
 &= (\rho-1)\theta(v_2-v_1)\mathbf u\\
 &\quad +(v_j-v_2)
       [(\theta'-\theta)\mathbf e_j+\tau(\beta-\theta')\mathbf e_s].
\end{aligned}                                                     \tag{2}
\]
The output row kills both terms, the second by the chosen \(\tau\).
All elementary weights through order \(p\) are therefore unchanged.
The top vector need not belong to the old pure span; only its
output is required. Incidentally (2) also proves
\(\mathbf b'^\top\operatorname{diag}(\mathbf c')S
=\mathbf b^\top\operatorname{diag}(\mathbf c)\) on arbitrary inputs.
Thus any original row identity \(\mathbf b^\top A
=\mathbf b^\top(I-\operatorname{diag}(\mathbf c))\) is preserved.
The single-stage case has this property as well by (1).

## Applying the changes to all remaining real \((2,3)\) clocks

The [one-free-clock theorem](../erk12-late-surplus-two-three-one-free-clock/README.md)
and its clean-hull reconstruction give a fixed finite algebraic
set for stages 3–17: every possible earlier *clean* representative
in that reconstruction occurs at stage 1 or 3–12, never at the dirty
stage 2. Stage 19 is at 1, with \(b_{19}=1/42\) by the
[terminal identity](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md);
18 repeats some stage in 1–17. Include 0 and 1 in the finite set.

If \(c_2\) belongs to that set, no change is necessary. Otherwise
its physical fibre contains only stage 2, or contains precisely
2 and 18. The [two-layer forward core](../erk12-nineteen-full-spread-r2-lower-core/README.md#2-the-two-layer-lower-head-k2)
gives \(\mathbf d\) supported at this clock with
\(\mathbf d^{\odot2}=d_2\mathbf d\). In the singleton case apply
the first construction with \(\theta'=-1\).

In the two-coordinate case the original adjoint row \(h\) in
\(\operatorname{Ann}E_9\) is supported at \(c_{18}\) with
\(h_{18}\ne0\); it kills constants. Thus it is a nonzero multiple
of \((\mathbf e_{18}-\mathbf e_2)^\top\). The stage weight vectors
agree at 2 and 18 through grade nine. In particular their quadratic
defects are equal, so the defect is exactly
\(-c_2^2(\mathbf e_2+\mathbf e_{18})/2\). All hypotheses of the
second construction hold with \(j=18,s=19,p=12,\beta=1\).
Take \(\theta'=-1\) as before. The result is the asserted finite
set of possible clock vectors after normalization. No unverified
equivalence of the other coefficient restrictions under an arbitrary
change of basis is needed for this implication.

The replay verifies the generic compensated-product formula by
symbolic arithmetic and includes a nonvacuous rational order-five
test: 21 strictly explicit stages, \(c_2=c_{20}=2,\ c_{21}=1\),
\(b_{20}=b_{21}=1\), with all seventeen order conditions through five
recomputed from the original rooted trees. Moving both stages to
\(-1\) without the terminal correction violates two final conditions;
with \(\tau=3/2\) all seventeen hold. This witness illustrates the
general lemma; it is not presented as a nineteen-stage order-twelve
method or a native Lean verification.
