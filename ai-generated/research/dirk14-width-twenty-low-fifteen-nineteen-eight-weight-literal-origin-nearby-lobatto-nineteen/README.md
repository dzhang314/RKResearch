# The nearby Lobatto residue at nineteen is impossible

Consider the normalized real width-twenty DIRK14 seven-pair chart with
ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight physical ordinary
weights, and weighted literal first class. Write the proper hull as
\(W_\theta=J_7+\theta J_6\).
**If \(\theta\ne-1\) and \(\theta\) is integral with residue \(-1\)
at a place above \(19\), this chart is impossible.**
No Galois or rationality assumption is made. There is also a
restricted exact Lobatto consequence: if \(\theta=-1\), the label
\(1\) cannot occur among the first five distinct nonzero base-live
debuts. Neither assertion is a test of the affine residue \(-1\)
at \(17\).

We use the [actual finite-spectrum equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
and the [single-completion bank for either pair type](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md#2-one-true-completed-pair-masked-or-unmasked).
The weight conditions and the chronology always belong to the
characteristic-zero tableau.

## 1. The exact second-order scalar column

At residue \(-1\), the proper hull reduces to a square-free
polynomial with factor degrees \(1,2,4\) over \(\mathbb F_{19}\).
The linear factor is \(x-1\). Let \(r_*\) be the unique actual root
reducing to \(1\). The other residue proper clocks are distinct
and nonzero, as is \(r_*\)'s residue. This is checked in the
degree-four residue splitting field. The residue values of
\(v_r=rJ_6(r)\) are nonzero, and all cardinal and Hermite
differences involving selected labels and zero are units.

If \(r_*\) is among the first five labels, use the two usual
scalar columns \(\mathcal JP,\mathcal J(xP)\), where
\(P=x\prod_{r\text{ first-five label}}(x-r)\).
If \(r_*\) is omitted, the zeroth and first-order scalar
directions at the Lobatto specialization are not sufficient.
The following replacement uses the exact second-order term,
without assuming a valuation direction or asking for
any derivative of the actual tableau.

For an indeterminate \(z\), define
\[
 D_z(x)\coloneqq
   \frac{J_7(x)J_6(z)-J_6(x)J_7(z)}{x-z}.
\tag{1}
\]
This is a polynomial in \(x,z\), of degree six in \(x\).
Here \(J_6(r_*)\) is a unit and the roots of \(D_{r_*}\) are
the six other actual proper labels. If \(r_6\) is the one of
these six not selected in the fifth roles, then
\(xD_{r_*}=\operatorname{lc}_x(D_{r_*})(x-r_6)P\).
Thus the primitive of \(xD_{r_*}\) already lies in
the actual scalar band \( \mathbf h\mathcal P_2(C)+\mathbb R\mathbf v\)
on the five selected rows.

Use polynomial pseudo-remainders in \(x\), with coefficient
ring \(\mathbb Z[z]\), and set
\[
 A_z\coloneqq
     \operatorname{prem}_x(840\,\mathcal J(xD_z),D_z),
 \qquad
 V_z\coloneqq
     \operatorname{prem}_x(xJ_6,D_z),
 \qquad
 N_z\coloneqq [x^5]V_z\ A_z-[x^5]A_z\ V_z .
\tag{2}
\]
On the roots of \(D_{r_*}\), \(A_{r_*}\) is
\(840\,\operatorname{lc}_x(D_{r_*})^3\,\mathcal J(xD_{r_*})\),
and \(V_{r_*}\) is \(\operatorname{lc}_x(D_{r_*})^2 xJ_6\).
Thus \(N_{r_*}\) lies in the same band before any reduction.
Both exact arithmetic modes verify
\[
 (z-1)^2\mid N_z,\qquad
 \left.\frac{N_z}{(z-1)^2}\right|_{z=1}
   =7940839295923329107812500\,
      (240x^4-402x^3+216x^2-41x+2).
\tag{3}
\]
The displayed scalar coefficient is a unit at nineteen.
In standard mode this is a polynomial-division identity;
the direct mode works over \(\mathbb Z[u]/(u^3)\) with \(z=1+u\),
checking the exact zero constant and linear jet and the stated
quadratic coefficient. Thus (3) does not rely on a modular
degree comparison.

Since \(W_\theta(1)=1+\theta\), the actual \(r_*\) is not \(1\)
when \(\theta\ne-1\). In the omitted case the quotient in (3)
evaluated at \(r_*\) is therefore in the same actual band.
Use it as the second scalar column. Its reduced values are
the stated quartic up to a common unit. The first scalar
column remains \(\mathcal JP\), including in the
completion rank conditions.
The division has been made on an exact polynomial with a
known double factor, not on a zero residue column. When
\(\theta=-1\) and the label \(1\) is omitted, this division
is not available and the present theorem makes no claim.

## 2. The fourth and fifth banks

All fourth equations are unchanged. The early-dead cubic
has full degree in every checked role and is coprime
to the scalar fifth eliminant after the chosen column
replacement. In the all-live alternative the scaled least
first head and monic fourth quadratic give the usual
valuation normalization; the pole and singular fourth
residue lines fail the two scalar tests. Thus \(L=1\)
is earned before using the regular fifth systems.

For the regular one-completion case use the true paired
diagonal rows and feedback from the all-role proof, with
both scalar eliminations applied homogeneously. This excludes
every such case in the residue census. For no completion,
the true two full marks have zero output through the fifth;
their original determinant equations and the diagonal-free
grade-six equation are included. This excludes every
regular case in which \(\bar e\ne1\), where \(e\) is the fifth
proper debut. The only additional check needed is the
no-completion case with \(\bar e=1\). Here \(e=r_*\) is
among the five labels and the sixth check below uses
the original two scalar columns, not the divided one.

## 3. Actual sixth finite stage after the fifth label reducing to one

The necessary fifth ideal first earns a unit scalar slope
\(T_0\) and a unit head-and-\(v\) determinant \(\Delta\)
on the first four proper rows. Thus the fifth head is
integral, given by \(h_e=-B_0/T_0\).
Let \(q_0,q_1\) and \(\lambda_0,\lambda_1\) be the two quadratic
head multipliers and \(v\)-coefficients for the genuine
\(\mathcal JP_0,\mathcal JP_1\) columns, solved by those
four rows. They are integral because \(\Delta\) is a unit.

At any actual pair completion before the next distinct
proper debut, both inputs vanish on the whole compensated
prefix. Taking the physical difference at the same clock
cancels the primitive and the \(v\)-part, so both \(q_0,q_1\)
must vanish at that clock. Their two homogeneous
quadratics have no common projective residue root.
This excludes every such completion, including one
at a nonintegral clock. The sixth stage considered next
therefore actually precedes any completion.

Let \(f\) be this sixth proper debut, either of the
two remaining labels. The exact scalar fifth polynomials
are \(P_0=P,\ P_1=xP\) here. At \(f\) they have only
their current diagonal input, so their two equations are
\[
 \begin{aligned}
 \delta_f P(f)&=\mathcal JP(f)-h_f q_0(f)-v_f\lambda_0,\\
 \delta_f fP(f)&=\mathcal J(xP)(f)-h_f q_1(f)-v_f\lambda_1.
 \end{aligned}
\tag{4}
\]
The check earns a unit \(q_1(f)-f q_0(f)\), so (4)
gives \(h_f\) integral and fixes \(\delta_f\) integrally
since \(P(f)\) is a unit.
Let \(Q=x\prod_{r\text{ first-four label}}(x-r)\).
Its true scalar grade-eight output at \(f\) is
\(A_{fe}Q(e)+\delta_fQ(f)\): the earlier labels all
annihilate it and the only strict-prefix nonzero
input is at \(e\). Its primitive coefficients are also
determined by the first four rows. Since \(Q(e)\) is
a unit, this fixes the actual \(A_{fe}\) integrally.

Now the true grade-six mark at \(f\) gives
\[
 \delta_f[\widetilde p(f)+h_f]+A_{fe}[\widetilde p(e)+h_e]
       =\mathcal J\widetilde p(f)+Y(f-d)h_f .
\tag{5}
\]
The strict-prefix term is the actual fifth-stage tap,
not an extra free variable. Substitute the values from
(4), the scalar \(Q\) equation, and the scalar fifth
head equation, clearing only the earned unit denominators.
The resulting residue equation contradicts the fifth
ideal for both possible finite sixth labels.
This finishes the nearby case and the stated exact
case with \(1\) among the first five.

## Replay

The census is over the degree-four splitting field at
\(19\). Its \(1260\) early-dead roles and \(420\) all-live
roles use the same label symmetries as the pinned
all-role proof; the arithmetic visits all Frobenius
orbits, and also checks both sixth choices in the
\(60\) cases with the fifth label \(1\) in residue.
Both modes execute (3) independently and verify the
same fifth/sixth arithmetic. The standard mode uses
exact residue fibres; the direct mode uses exact
Buchberger reductions for their unit ideals.
This is a written proof with exact finite arithmetic,
not a Lean-native or unrestricted stage-count result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
