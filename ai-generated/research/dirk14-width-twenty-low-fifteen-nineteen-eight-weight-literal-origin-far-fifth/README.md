# The nonintegral proper root cannot be the fifth debut

Consider the normalized real width-twenty DIRK14 seven-pair chart
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\) with eight physical ordinary
weights and the literal first class weighted. Its proper weighted
hull is \(W_\theta=J_7+\theta J_6\). At a place above \(17\) where
\(\theta\) is nonintegral there is a unique nonintegral proper root.
**That root cannot be the fifth distinct nonzero base-live debut.**
No Galois assumption is used. This assertion leaves open its other placements among the first
five; its omission from those five was handled separately by the
all-role screen. There is no new unrestricted real stage-count bound.

Use the [actual finite-spectrum equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
and [the single-completion equations for either physical pair type](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md#2-one-true-completed-pair-masked-or-unmasked).
All scalar products, profile inclusions and coordinate differences
refer to the characteristic-zero tableau. In particular no
triangularity of a pooled matrix is assumed.

## 1. First-fourth equations and the two scalar determinants

Name the hypothesized fifth proper label \(R\), and the four
previous distinct proper labels \(a_1,a_2,a_3,d\).
By [the primitive homogeneous reduction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md),
the other six proper labels are integral units and reduce to
the six distinct nonzero roots of \(J_6\). Put
\[
 \epsilon\coloneqq 1/R,\qquad
 Q(x)\coloneqq x\prod_{r\in\{a_1,a_2,a_3,d\}}(x-r),\qquad
 P_0\coloneqq(1-\epsilon x)Q,\qquad P_1\coloneqq xP_0 .
\tag{1}
\]
We use \(v_r=rJ_7(r)\) by common nonzero scaling along the actual
hull. Its \(R\)-row, multiplied by \(R^{-8}\), has integral
value \(V=R^{-8}v_R\), with residue \(\operatorname{lc}(J_7)\ne0\).
Use the same row scaling in all the five-row determinants. Write
\(\eta=h_R/R^6\), so the normalized three head columns on the
last row are \(\eta(\epsilon^2,\epsilon,1)\).
The normalized scalar entries at \(R\) for \(P_0,P_1\)
are \(O(\epsilon^2)\) and \(\epsilon/56+O(\epsilon^2)\),
respectively. Here and below \(O(\epsilon^j)\) denotes a
polynomial or rational expression divisible by \(\epsilon^j\)
with integral remaining coefficients, not a real estimate.

There is an exact zeroth-order cancellation. On the four
finite rows a nonzero linear combination of
\(\mathcal J Q,\mathcal J(xQ)\) belongs to
\(\operatorname{span}(\mathbf h,C\mathbf h)\).
With a dead first-three head at \(t\), choose a nonzero
combination of \(Q,xQ\) whose primitive at \(t\) is zero.
It obeys the true mask cut and vanishes at all four labels.
With all first three heads live, take a nonzero combination
of \(\phi,\psi\) vanishing at \(d\); these two scalar probes
are independent by their Hermite calibration. The combination
is divisible by \(Q\), has degree at most six, obeys the
cut, and again has zero actual output through \(d\).
Both arguments use the absence of previous completions
before \(d\). They establish the asserted relation on the exact
four rows, irrespective of the fifth head or subsequent
completion.

For precision, let \(T_s,E_s,B_s\) be the finite-four
determinants with columns
\((\mathbf h,C\mathbf h,C^2\mathbf h,\mathbf v,\mathcal J(x^sQ))\)
and an appended row which is respectively a unit in the third
column, a unit in the second column, or \(V\) in the fourth
column. Let \(U\) be the same determinant with \(1/56\) in the
fifth column of its appended row; it is independent of \(s\).
The zeroth scalar cross-product \(T_0B_1-T_1B_0\) is **exactly
zero on the actual tableau** by the preceding relation.
Subtract it from the true scalar cross-product before dividing
by \(\epsilon\). Its reduced necessary value is
\[
 (E_0-T_1)B_1+T_0(-B_2+U)-(E_1-T_2)B_0+T_1B_1=0 .
\tag{2}
\]
This follows by using \(J P_s=J(x^sQ)-\epsilon J(x^{s+1}Q)\)
on the finite rows, and the normalized last rows above.
The \(B_s\) in the subtracted zero use the **actual common**
\(V\); changes of \(V\) or of finite role clocks are not
discarded by treating them as constants at a specialization.

With one early dead head, multiply the fourth row by its true
\(D\) and substitute \(Dh_d=zN\) as in the parent proof.
The degree-one scalar equation after cancelling \(z^3\) in
(2) is coprime to the full-degree fourth cubic in all roles.
The leading coefficient of the cubic earns the integrality
of \(z\) under the usual normalization. This excludes the
early-dead alternative. With all first heads live, use (2)
in the original fourth valuation argument: the fourth-head
quadratic is monic up to sign, the scalar test on the fourth
diagonal pole line is nonzero, and the analogous singular
quadratic is coprime to the scalar test. These checks earn
the regular normalization \(L=1\).

## 2. Additional fifth equations in the regular plane

Keep \(F=\phi(d)\), \(Y=p_0(d)+h_d\),
\(\Xi=\phi-F\chi\), \(\widetilde p=p_0-Y\chi\) and
\(G=dF+1\). Write
\[
 \begin{aligned}
 \delta^*&\coloneqq \delta_R/R,&
 X&\coloneqq R^{-6}\Xi(R),& J_X&\coloneqq R^{-7}\mathcal J\Xi(R),\\
 M&\coloneqq R^{-6}\widetilde p(R),&
 J_M&\coloneqq R^{-7}\mathcal J\widetilde p(R),&
 q_R&\coloneqq Q(R)/R^5 .
 \end{aligned}
\tag{3}
\]
Here \(q_R\) is a unit reducing to \(1\).
Let \(\tau\) be the original extra fifth tap of the single
completed pair, or zero if there is none. The genuine
grade-six equations become
\[
 \delta^*X=J_X-\eta(\epsilon G-F),\qquad
 \delta^*(M+\eta)+\tau/R^7=J_M+Y(1-d\epsilon)\eta .
\tag{4}
\]
In residue \(J_X=X/7,\ J_M=M/7\), because both scalar
polynomials have degree at most six. No integrality of
\(\eta,\delta^*,\tau\) is assumed here.

There are two useful further affine equations in \(\eta\).
First, \(\Xi=Q(\alpha+\beta x)\), with \(\beta\) the degree-six
coefficient, since the scalar vanishes at all four earlier
proper labels. The primitive of
\((1-\epsilon x)\Xi\) is a linear combination of the original
scalar columns. Subtract the head-affine column
\(\mathbf h W(C)\), with \(W(x)=1-F(x-d)\), and divide the
whole resulting column by \(\epsilon\).
On the first four rows this column is \(-\mathcal J(x\Xi)\).
At the scaled \(R\)-row its residue is
\(\beta/56+F\eta\). It gives a necessary affine equation
without dividing by its slope.

Second, the actual degree-seven scalar input \(x^2Q\) vanishes
on the full compensated strict prefix to \(R\). At \(R\)
its output is exactly \(\delta_R R^2Q(R)\).
If \(S_2(\eta)\) is its normalized **primitive** determinant,
and \(\Delta\) the head-and-\(v\) determinant on the first four
rows, the true equation is
\[
                     S_2(\eta)=\Delta q_R\delta^* .
\tag{5}
\]
The far primitive entry reduces to \(1/8\).
Combine (5) with the first equation in (4) to eliminate
\(\delta^*\) without dividing by \(\Delta\) or \(X\).
This gives the next affine scalar equation.
In the no-completion case combine (5) also with the second
equation in (4); it gives a quadratic in the fifth head.

The full fifth marked primitives require one exact subtraction.
Let \(p_F=-\sum_{i=1}^4 h_i\ell_i\), where \(\ell_i\) is the
cardinal on \(0,a_1,a_2,a_3,d,R\).
These four cardinals have integral coefficients and vanish
at \(R\). The cardinal at \(R\) is \(Q/Q(R)\).
For \(k=0,1\), add the scalar column
\(\frac{h_R}{Q(R)}\,\mathcal J(x^k P_0)\) to the full marked
primitive before evaluating it. Equivalently, use the scalar
marked polynomial
\[
                   x^kp_F-(\eta/q_R)x^{k+1}Q .
\tag{6}
\]
The two determinants \(D_0,D_1\) for these columns retain their
actual equations, because the subtracted scalar inputs vanish
through \(R\). Their far last-column residues are \(0,-\eta/8\).
For a completed pair their appended diagonal equations
are also unchanged: the scalar head multipliers used in
the subtraction vanish at the completed clock by taking
the same physical row difference. As before,
\(D_1-\sigma D_0=0\) and \(D_0=\Delta\tau/R^8\).
In particular (4) and (5) yield
\[
 q_R D_0
   =\epsilon\{\Delta q_R[J_M+Y(1-d\epsilon)\eta]
                            -(M+\eta)S_2(\eta)\}.
\tag{7}
\]
Apply the exact homogeneous fifth-head eliminations before
reducing (7), so the leading constraint is the eliminated
\(D_0\), even when \(\eta\) is a pole.

The replay uses the first-order scalar equation (2), the
affine scalar equations and their cross-products, the
fourth marked equation, and the necessary fifth banks just
described. The regular plane is then treated in the following
three cases. Every polynomial guard asserted below is tested
on the entire necessary residue variety, not just one affine
point or one assumed value of the fifth head.

## 3. A single completion: the pole is forced and excluded

The necessary completion ideal forces \(\bar F=0\).
It also gives units \(\Delta,X\), the constant \(B_0\) of the
first scalar equation, and the cofactor obtained from
\(\mathcal J Q\) by appending a unit in the second head column.
Because \(F\sigma=G\), this **forces** the completion clock
\(\sigma\) to be nonintegral. Its degree-six diagonal is
\(\delta_m=Y/F\), from the physical completed-pair difference.
An unmasked completed clock must be an earlier finite
label, so in this pole situation the completed pair is masked.

For a primitive determined on the first four rows, write
its unique quadratic head multiplier as \(A(x)=a+bx+cx^2\)
and the coefficient of \(v\) as \(\lambda\). These coefficients
are integral because \(\Delta\) is a unit.
For \(\mathcal J Q\) the multiplier vanishes at \(\sigma\):
the compensated scalar \(Q\) is zero through the completed
pair, and we subtract its two same-clock rows.
Write \(s=1/\sigma=F/G\) and \(Z=\eta(\epsilon-s)\).
Its actual equation at \(R\), after row scaling, is
\[
 Z[(\epsilon+s)a+b]+V\lambda
       =\epsilon^2\bigl[R^{-6}\mathcal JQ(R)-q_R\delta^*\bigr].
\tag{8}
\]
Indeed \(\epsilon^2A(R)=(\epsilon-s)[(\epsilon+s)a+b]\).
The two nonzero determinant guards for \(Q\) say exactly that
\(b\) and \(V\lambda\) are units. In (4),
\(\eta(\epsilon G-F)=GZ\).
Substitute the first equation of (4) into (8).
The coefficient of \(Z\) has residue \(b\), and its
right side has residue \(-V\lambda\).
Consequently \(Z\) is a unit and \(\delta^*\) is integral.

Now use **the finite-part mark** \(x(p_F+\mathbf h)\),
without adding the far cardinal. On the completed pair its
actual output difference is \(\sigma\delta_m\Delta h\), so its
quadratic head multiplier \(A_1=a_1+b_1x+c_1x^2\) satisfies
\(s^2 A_1(\sigma)=-Y/G\). At \(R\) the mark's current input is
\(Rh_R\) because \(p_F(R)=0\); its strict-prefix tap is
\(\sigma\tau\). Thus the normalized actual equation is
\[
 \eta(\epsilon^2 A_1(R)+\delta^*)+V\lambda_1
       =R^{-8}\mathcal J(xp_F)(R)-\epsilon\sigma\,\tau/R^7 .
\tag{9}
\]
Multiply (9) by \(s\), and substitute \(\tau/R^7\)
from the second equation in (4). The terms involving the
unknown large products \(\eta s\delta^*,\eta\epsilon\delta^*\)
combine to \(-Z\delta^*\), and the two \(Y\)-terms combine
to \(ZY(1-d(\epsilon+s))\), using \(1/G=1-ds\).
All remaining terms have a factor \(s\) or \(\epsilon\) times
an integral quantity. This yields \(\bar\delta^*=\bar Y\)
because \(Z\) is a unit. Consequently (4) and (8) give
\[
       \bar b\,\bar X(1/7-\bar Y)+\overline{V\lambda}=0 .
\tag{10}
\]
The exact completion residue ideal with (10) is empty.
This cancellation does not assume separately that
\(\eta\epsilon\), \(\eta s\), or the individual tap is integral.

## 4. No completion: either a head pole or a finite next stage

On the no-completion residue variety with \(\bar F=0\), the
first scalar slope is zero and \(B_0\) is a unit.
Thus \(\eta\) is nonintegral.
The second equation in (4), with \(\tau=0\), gives
\(\bar\delta^*=\bar Y\) by dividing by \(M+\eta\).
For the actual finite-part mark \(x(p_F+\mathbf h)\), the
strict prefix is zero and the current input is \(Rh_R\).
Its normalized primitive determinant is affine in \(\eta\)
and equals \(\Delta\eta\delta^*\).
Divide by \(\eta\) and reduce. Its slope must be
\(\Delta\bar Y\), an additional affine head-plane equation.
The residue check excludes this case.

It remains to treat the no-completion variety with \(\bar F\ne0\).
Here \(\Delta\) and the second scalar slope are units,
as checked on the same variety. The latter gives integrality
of \(\eta\). For \(j=0,1,2\) use \(q_j,\lambda_j\) for the
quadratic head multiplier and \(v\)-coefficient of
\(\mathcal J(x^jQ)\) on the first four rows, solved by
\(\Delta\). Then the exact head multipliers of
\(\mathcal J P_0,\mathcal J P_1\) on all the retained rows are
\(q_0-\epsilon q_1,q_1-\epsilon q_2\).
For any completed pair before the next distinct proper
debut both polynomials would vanish at its clock, since
the two scalar inputs are zero through all five established
proper labels and on every cleared class. The two associated
physical-row differences remove the scalar and the \(v\)
parts. The replay verifies that the **homogeneous quadratics**
\(\bar q_0,\bar q_1\) have no common projective root in this
case. Hence no pair can complete before the next proper
debut, even at a nonintegral completed clock.
This proves the required chronology, rather than assuming it.

Let \(f\) be that sixth proper label; either omitted finite
root can play this role. At its actual stage \(P_0,P_1\)
have only the current diagonal input. Subtract \(f\) times
the first equation from the second: the coefficient of
\(h_f\) has residue \(q_1(f)-f q_0(f)\), a unit by the
check. This gives \(h_f\) integral and then \(\delta_f\)
integral, since \(P_0(f)\) is a unit. The scalar \(x^2Q\)
now shows that \(A_{fR}R^2 Q(R)\) is integral: its only
strict-prefix input is at the far stage, and the diagonal
and all terms of its known primitive band at \(f\) are
integral. In the compensated mark \(\widetilde p+\mathbf h\)
the far input is \(\widetilde p(R)+h_R=O(R^6)\) with bounded
normalized value by integrality of \(\eta\). Its tap into
\(f\) is therefore zero in residue. The true grade-six
marked equation at \(f\) reduces to
\[
   \delta_f[\widetilde p(f)+h_f]
                 =\mathcal J\widetilde p(f)+Y(f-d)h_f.
\tag{11}
\]
Substitute the two diagonal and head values just forced by
the scalar equations, clearing the unit denominators.
The residue systems fail (11) for both possible \(f\).

## Replay

The normalized proper hull at this place contributes six
distinct finite nonzero roots in a degree-four splitting
extension of \(\mathbb F_{17}\). The census verifies all
\(180\) early-dead and \(60\) all-live roles and, in the
last case, tests both possible sixth labels. First-three
symmetries and residue Frobenius preserve the existence
conditions. The standard mode uses exact fibre elimination
and univariate gcds; the direct mode uses exact Buchberger
reductions and powers in the ideal for the residue-variety
guards. Both use the same characteristic-zero scope.
There is no Lean-native or unrestricted stage-count claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
