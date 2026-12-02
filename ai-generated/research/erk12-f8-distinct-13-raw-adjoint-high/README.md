# Two-contact dense \(F_8\) with 13 distinct raw suffix clocks: actual adjoints and the first gate

We derive two exact constraints on a specific 19-row
construction layout, without assuming a normalized reverse
primitive or nonzero weights. This does not exclude generic
19-stage tableaux. The separate receiver proof rules out the
remaining first-gate branch in this layout.

Let \(F_8\) be a strict eight-row true dense-five forward bank,
with literal origin and truthful eighth row at \(\rho\ne0\);
let \(D\) be its decoder. Assume the genuine sixth sources and
the eligible seventh sources (all immediate children of size
at most five) span \(X(X-\rho)\mathcal P_4\) together. This is
proved for the [canonical variable bank](../erk12-twenty-f8-dense-five-regular).
Its size-six source space \(H\) itself has rank at least three
by [the dense-five theorem](../erk12-f8-dense-five-rank-two-source-dispatch);
the true integration mean \(I_\rho|_H\) is nonzero by
[the mean theorem](../erk12-f8-dense-five-nonzero-sixth-mean).

Use 13 distinct raw suffix clocks in reflected coordinate
\(T=1-X\), including the two contacts \(1,a=1-\rho\). Write
\(E\) for evaluation of forward polynomials at all suffix
clocks, and \(I_X\) for their integral from zero to each
primal clock \(X\). The primal suffix block \(B\) is strict,
and its original forward attachment is
\((I_X-BE)D\). The two contact rows receive no suffix taps,
so are literal folds with the forward origin and the
eighth forward row. This uses the literal equalities
\(\mathrm{ev}_0D=e_1^\top\), \(\mathrm{ev}_\rho D=e_8^\top\),
\(I_\rho D=A_{F,8}\); the true through-five data span the
whole forward space, so validity on those data gives
equalities of the padded rows. Thus the layout is
\(8+13-2=19\) physical rows, unless another stage can
be removed. Output weights are on the raw suffix only
(the folded ones transfer). They may have any signs or
zeros. Ordinary twelve implies their scalar rule is
exact through degree eleven.

Use reverse chronology on the raw suffix, so \(M=B^\top\)
in these reversed coordinates acts strictly forward in
that chronology. The two folded contact columns of \(M\)
are zero. Keep them in scalar quadrature, but the other
11 raw labels form the regulars. Put
\[
 P(T)=(T-1)(T-a),\qquad N(T)=\prod_{\rm reg}(T-T_i),
 \qquad r_i=\frac1{P(T_i)N'(T_i)}.
\]
All denominators here are paid by distinctness. A zero
ordinary output weight is not discarded from the 11 regulars.

## 1. Original tree transfer and exact envelope

Start \(W_\varnothing=\lambda\), the genuine output column
in reverse chronology. For an actual word in \(M\) and
clock multiplication \(C_T\), let \(W_w\) be the column
obtained by those operations. Its nominal model \(f_w\)
starts at 1, with \(M\) modeled by \(J_T f=\int_0^T f\)
and \(C_T\) by \(Tf\). Equivalently use primal clock
marks \(C_X=I-C_T\); taking linear combinations of words
does not change grade. Define the true deviations on
regulars
\[
 W_w(i)-\lambda_i f_w(T_i)=r_i q_w(T_i).
\]
At length \(j\le5\), ordinary twelve requires a unique
\(q_w\in\mathcal P_j\). At length six the remaining
required condition is
\[
 \sum_i h(1-T_i)(M W_w)_i
  = \int_0^1 h(1-T) J_Tf_w(T)\,dT
 \qquad(h\in H,\ |w|\le5),
 \tag{1}
\]
where lower grades in (1) are also required. Together
these conditions and the scalar rule suffice for all
original rooted trees through twelve.

Here is the justification of the unrestricted tree test
in this layout. Use the ordinary derivative models
\(g_\theta=|\theta|X^{|\theta|-1}/\gamma(\theta)\) and
true forward defects \(h_\theta=g_\theta-D\Phi_{\theta,F}\).
The scalar row clock after attachment is its physical
\(X\), since \(D\mathbf1=1\). Let \(e_\theta\) be the
actual suffix derivative error. The actual incoming
primitive error for a child \(\theta\) is
\[
               (BE-I_X)h_\theta+B e_\theta .
\]
Through size twelve every host has at most one child
of size at least six; all other child primitives are
already exact. Unroll this unique child path. If its
successive hosts have small-sibling polynomial \(p_j\),
each actual transition uses \(B\) and multiplication by
\(p_j\), while its reverse weight changes by
\(W_{j+1}=M(p_jW_j)\). On regrouping the exact linear
error, the bottom term is \(W_m\) tested on \(h_{\theta_m}\),
interior terms are \(W_j\) on
\(h_{\theta_j}-p_j I_Xh_{\theta_{j+1}}\), and the initial
term is \(-\lambda\) on \(p_0 I_Xh_{\theta_1}\).
The nominal continuous terms telescope by Fubini;
their degrees in the discrete scalar rule are at most
eleven. This is the same identity as for the
[exact order-twelve three-contact splice](../erk12-f9-offmesh-interleaved-repeat-twelve),
here with only two contact vanishings.

An eligible bottom of size \(n\) has defect divisible
by \(X(X-\rho)\) and degree at most \(n-1\), by the two
literal evaluations and every small child's original
read. At an interior transition the displayed
difference vanishes at both contacts, because the
literal forward primitive at \(\rho\) is \(I_\rho D\)
on arbitrary input and the other children are small.
The same is true at zero. The leading exact models
cancel there as polynomials, so the interior difference
has degree at most \(5+\deg p_j\). If the prior context
has length \(k\), its regular cofactor bound
\(\deg q\le k\) kills that interior term by the leading
cardinal identity for the 11 regulars:
after dividing the vanishing factors the product
degree is at most \(3+\deg p_j+k\le8\).
Here \(k+\deg p_j\le5\) by counting the next large
child, its host, and its other children.

For necessity, induct on length \(j\le5\). A new clock
mark simply multiplies the prior \(q\). Words ending
in \(M\) can be realized by adding unary hosts, with
their designated numbers of leaves, above any given
eligible bottom. Earlier interior parts vanish by
the established lower lengths; ordinary order then
requires the deviation at this word to kill all
eligible bottoms through \(12-j\). Through size seven
their actual span is \(X(X-\rho)\mathcal P_4\) by the
stated bank hypothesis. One larger bush at each next
size supplies the next true leading degree; hence
through \(12-j\) the quotient by the two contact factors
spans \(\mathcal P_{9-j}\). The regular annihilator
of this polynomial space is exactly
\(P(T_i)(W_w(i)-\lambda_i f_w(T_i))
=q_w(T_i)/N'(T_i)\) with \(\deg q_w\le j\):
leading interpolation shows inclusion, and dimensions
give equality. All contact terms in these deviations
are zero against the two-contact sources.
For sufficiency, a bottom test at length at most five
has total cofactor degree at most
\(n-3+j\le9\), killed by the same interpolation.
At length six only size-six bottoms remain.
They end in \(M\) on a true word of length five,
and are exactly (1); an added clock alone would
already respect the degree budget as well.
Condition (1) is also necessary, by realizing these
same paths and discarding their paid interior terms.
This argument does not use small numerical order
residuals or an assumed nominal source substitution.

## 2. An actual last-two obstruction

For \(h\in H\) set
\(J_h(T)=\int_0^{1-T}h(X)\,dX\) and the true backward
column \(\xi_h=M^\top(h(1-T_i))_i\). Contact columns
of \(M\) are zero, so \(\xi_h\) is zero there. Applying
(1) to pure clock inputs gives
\[
        \sum_i\lambda_i\xi_h(i) f(T_i)=I_1(J_h f)
                  \quad(f\in\mathcal P_5).
 \tag{2}
\]
Subtracting those genuine pure inputs from arbitrary
words gives
\[
        \sum_{\rm reg} \xi_h(i) r_i q(T_i)=0
        \quad(q\in S),\qquad
 S=\mathrm{span}\{q_w:|w|\le5\}\subset\mathcal P_5.
 \tag{3}
\]
There is a useful exact contradiction if for all
\(h\in H_0=\ker(I_\rho|_H)\), (2)–(3) imply
\(\xi_h=J_h\) on the last two regulars.
Indeed let \(w,v\) be the last and penultimate regular
clocks. Actual strictness and zero source at the
contacts give \(\xi_h(w)=0\) and
\(\xi_h(v)=M_{w,v}h(1-w)\).
In \(z=(1-T)/\rho\), the primitives \(J_h\) for
\(h\in H_0\) have degree at most six and double
zeros at \(0,1\). The last condition adds the
root \(z_w=(1-w)/\rho\), distinct from those two.
This polynomial space is exactly
\(z^2(z-1)^2(z-z_w)\mathcal P_1\).
Since \(H_0\) has dimension at least two, its injective
primitive images fill that space (or already contradict
its dimension). The penultimate equation makes
evaluation at \(z_v\) proportional to evaluation at
\(z_w\) on \(\mathcal P_1\), with independent distinct
real points. The factors in both readings are nonzero;
for the latter use the derivative at the simple root.
This is impossible.

## 3. The first primitive cofactor must be zero

If \(S=\mathcal P_5\), (3) gives \(\xi_h(i)=U_h(T_i)\)
on the regulars for \(U_h=Pp_h,\ \deg p_h\le4\).
It agrees at the two contacts. The scalar rule in (2)
then gives \(I_1((U_h-J_h)f)=0\) on \(\mathcal P_5\).
Since their difference has degree at most six and
vanishes at 1, it is zero: write the difference
\((T-1)Q\), \(\deg Q\le5\), and test on \(Q\) with
positive weight \(1-T\). Hence \(J_h(a)=0\) for all
\(h\), contradicting the true nonzero mean.

Let the affine first cofactor \(q_1=q_{M\varnothing}\)
be nonzero. Its actual clock marks through five put
\(q_1\mathcal P_4\) in \(S\), so \(S=q_1\mathcal P_4\).
If \(q_1\) is constant, (3) gives \(\xi_h=U_h=Pp_h\)
on all regulars with \(\deg p_h\le5\). The residual
\(R_h=U_h-J_h\) has degree at most seven, vanishes at 1,
and is continuously orthogonal to \(\mathcal P_4\)
by the degree-eleven quadrature. Thus it is of the form
\[
 (T-1)(d_5 Q_5(T)+d_6 Q_6(T)),
\]
where \(Q_j\) are the monic polynomials orthogonal for
weight \(1-T\) on \([0,1]\).
Its remaining moment against \(T^5\) is the discrete
condition \(\sum\lambda_i R_h(T_i)T_i^5=0\).
That linear functional is nonzero on the two-dimensional
space (evaluate \((T-1)Q_5\), degree six, and get minus
its positive squared norm). So the residual space
is a line. At \(a\) its value is \(-J_h(a)\), and the
nonzero mean forces the line's evaluation at \(a\)
nonzero. Hence \(R_h=0\) on \(H_0\), contrary to the
last-two obstruction.

Now normalize nonconstant \(q_1=T-\mu\), allowing
all possible placements of its root.

**Root off all raw labels.** By (3),
\(\xi_h(T_i)=U_h(T_i)=P(T_i)p_h(T_i)/(T_i-\mu)\),
\(\deg p_h\le5\). Taking in (2) the inputs
\((T-\mu)\mathcal P_4\) makes the exact degree-eleven
rule apply to
\(R_h=(T-\mu)(U_h-J_h)\).
It again lies in the two-dimensional Jacobi space
above. The remaining scalar moment is
\(\sum\lambda_i R_h(T_i)/(T_i-\mu)=0\).
This functional is nonzero: if both discrete transforms
\[
 C_j(\mu)=\sum_i\lambda_i(1-T_i)Q_j(T_i)/(T_i-\mu),
                   \qquad j=5,6 ,
\]
were zero, the monic three-term recurrence would propagate
zero backwards through \(C_0,C_1\). Indeed its relation
for \(1\le j\le5\) has the form
\(C_{j+1}=(\mu-\alpha_j)C_j-\beta_j C_{j-1}\), with
\(\beta_j>0\), because the exact integral of
\((1-T)Q_j\) is zero. At \(j=0\) the same computation
gives \(C_1-(\mu-\alpha_0)C_0=I_1(1-T)=1/2\),
a contradiction. Therefore the residual space is a
line, \(R_h(a)=-(a-\mu)J_h(a)\) is nonzero for some
\(h\), and \(R_h=0\) on \(H_0\). The last-two
obstruction applies, signed quadrature included.

**Root at a regular label.** Remove this one label in
(3), since it is killed by \(q_1\).
The factor \(T_i-\mu\) in \(N'\) cancels, and the
remaining ten labels give \(\xi_h=U_h=Pp_h\),
\(\deg p_h\le4\), except at \(\mu\).
Equation (2) says
\[
 I_1((U_h-J_h)f)
       =\lambda_\mu(U_h(\mu)-\xi_h(\mu))f(\mu)
       \quad(f\in\mathcal P_5).
\]
If \(\lambda_\mu=0\), the earlier positive-polynomial
argument forces \(U_h=J_h\) on all sources, a mean
contradiction. Otherwise \(F_h=U_h-J_h\) satisfies
\(F_h(1)=0\) and, after factoring out \(T-1\), the
remaining factor is orthogonal to \((T-\mu)\mathcal P_4\)
in the positive weight \(1-T\) on \(\mathcal P_5\).
This is a one-dimensional orthogonal complement.
Since \(F_h(a)=-J_h(a)\) is nonzero for some \(h\),
it follows that \(F_h=0\) on \(H_0\); the displayed
formula for \(f=1\) also forces
\(\xi_h(\mu)=J_h(\mu)\) there. Thus even when \(\mu\)
is one of the last two labels the same contradiction
holds.

**Root at contact 1.** Equation (3) gives
\(U_h=(T-a)p_h,\ \deg p_h\le5\), on the regulars.
At actual contact 1 the backward column is zero
but this polynomial need not be. For \(F_h=U_h-J_h\),
(2) is \(I_1(F_h f)-\lambda_1 F_h(1)f(1)=0\)
on \(\mathcal P_5\). The map from \(\mathcal P_6\)
defined by those six functionals has full row rank.
A left null \(f\in\mathcal P_5\) tested on the ordinary
monic degree-six orthogonal polynomial would force
\(\lambda_1 f(1)=0\) (its endpoint value is nonzero);
then test on \(f\) to get \(f=0\). Hence again a line,
its evaluation at \(a\) is forced nonzero, and
\(F_h=0\) on \(H_0\).

**Root at contact \(a\).** Instead \(U_h=(T-1)p_h\);
write \(F_h=(T-1)Q\), \(Q\in\mathcal P_5\). Equation
(2) is a rank-one modification of the positive
\((1-T)\)-Gram form:
\[
 I_1((1-T)Qf)-\lambda_a(1-a)Q(a)f(a)
                    =-\lambda_a J_h(a)f(a).
\]
If singular, any nonzero null polynomial must have
nonzero evaluation at \(a\) by the original positive
Gram; also \(\lambda_a\ne0\). It makes the equation
unsolvable for a meanful \(h\). Therefore existence
forces nonsingularity, so \(F_h=0\) on \(H_0\).
This again contradicts the actual last-two inputs.

All cases show \(\boxed{q_1=0}\). No zero weight was
divided by, no contact pole was silently canceled
in an output moment, and no assumption of positive
discrete weights was made.

## Replay

Run **python3 -B verify.py** and **sha256sum -c MANIFEST.sha256**.
The exact arithmetic checks the Jacobi recurrences and norms,
the contact-one rank modified by a variable signed mass, and
the leading cardinal identities on both regular counts.
The general chronology, polynomial and order arguments are
given above. No numerical candidate or native Lean claim is
included.
