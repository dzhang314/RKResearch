# Two consecutive honest stages exclude either late early peer at arbitrary amplitude

**Theorem.** In the [regular co-located four/three case](../erk12-nineteen-late-surplus-four-three-regular-coincident-pairs/README.md)
the spare nonmodel peer at the doubled clock cannot be physical
8 or 9. It is therefore one of **3, 6, 7**. The unknown cubic
amplitude \(\rho\) is not set equal to \(T\) or assumed nonzero.
The proof uses the fact that **both consecutive stages** 10 and 11
are honest; the second one supplies an extra equation on the same
two stage vectors. Neither its incoming tap from 10 nor the
absolute nonmodel amplitude needs to be computed in advance.

Use the normalization of the
[rigid primitive proof](../erk12-nineteen-late-surplus-four-three-rigid-tail-exclusion/README.md),
but now \(v=\rho/w_3\) is unknown. The stage \(k=8\) or \(9\)
has normalized clock \(D=(1-2t)/s\) with \(s=c_3\ne0\).
The model is \(P(X)=\pi(1-sX)/w_3\), where \(w_3=\pi(1-s)\ne0\)
because 3 is scored off the double, and \(v\ne P(D)\).
The actual normalized cubic head is \(\mathbf V=\mathbf w/w_3\);
\(\mathbf W=A_0((\mathbf x-\mathbf1)\mathbf V)\) with
\(A_0=A/s,\ \mathbf x=\mathbf c/s\). The distinct 6,7 abscissae
\(S,R\) are both model-harmonic, so \(1,S,R\) are the different
roots of \(P-H,\ H(X)=X^2(2-X)\). Use the same interpolating
quadratic \(L\) as in the rigid proof, so that
\(\mathbf u_0=\mathbf W-\mathbf V L(\mathbf x)\in F_5\cap U\).
In detail \(L(1)=0,\ L(S)=h(S),\ L(R)=h(R)\), where
\(h(X)=-X+4/3+1/[3(X-2)]\). The model 4/5 member has zero local
accessory: its abscissa is not doubled, and either its marker is
nonzero or it lies at an off-invariant proper failure. Consequently
\(L(2)=-(4+P(2))/(3P(2))\) in either position. Exactly as in
the rigid proof this gives \(P'(2)+P(2)=0\), without using the
individual nonmodel amplitude. There are 61 finite choices of the
regular reverse inlet and forward harmonic pair and \(P(2)\ne0,-4\)
on them all; the model member is 5. Put
\[
             y_4\coloneqq 4L(2)/(P(2)+4).
\]
Rows 10 and 11 have normalized clocks \(e,e'\) respectively, in
either order on \(\{(1-u)/s,(1-v_{\rm fix})/s\}\), where \(u,v_{\rm fix}\)
are the proper fixed failures. We use \(v\) only for the unknown
nonmodel amplitude below.

## First recover the model member of 8,9

Let \(X\) denote the normalized abscissa of the **other**, model,
member of 8,9. It differs from \(0,1,2,S,R,D\).
Denote \(P_3=[X^3]P,\ J=4P_3-3P(2)\). The true driving identity and
the interpolation for \(L\) give the polynomial simplification
\[
 W_0(y)+(W_1(y)-L(y))P(y)
        =\frac{(P(y)-H(y))(y-2)[J y+P(0)]}{12P(2)} ,             \tag{1}
\]
where \(W_0(y)=-y^3(3y^2-15y+20)/12,\ W_1(y)=(14-3y^2-3y)/12\).
This uses the double root at 2 of
\(4P(y)-P(2)y(3y^2-15y+20)\), not a numerical fit.
Write \(M_0,M_1,M_2\) for the three original driving moments
at \(e\) in the [moment theorem](../erk12-nineteen-nonneutral-four-three-driving-clock-mean/README.md).

When \(k=9\), the model row is 8 and every one of its drivers
is zero. Equation (1) at this row gives \(X=-P(0)/J\).
At 9 the remaining actual term is \(5(A_0)_{98}g_8/4\).
The three moments at 10 therefore give
\[
 (\mathbf u_0)_k=A+Bv,\qquad
 A=W_0(D)-F H(D),\quad B=W_1(D)-L(D)+F,\quad
 F=\frac{5M_2(D-X)(D-2)}{4(M_1-XM_0)} .                         \tag{2}
\]
These are exactly the genuine path and two direct moments; no
division by \(v-H(D)\) is involved.

When \(k=8\), equation (2) holds instead with \(F=0\), since
all drivers before 8 vanish. This time row 9 is model, and the
two direct moments imply
\[
 (A_0)_{10,9}g_9=(M_1-DM_0)/(X-D),\qquad
 g_9=(X-2)(P(X)-H(X)).
\]
Together with \((A_0)_{10,9}(A_0)_{98}g_8=M_2\) these evaluate
the extra term at row 9. Its true \((\mathbf u_0)_9=0\) and (1)
then give, after cancellation of the nonzero \(g_9\),
\[
         [JX+P(0)](M_1-DM_0)+15P(2)M_2(X-D)=0 .                 \tag{3}
\]
Thus \(X\) is fixed in this case too, for each possible first honest
clock \(e\). All leading coefficients, denominators and mutual
separations in both formulas are certified on the full candidate list.
In particular (3) has not discarded an exceptional root or divided
by an unknown actual tableau amplitude.

## Two different genuine inputs must vanish on stages 1--9

Put \(j\coloneqq1/(P(D)-v)\) and
\[
                    N(y)\coloneqq(y-1)(y-2)(y-S)(y-R)(y-X).
\]
These are the five model rows in the first nine stages. Let
\(\ell,m\) be the quadratics uniquely specified by the following
three evaluations:
\[
 \begin{array}{lll}
 \ell(0)=0,&\ell(2)=y_4,&\ell(D)=-B+j(A+B P(D)),\\
 m(0)=-N(0)/P(0),&m(2)=0,&m(D)=-jN(D).
 \end{array}                                                       \tag{4}
\]
The last choice in the first line is
\((A+Bv)/(P(D)-v)\), using (2). Define the original grade-five inputs
\[
 \begin{split}
 \mathbf z_1&\coloneqq
 (P(\mathbf x)-\mathbf V)\ell(\mathbf x)-\mathbf u_0+\eta_1\mathbf d_f,\\
 \mathbf z_2&\coloneqq
 N(\mathbf x)+(P(\mathbf x)-\mathbf V)m(\mathbf x)+\eta_2\mathbf d_f .
 \end{split}                                                       \tag{5}
\]
For each, choose its \(\eta\) to cancel the single dirty row 2.
Equation (4) then cancels the origin, the nonmodel row 4, and the
nonmodel row \(k\). The five model rows are already zero, using
the genuine local accessory check for 5. Thus each input vanishes on
all original rows through 9. Their respective scalar models are
\(f_1=P\ell\), \(f_2=N+Pm\), of degree at most five.

Let \(If(z)=\int_0^z f(y)\,dy\). At the honest 10th stage,
\(If_1(e)=0\) by causality. It is an affine equation in \(j\);
both its constant and its coefficient of \(j\) are nonzero in
all 122 clock choices for each \(k\), so this determines \(j\).
At the honest 11th stage only one predecessor can still contribute:
row 10, where \((\mathbf z_i)_{10}=f_i(e)\) because all its pure
components vanish. Thus a **single actual tap** \(a=(A_0)_{11,10}\)
must simultaneously satisfy \(If_i(e')=a f_i(e)\) for \(i=1,2\).
In particular
\[
                   If_1(e') f_2(e)-If_2(e') f_1(e)=0 .            \tag{6}
\]
No division by a stage-10 value is needed. The original grade-six
honesty justifies all three primitive evaluations: advancing a
true grade-at-most-five input gives its integrated model plus an
actual element of \(F_6\).

The exact rational interval replay gives these signs for (6):

| Physical nonmodel peer | Negative | Positive |
| --- | ---: | ---: |
| 8 | 56 | 66 |
| 9 | 47 | 75 |

The arithmetic reuses the pinned 220-bit **outward** dyadic intervals;
the finite half clocks and harmonic roots, sign and nonzero tests are
the same exhaustive isolations as in the rigid packet. The script
evaluates the degree-five polynomials coefficientwise, not with
floating point quadrature. This rules out either late placement at
any \(\rho\), including zero, and leaves only 3,6,7 in this branch.
