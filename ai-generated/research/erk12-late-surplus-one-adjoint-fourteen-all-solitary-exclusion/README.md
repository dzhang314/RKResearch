# Fourteen abscissae are impossible, including the solitary-dirty case

**Theorem.** A real order-twelve, nineteen-stage explicit tableau in the neutral aligned late-surplus full-spread chart with one length-one adjoint escape and a single-clock second adjoint has **at most thirteen distinct numerical abscissae**. The remaining fourteen-abscissa case previously had its quadratic defect on a single abscissa. The argument here excludes that whole case: there is no assumption about any donor's number of recipients. At thirteen abscissae only the solitary-dirty case remains. These are restrictions on the specified chart, not a new unrestricted stage lower bound: real ERK12 remains 19–20.

The aim is to produce two independent sixth-grade defects in a space of dimension only one. The rows that define that space are all available before the fifth distinct nonzero clean abscissa.

## Which original information is available at fourteen abscissae?

Use the true solitary-defect recurrence in the [fourteen-abscissa resonance argument](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md#one-dirty-label-the-fourth-grade-resonance-occurs-on-clean-stages), with the solitary hypothesis supplied instead by the [second mixed-clock exclusion](../erk12-late-surplus-one-adjoint-second-mixed-clock/README.md). None of the following solitary-case inputs uses a Gaussian quadrature. Write \(f=c_2\ne0\), let \(s\) be the first nonzero clean abscissa, and use \(z=c/s,\ Z=C/s,\ L=A/s\). The true quadratic defect \(\mathbf d\) has one fixed nonzero value \(d_f\) on dirty stages and zero elsewhere. The normalized cubic \(\mathbf v=A\mathbf d/(fs^2)\) and fifth-grade mark \(\boldsymbol\chi=LZ\mathbf v+4\mathbf v/3\) have zero values at the initial dirty stage. Their sixth-grade space is
\[
        F_6=\mathbb R\mathbf d+\mathbf v\mathcal P_3(Z)
                            +\boldsymbol\chi\mathcal P_1(Z),\qquad \dim F_6=7.
\]
The second nonzero clean abscissa is \(2\); two different clean cubic values occur there before the third distinct nonzero clean label. With fourteen numerical fibres and total local dimension fifteen this is the sole exceptional fibre; through grade six it is spanned by \(1,\mathbf v\). All other numerical fibres have rank one. In particular the dirty label is pure, nonfixed and distinct from 2. The exceptional label is nonfixed by the [fixed clean rank argument](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md#why-a-truthful-fixed-stage-needs-three-nonzero-clean-predecessors); every positive fixed label is therefore individually truthful. Apart from the seven fixed labels and the dirty label, there are exactly six nonfixed nonzero clean labels.

The [first-four scalar calculation](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md#the-virtual-zero-value-is-enough-for-the-original-quartic-identity) needs only these local ranks and the two early resonance values, not the Gaussian specialization later in that source. In chronological order let the first four distinct nonzero clean abscissae be \(1,2,x,y\). Put
\[
 P(X)\coloneqq X^2(X-2)/4,\quad B(X)\coloneqq(X-2)P(X),\quad
 K(X)\coloneqq-X^2(6X^2-23X+21)/12 .
\]
On all four, \((z-2)v_i=B(z)\) and \(\chi_i=K(z)\); on \(1,x,y\), \(v_i=P(z)\). At 2, both early classes have \(\chi=1/3=K(2)\), hence so does the entire fibre. These four labels are nonfixed: the three ordinary cubic values are nonzero, while 2 is nonfixed. At the first subsequent new clean label \(b\), since all earlier clean inputs are aligned and dirty stages have cubic and fifth mark zero, the actual normalized moment identity gives
\[
             \Delta\coloneqq(b-2)v_b-B(b),\qquad
                  \chi_b=K(b)-(b+7)\Delta/4 .                       \tag{1}
\]
This follows from \(\chi=5\int_0^z B/4-(z-2)(z+7)v/4\) at that first new label. It applies independently of the number or signs of stage coefficients.

## Two successive nonzero transfers are required before any fixed stage

Define the genuine input with scalar model \(B\) by
\[
 \mathbf S\coloneqq B(\mathbf z)-B(f/s)\mathbf d/d_f-(Z-2I)\mathbf v .
\]
It vanishes on the dirty fibre and on clean \(0,1,2,x,y\); the coefficient \(z-2\) kills the ambiguous cubic at 2. At the first positive fixed physical stage, with normalized abscissa \(Y\ne0\), true stage order through six gives
\[
                  (L^2\mathbf S)_i=\int_0^Y\int_0^z B(u)\,du\,dz>0 .  \tag{2}
\]
The inequality holds for either sign of \(Y\), since \(B\) is a nonzero nonnegative square and its primitive has the sign of the upper limit. On the old fibres \(L\mathbf S=0\): it is zero at their first representatives, and at both early resonance classes, so local ranks propagate the equality. On the first new clean label \(b\), the same equality holds at its first occurrence, hence on its whole rank-one fibre if it is nonfixed. The dirty fibres' values of these quantities are fixed by their stage-two representative.

Equation (2) cannot be attained without a new nonfixed predecessor where \(L\mathbf S\ne0\), which in turn needs an earlier stage where \(\mathbf S\ne0\). There are only two nonfixed clean labels left. Thus **both** must precede the fixed stage: at the fifth, \(b\), \(\mathbf S_b=-\Delta\ne0\), and at the sixth, \(u\ne b\), \((L\mathbf S)_u\ne0\). No repeat of the two-dimensional fibre at 2 can play either role.

The integration-by-parts defect
\[
                    \mathbf R\coloneqq (ZL-LZ-L^2)\mathbf S\in F_6
\]
vanishes on the initial dirty stage, on both early cubic classes at 2, on the first representatives at \(1,x,y\), and at \(b\). At the first \(u\) its predecessors have \(L\mathbf S=0\); the only nonzero \(\mathbf S\)-inputs there are at \(b\). Consequently \(R_u=(u-b)(L\mathbf S)_u\ne0\).

## A second independent column will exceed the rank

The restriction of \(F_6\) to the initial dirty stage, the four distinct clean labels \(1,2,x,y\), and the extra early cubic value at 2 has rank **six**. The dirty row adds one, independently via \(\mathbf d\). On the five clean rows the difference at the two 2-classes gives one independent direction from the cubic multiplier. Set that multiplier to zero at 2; the remaining four evaluations are polynomials \(BQ_2+KD_1\), with \(\deg Q_2\le2,\deg D_1\le1\). This space is precisely \(X^2\mathcal P_4\): after division by \(X^2\) the two quadratic factors are coprime since \(K(2)=1/3\ne0\), so the parametrization is injective and both spaces have dimension five. Evaluation at four distinct nonzero labels has rank four. The nullspace of the six initial evaluations inside \(F_6\) therefore has dimension one.

We exhibit a second member of this nullspace which does not vanish at \(b\):
\[
 \mathbf G\coloneqq L\boldsymbol\chi+\mathbf v
       -(Z-2I)\frac{6Z-17I}{3}\mathbf v-(Z-3I)\boldsymbol\chi .
\]
Each term is a genuine defect of grade at most six. To evaluate \(L\boldsymbol\chi+\mathbf v\) through the first \(b\), its incoming clean values are those of \(K\), and its dirty input vanishes. The [clean moment formula through degree four](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md#three-genuine-sixth-grade-vectors-give-three-linear-equations), applied to this one polynomial, gives at such a clean row
\[
       (L\boldsymbol\chi)_i+v_i=
         \int_0^{z_i} K(u)\,du+
           \frac{(z_i-2)(24z_i-67)}{60}v_i-\frac25\chi_i .           \tag{3}
\]
At the aligned data \(v=P,\chi=K\), this is \(F(X)=X^2(2X-5)/12\), and
\(F=B(6X-17)/3+K(X-3)\). At 2 the coefficient of \(v\) in (3) is zero and \(\chi=1/3\), so equality still holds on both early values. The dirty stage-two row also gives \(G=0\). Thus \(\mathbf G\) is in the same one-dimensional nullspace as \(\mathbf R\).

At the first \(b\), substitute \(v_b=P(b)+\Delta/(b-2)\) and (1) into (3). Subtract the last two terms in the definition of \(\mathbf G\). The calculation simplifies to
\[
                         G_b=\Delta\,b(b-2)/4\ne0 ,
\]
since \(b\) is different from 0 and 2. But \(R_b=0\) and \(R_u\ne0\). The two members of a one-dimensional nullspace are independent, a contradiction.

The proof uses only real signs for the double integral, original-stage moment identities, and exact rational polynomial arithmetic. It is a written proof with symbolic replay, not a new native Lean certificate.
