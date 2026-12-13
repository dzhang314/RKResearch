# A paired primitive condition with six earlier signed abscissae

**Scoped result.** Keep the original real width-20 order-14
\(M_6\), one-reverse-core, visible, full-fourth, anchored hypotheses of
the [late coprime theorem][late] at \(\dim U_f=2\).
Suppose exactly six signed off-core abscissae precede the
actual proper clean stage at \(r\), with neither endpoint
\(0,r\) repeated there and \(B(0)B(r)\ne0\).
Here \(B\) is the affine-or-constant multiplier in
\(\mathbf f=B(C)\mathbf h\), coprime to the quartic profile \(P\).
Two prefix-vanishing inputs in the **actual grade-six space**
then force a corrected second moment and the vanishing of the
single \(3\times3\) determinant in (7). The determinant condition
is not an identity even after the two moments have been imposed.
This is a necessary scalar condition, not an exclusion of this case
or a change to the real DIRK14 interval of 20–21.

## Two relations with the same six earlier zeros

Let \(x_1,\ldots,x_6\) be the earlier signed abscissae. Use the actual
prefix through \(r\), and let \(\xi,\eta\) denote the two evaluations of
the unit and \(\mathbf h\) on its one-dimensional earlier exceptional
quotient at \(\tau\). By [the original trace argument][late],
\(\eta\ne0\) and \(P(\tau)\xi-B(\tau)\eta\ne0\). There is no hypothesis
that \(\xi\ne0\). With \(L_7\) the shifted Legendre polynomial
normalized at one, put
\[
 \begin{aligned}
 N(X)&\coloneqq\prod_{i=1}^6(X-x_i),&
 D&\coloneqq L_7'/56,& H&\coloneqq XD,&
 K_r&\coloneqq H/[(X-r)H'(r)],& G&\coloneqq JK_r ,
 \end{aligned}\tag{1}
\]
where \(J\) integrates from zero. The quartic \(P\) is proportional
to \(D/[(X-r)(X-\tau)]\).

For \(j=0,1\) choose the polynomials \(R_j,L_j\) by
\[
 \begin{split}
 \deg R_j&\le6,\qquad \deg L_j\le3,\qquad
 P L_j-B R_j=X^jN,\\
 R_j(0)&=R_j(r)=0,\qquad \xi R_j(\tau)=\eta L_j(\tau).
 \end{split}\tag{2}
\]
These choices exist and are unique. The linear map
\((R,L)\mapsto PL-BR\) has kernel \((PZ,BZ)\) for \(\deg Z\le2\)
by coprimality, so its rank is \(7+4-3=8\), the full dimension of
degree at most seven. Its kernel allows arbitrary prescribed changes
of the three anchor conditions: the evaluation coefficients there
are \(P(0),P(r),\xi P(\tau)-\eta B(\tau)\), all nonzero.

The true \(F_6=U_f+\mathbf h\mathcal P_3(C)\) band gives the
grade-six input with scalar model \(R_j\) and defect
\(-L_j(C)\mathbf h\). It vanishes on the earlier signed rows
since \(B(x_i)h_i=P(x_i)\) and \(B(x_i)\ne0\). Equations (2)
give zero at the two cleans and on the exceptional quotient.
Add a genuine vector from \(U_f\) to cancel **every** earlier
physical coordinate and the coordinate at \(r\). The matrix \(A\)
applied to each resulting column is zero throughout the same
prefix. Applying \(A\) raises the grade from six to seven,
whose pure defects vanish at \(r\); therefore
\[
                              JR_0(r)=JR_1(r)=0.
 \tag{3}
\]
No grade-five space equality is used.

Subtract \(X\) times the \(j=0\) equation in (2) from the \(j=1\)
equation. The difference is a degree-seven kernel pair
\((PZ,BZ)\), now with \(\deg Z\le3\). The anchor conditions force
\(Z(0)=Z(r)=Z(\tau)=0\), so \(PZ\) is proportional to \(H\).
The leading coefficient fixes the scale:
\[
 R_1=XR_0-\varkappa H,\qquad
 \varkappa\coloneqq\frac{[X^6]R_0}{[X^7]H},\qquad
 \int_0^r X R_0(X)\,dX=\varkappa\int_0^r H(X)\,dX .
 \tag{4}
\]
The correction matters: \(JH(r)=-H'(r)JG(r)\ne0\), so a
vanishing first-moment condition on \(X R_0\) is not earned unless
\(\varkappa=0\). Both integrals in (3) came from inputs of grade six,
not from advancing \(XR_0\) in grade eight.

## The paired primitive relation

Write the two actual advanced columns with their scalar models
\(JR_j\) and their true grade-seven defects in
\(U_f+\mathbf h\mathcal P_4(C)\). The actual column
\(A\mathbf e_r\) has model \(G\) in the same band, since the
terminal axis in the clean cardinal is killed by \(A\).
Multiplying by \(B\) on the signed rows expresses these columns
as polynomials. Their zero values at the earlier signed abscissae
give
\[
       B JR_j+P Q_j=N v_j,\qquad BG+P Q_r=N w,\qquad
        \deg Q_j,\deg Q_r\le4,\quad\deg v_j,\deg w\le2 .
 \tag{5}
\]
The bound on the quotients uses \(\deg N=6\). At each of the
four roots \(y\) of \(P\), \(B(y)G(y)\ne0\) by coprimality and
the [fixed cardinal check][saturated], so \(N(y)\) and
\(w(y)\) are nonzero there. At \(\tau\) use the **physical**
earlier quotient for these grade-seven columns:
\(\xi JR_j(\tau)+\eta Q_j(\tau)=0\) and
\(\xi G(\tau)+\eta Q_r(\tau)=0\). Thus multiplying both models
there by \(B(\tau)-P(\tau)\xi/\eta\) gives their values in (5).
This factor and \(G(\tau)\) are nonzero. We conclude at the
five proper \(D\)-roots \(y\ne r\) that
\[
                      v_j(y)=w(y)\frac{JR_j(y)}{G(y)} .
 \tag{6}
\]

For these five nodes let \(\lambda_y\) be the reciprocal of the
derivative at \(y\) of their monic hull. Since \(v_j\) is
quadratic, the leading coefficient in five-point interpolation
gives \(\sum_y\lambda_y y^k v_j(y)=0\) for \(k=0,1\).
By (6), the three equations indexed by
\((j,k)=(0,0),(0,1),(1,0)\) have the nonzero coefficient vector
of \(w\) in their kernel. In particular,
\[
 \det\left[
     \sum_{y}\lambda_y y^{\,k+\ell}\frac{JR_j(y)}{G(y)}
   \right]_{\substack{(j,k)=(0,0),(0,1),(1,0)\\\ell=0,1,2}}=0 .
 \tag{7}
\]
This condition uses one receiving polynomial \(w\) for **both**
advanced inputs, not separate fits. It is homogeneous cubic in
\(R_0\) after substituting the exact formula (4).

## Exact nonidentity check

For the test polynomial
\[
 R_0(X)=X(X-r)(X^2-rX+r^2/5),\qquad R_1(X)=XR_0(X)
 \tag{8}
\]
the two moments (3) vanish by integration and
\([X^6]R_0=0\). At the same collecting residue
\(r=228\bmod1361\) used in the saturated proof, the determinant
in (7) is \(400\bmod1361\), not zero. This shows nonidentity
on the linear space given by the two moments and endpoint zeros.
The result holds for each proper algebraic \(r\): \(D\) is
irreducible, so choose a compatible place taking \(r\) to 228;
the sum is unchanged by permuting the other five roots.
All the fixed denominators are units at that place.
The test polynomial is not claimed to represent any tableau,
and the check is not a search for solutions to (7).

Verify the input manifests at SOURCE-REVISION, then run
python3 check_witness.py with the path to the pinned
saturated packet's check.py. It replays the existing cardinal
values before checking (8) and the determinant. There is no
new formalization or exclusion claim.

[late]: ../dirk14-m6-coprime-late-shared-determinant/README.md
[saturated]: ../dirk14-m6-saturated-shared-cardinal-proof/proof.md
