# A fourteen-mark real DIRK tableau with seven complete adjoints and order thirteen

The [single-defect Lobatto inlet](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md) leaves one new direction to choose among its size-seven weight vectors. Instead of promoting the cubic clock multiple of its original defect, we promote a different column: on the weighted sites the original defect is \(\mathbf f=(C-\eta I)\mathbf g\). Thus \(\mathbf f\) still occurs at size five, but \(\mathbf g\) and all its cubic clock multiples are available at size seven. The shift is genuine: multiplying a cubic by \(\mathbf f\) does not give the same subspace as multiplying it by \(\mathbf g\).

We construct a real lower-triangular twenty-stage tableau with fourteen distinct rough clocks, five unmarked measured stages and one zero-weight hidden stage. It satisfies all eleven forward moments sought at order fourteen and **seven complete adjoint identities on the entire stage space**, not just on a final suffix. It has exactly order thirteen. This does not improve the unrestricted real DIRK order-fourteen interval.

## Choose a quadrature compatible with both ends

Let \(s=3/4\), and use five measured clocks \(0,s,m,n,1\). Choose a monic quartic \(P\) so that
\[
 T(x)=x(x-s)(x-m)(x-n)(x-1)P(x)\ \perp\ P_4[0,1],
 \qquad \int_0^1 xP(1-(1-m)x)\,dx=0.                                     \tag{1}
\]
Here \(P_d\) denotes the polynomials of degree at most \(d\), and the scalar measure is uniform. The first four orthogonalities determine the four lower coefficients of \(P\) given \(m,n\). The remaining two scalar equations give a certified real simple solution
\((m,n)=(.201188084801\ldots,.591348385710\ldots)\).
The preconditioned derivative norm is below \(10^{-215}\) and center displacement below \(10^{-445}\) on a box of radius \(10^{-235}\). The four roots \(\zeta\) of \(P\) are simple, real and disjoint from the measured sites. The nine nodes of \(T\) with the usual cardinal weights \(w_x=H(x)/T'(x)\), \(H(x)=\int_0^1[T(t)-T(x)]/(t-x)\,dt\), integrate polynomials through degree thirteen by (1).

Write \(u=(5-\sqrt5)/10\). The three known nonzero inlet defects \(f\) at \((1-u)s,us,s\) are respectively \(s^4(1+\sqrt5)/1800,\ s^4(1-\sqrt5)/1800,\ -s^4/180\). Solve the three **linear** equations
\[
                         Q(c)f=(c-\eta)P(c)
\]
for an affine \(Q\) and \(\eta\). Here \(\eta=-.9206819398\ldots\), \(Q(\eta)\ne0\), and \(P,Q\) are coprime. On each rough site put \(g=P(c)/Q(c)\) and \(f=(c-\eta)g\); on the five measured sites both are zero. The hidden second stage retains its original defect value, with \(g=f/(c-\eta)\) there. This changes the low filtered space: the previous construction would have prescribed \(P/Q\) directly at the three rough inlet sites. The extra scalar clock does not require an extra stage.

At the terminal end set \(x=(1-c)/(1-m)\), \(P_b(x)=P(1-(1-m)x)\), \(Q_b(x)=Q(1-(1-m)x)\). We want four terminal rough sites at \(x_1,x_2,x_3,1\) satisfying
\[
 \sum_{i=1}^4\frac{x_i^j}{g_i H_4'(x_i)}=\frac{\lambda}{j+1},
 \quad 1\le j\le5,\quad H_4(x)=\prod_i(x-x_i),\quad \lambda\ne0.           \tag{2}
\]
Put \(V(z)=\int_0^1 x[P_b(x)-P_b(z)]/(x-z)\,dx\). In the quotient by \(P_b\) solve
\[
                (z-1)V(z)H_3(z)\equiv -zQ_b(z)\pmod {P_b(z)}
\]
for a polynomial of degree at most three, then normalize that polynomial to be monic. This fixes \(H_4=(x-1)H_3\) up to the admissible common scale on the moment side. Indeed the four quotient polynomials \(P_b(x)/(x-\zeta_b)\) at the virtual roots are a basis for degree at most three; cardinal partial fractions give the first four tests with weights \(x_i/[g_iH_4'(x_i)]\). For the fifth test use \(P_b\) itself: the uniform integral against \(x\,dx\) vanishes by (1), and the cardinal sum of \(x_iQ_b(x_i)\) vanishes by degree. The three other roots of \(H_4\) are simple, distinct and real. In physical coordinates the rough clocks, from the terminal backward, are \(.98169065\ldots,.80357741\ldots,.43003881\ldots,m\). Put the unmarked \(m\) immediately before the marked \(m\).

## Realize the changed low action without breaking causality

Let \(V_k\) be the span of the actual Butcher weight vectors through \(k\) vertices. Keep the six original lower-triangular rows at scale \(s\); the hidden singleton \(\mathbf h\) has its only nonzero entry at stage two and \(\mathbf f=A\mathbf h\). The scalar and defect actions on \(\{1,c,c^2,c^3,\mathbf h,\mathbf f\}\) are unchanged. On the three additional through-six inputs that vanish on the first six rows use the original normalized scalar/defect pairs \((p_i,q_i)\), integrals \(Jp_i\), and quadratic corrections \(B_i\) in the linked inlet. If \(x=c/s\) and \(K_3(x)=(x-u)(x-1+u)(x-1)\), set their normalized target values, apart from the hidden-coordinate adjustment, to
\[
                (Jp_i)(x)+(f/s^4) B_i(x)+\delta_i g K_3(x).
\]
No old rough site changes. Choose the \(\delta_i\) to make the target triple proportional to the input triple at stage seven; fix its unconstrained diagonal by choosing \(\delta_0=0\). At eight the required determinant is that of the input triples at seven and eight and the target triple at eight. Its exact zero plus the nonsingular literal prefix pivots yields all nine low actions by rowwise triangular solves. One of the two other \(\delta_i\) is nonzero, and \(K_3(\eta/s)\ne0\). Since the previously present \(fP_2(c)\) equals \(g(c-\eta)P_2(c)\), these terms give **all** \(gP_3(c)\). The remaining through-seven products and extensions introduce no further direction:
\[
                     V_7=P_6(\mathbf c)+\mathbf g\odot P_3(\mathbf c)+\mathbb R\mathbf h .
\]
The nine low inputs span \(V_6\): their six old coordinate restrictions have independent scalar/defect pivots and their three successive missing inputs have independent physical restrictions by stage nine. Products through size seven contain at most one defect, as its first appearance has grade four.

There are three missing inputs of \(V_7\) with zero entries through physical nine. Let \(B_6\) be the hull of the six rough sites there. For \(R=1,x\), interpolate \(p\in P_5\) with \(p(0)=p(s)=0,\ p(\zeta)=B_6(\zeta)R(\zeta)/Q(\zeta)\), and set \(q=(B_6R-Qp)/P\). A third input uses
\[
             p_*(x)=x(x-s)P(x),\qquad q_*(x)=-x(x-s)Q(x).
\]
The resulting input \(p(\mathbf c)+q(C)\mathbf g+d\mathbf h\) vanishes on the hidden coordinate by choice of \(d\). The third input vanishes on **every rough site**, but not on the remaining measured sites. The other two have rough direction \((1,c)\). Their projections and the extra measured value provide three independent directions by stage twelve.

For each input put \(\chi(z)=zH(s)/(sH(z))\) and interpolate the cubic \(U\) at the four virtual roots:
\[
 U(\zeta)=\frac{Q(\zeta)^2}{B_6(\zeta)}
             \big[(Jp)(\zeta)-\chi(\zeta)(Jp)(s)\big].
\]
Take the output \(W\) to be \(B_6U/Q^2\) at rough stages, \(Jp-\chi Jp(s)\) at measured stages, and zero at the hidden site. This is causal through nine. If the next three stages are rough with clocks \(z,k,l\) at nine, ten and eleven, the special output must vanish at \(k,l\), and at \(k\) the output for \(R=x-k\) must vanish. These three tests are sufficient: at ten only one input is visible; at eleven the two rough input directions are independent; at twelve the measured \(n\) adds the previously missing third input.

For precision, let \(B_5=B_6/(x-z)\) and \(D=(x-z)(x-k)\). With sums over the four virtual roots, the test at \(k\) for any input uses coefficients \(Q^2/[P'B_5D]\) on \(Jp-\chi Jp(s)\). For \(R=x-k\) the interpolated \(p\) has virtual values \(B_5D/Q\); for the special input use \(p_*\). For the special test at \(l\), replace \(D\) by \((x-z)(x-l)\). Thus the actual equations involve no normalization by a small component of the input tuple.

## Match all fourteen rough weights to the same forward and backward clocks

Let \(B_8\) be the rough hull through eleven, \(H\) the **physical** monic hull of the four terminal rough clocks in (2), and \(G=B_8HD_2\) the full monic rough hull. To preserve the scalar quadrature prescribe
\[
 D_2(\zeta)=-\frac{\kappa Q(\zeta)^3}{w_\zeta P'(\zeta) B_8(\zeta)H(\zeta)} .
\]
The interpolant with \(\kappa=1\) must have zero cubic coefficient; the nonzero quadratic coefficient then fixes \(\kappa\) by monicity. This fifth equation joins the physical stage-eight determinant and the three forward tests just described. In the five unknowns \((c_7/s,c_8/s,z,k,l)\) the certified solution is approximately
\[
              (.6323709183,.01801394975,.06079129697,.7044128712,.8370780755).
\]
On a box of radius \(10^{-130}\), the preconditioned displacement is below \(10^{-210}\) and the derivative norm below \(10^{-120}\). The two roots of \(D_2\) are real and distinct, approximately \(.2929927643,.9415896986\). Put them at stages 13,14. All fourteen rough clocks are pairwise distinct. Their individual weights are \(b_i=\kappa Q(c_i)^3/[P(c_i)G'(c_i)]\); keep the five true measured weights and set the hidden weight to zero.

For scalar degree at most 13, summing the residues of \(\kappa Q^3K/(PG)\) replaces the four virtual weights by these fourteen weights, with zero residue at infinity. The first, second, and third powers of \(g\) have cardinal numerators \(\kappa Q^2,\kappa PQ,\kappa P^2\), of degrees 2,5,8. Hence \(\mathbf b^\top g^a P_{13-3a}(\mathbf c)=0\), \(a=1,2,3\). Powers here are componentwise. The same residue argument proves all seven scalar and four marked moments of the three primitive images. With their first six rough entries zero, the remaining eight rough sites give the residues of \(\kappa U(QK+PS)/[P(G/B_6)]\), \(\deg K\le6,\deg S\le3\). Their negative virtual residues are \(w_\zeta K(\zeta)[Jp(\zeta)-\chi(\zeta)Jp(s)]\); the true measured sites complete the sum. The \(\chi\) term vanishes because \(w_z\chi(z)\) is proportional to \(z/T'(z)\) and \(\deg(zK)\le7\). Quadrature gives \(\int_0^1 KJp\) exactly. This proves compatibility of the forward action, rather than merely enclosing scalar residuals near zero.

## Make the seven adjoints complete

Put \(Y=I-C,\ \ell=\mathbf b^\top\operatorname{diag}(\mathbf g)\), \(d_j=\mathbf b^\top Y^jA-\mathbf b^\top Y^{j+1}/(j+1)\). We impose
\[
 d_0=d_1=0,\quad d_2=\gamma\ell,\quad d_3,\ell A\in\ell P_1(Y),
 \quad d_4,\ell YA\in\ell P_2(Y).
\]
On the final four rough sites the signed cardinal moments (2) provide the seven local identities: for the cardinal inputs supported on the nearest \(k\le4\) sites the scalar monomials through \(k\) specify a unique causal output on those sites and the unmarked terminal. For \(k=3,4\) the required marked compatibility follows from \(M_{j+1}/(j+1)=M_j-M_{j+1}\) at four sites and the analogous recurrence after deleting the marked \(x=1\), since the transformed moments are \(M_{j+1}-M_j\). At the immediate unmarked \(m\) predecessor, assign the four rough masses as a multiple of \(1/[g_iH_4'(x_i)]\). Their marked moments through degree two vanish, and their scalar differences \(M_{j+1}-M_j=-\lambda/[(j+1)(j+2)]\) give all transfers of \(x^j(x-1)\), \(1\le j\le3\), after rescaling by \(b_m(1-m)\). The two unmarked masses at 0 and 1 provide the remaining scalar values. Thus all seven equations have causal local solutions through physical 15.

The seven test rows on physical stages 14–20 have determinant greater than \(1.8031\cdot10^{-22}\) in absolute value. Determine the marked correction polynomials from the three closest rough columns, then solve this one seven-row linear system on every physical input column. On columns 15–20 the local solutions just constructed and uniqueness make every forbidden entry zero; all remaining columns are causal without restriction. On \(V_7\) every residual was already zero by the eleven primitive moments and earlier low actions. Hence the correction does not change \(A|_{V_7}\). The resulting \(A\) is an actual twenty-by-twenty lower-triangular matrix. It has thirteen positive, six negative and one zero output weight.

## Why the tableau has ordinary order thirteen

Through size seven, a stage column of grade \(e\) (vertices minus one) has its correct scalar polynomial of degree at most \(e\). Any nonhidden marked term is \(g\) times a polynomial of degree at most \(e-3\), and no marked term occurs below grade four. This follows directly from \(f=(c-\eta)g\), the low actions and the promoted \(gP_3\) at grade six. In products at total grade \(D\le13\), a term containing \(g^a\) thus has clock degree at most \(D-3a\). At most three marks occur. A hidden factor contributes zero because its weight is zero. The cardinal moments above consequently give the required scalar outputs for products of low columns. The same count applies with an extra explicit marked factor \(g\), charging three grades for that factor.

First prove \(\ell V_{10}=0,\ \ell Y V_9=0\) by induction on tree size. When all children have size at most six these are the marked product checks. Otherwise only one child can have size at least seven. The other factors are pure clock powers apart from hidden terms; at most two side-clock powers can occur, counting an explicit \(Y\) when present. Transfer them across \(A\): \(\ell A,\ell YA\) are respectively marked polynomials through degrees one and two, and \(\ell Y^2A|_{V_7}=0\) by the forward moments. A resulting degree-two moment is on \(V_8\), where \(\ell Y^2\) vanishes: products and \(\ell Y^2A|_{V_7}=0\) establish this directly. These are precisely the induction ranges.

Next induct to prove \(\mathbf b^\top Y^j\boldsymbol\Phi_t\) equals its continuous integral for \(|t|+j\le13\). Low products were handled above. Otherwise the unique large child \(v\) has \(|v|\ge7\), and at most five side-clock degrees remain, counting \(j\). Scalar terms transfer across \(A\) by the five complete scalar adjoints through degree four, or by \(d_5|_{V_7}=0\) at degree five. The degree-two and degree-three errors vanish by the preceding marked induction; at degree four the input has size at most eight, on which \(\ell P_2(Y)=0\). A marked side term can first arise at side grade four, as \(f=(c-\eta)g\). Through side grade five its polynomial multiplying \(g\) has degree at most two, including the external \(Y^j\): \(\ell A,\ell YA\) transfer on inputs through size eight, and \(\ell Y^2A\) is needed only through size seven. They all vanish by the same marked statements. This accounts separately for the extra clock factor in the original defect. The transferred scalar terms reproduce integration in the opposite order. Setting \(j=0\) proves all ordinary order conditions through thirteen.

Independently the replay checks all 20,299 original rooted trees, with residual magnitude below \(2.14\cdot10^{-100}\). The size-fourteen tree for
\[
 \mathbf b^\top\!C^5A\mathbf c^{\odot7}-1/112
       \in (3.99720,3.99722)\cdot10^{-9}
\]
shows the method has **exactly** order thirteen. The actual size-eight space has dimension 16: the known fourteen polynomial/marked/singleton columns and three missing primitive images span it; the four independent rows \(\ell P_3(Y)\) kill them, and a physical 16-by-16 minor has absolute determinant above \(2.55\cdot10^{-42}\). Run `python -B replay.py` with python-flint. Its only pinned mathematical dependency is the public single-defect six-row inlet. `tilttableau.tableau()` returns the clocks, weights, original defect, tilted mark, hidden singleton, and full matrix first. This is an exact real construction and outward replay, not a Lean-native proof.
