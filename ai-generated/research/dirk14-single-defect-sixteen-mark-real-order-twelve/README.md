# Sixteen individually marked real stages and a 20-stage method of order exactly twelve

The [single-supported-defect obstruction](../dirk14-single-defect-lobatto-size-seven-rank-floor/README.md) requires a twelfth direction by tree size seven. This construction supplies \(\mathbf c^{\odot3}\odot\mathbf f\) as that direction. The formerly hidden fourth stage now carries nonzero output weight. The finished method has nineteen weighted stages: sixteen marked and three unmarked, as opposed to fourteen marked and four unmarked in the previous chart. This is a new realization of known order twelve, **not** the sought order-fourteen method.

The entries of its actual tableau are returned by tableau.tableau(): the first five returned objects are \(\mathbf c,\mathbf b,\mathbf f,\mathbf h,A\). All scalar coefficients are real algebraic, specified by exact rational data, explicit linear systems, square roots, and isolated simple polynomial roots.

## Earn the low-stage trace

In coordinates normalized by \(s=.923664805205\), start with the single-defect six-row Lobatto inlet in the linked proof. We use \(u=(5-\sqrt5)/10\), the interior split zero, and the three scalar-input polynomials \(P_j,Q_j\) and primitive corrections \(B_j\) from (4)–(5) there. The corresponding input columns vanish at the six old rows after adding the appropriate multiple of \(\mathbf h\). At a fresh normalized clock \(x\) with normalized mark \(z\), they evaluate to \(E_j=P_j(x)+zQ_j(x)\). Here \(z\) is the physical mark divided by \(s^4\).

The quintic and mixed marked inputs, unlike the quartic \(N\), may use a cubic multiple of the mark at size seven. Thus replace \(B_j\) for \(j=1,2\) by
\[
 \widetilde B_j\coloneqq B_j+\eta_j(x-u)(x-(1-u))(x-1),\qquad \widetilde B_0\coloneqq B_0.
 \tag{1}
\]
At stage seven fix \(x=.457,\ z=.015283994452697356\). The required diagonal is \((JP_0+zB_0)/E_0\); it determines the two \(\eta_j\) from \(JP_j+z\widetilde B_j=\sigma E_j\), both nonzero. At the eighth clock .87389 take the root in \((.06105634,.06105635)\) of the quadratic
\[
 \det\big(E^{(7)},\,E^{(8)},\,(JP_j(x_8)+z\widetilde B_j(x_8))_{j=0}^2\big)=0 .
 \tag{2}
\]
Its leading coefficient is nonzero and its discriminant positive. This is a true lower-triangular constraint on two available taps, not an interpolation condition on output weights.

There are six independent older inputs \(1,c,c^2,c^3,h,f\) on the first six coordinates. Add the three vanishing inputs one by one at stages seven, eight, nine: use the first \(7,8,9\) inputs, respectively, to solve for a row. The remaining identities in rows seven and eight follow from (1)–(2), and the three-condition input minor at nine is nonsingular. Later rows use the same nine input columns. The action on \(A f\) is an affine multiple of \(f\) plus a multiple of \(h\), determined by the first six rows. The scalar part of every prescribed output is the integral of the scalar part of its input. Multiplying the normalized tableau by \(s\) restores physical times.

Consequently the actual through-six and through-seven spans are \(P_5+fP_1+h,\ P_6+fP_3+h\), of dimensions nine and twelve. For this assertion, \(P_j\) denotes polynomials in the stage clock of degree at most \(j\), and a named vector in a sum denotes its span. Extension follows from the nine assigned actions. Products through these sizes add no other column: \(h\) is supported only at stage two, and its square is \(h_2h\). Conversely the nonzero cubic correction at seven, after removing known lower columns, gives \(c^3 f\); the indicated two physical minors are nonsingular.

## A real sixteen-site quadrature

Let \(T\) be the degree-eight combination of shifted Legendre polynomials of degrees \(6,7,8\) vanishing at \(0,s\), normalized by taking the degree-eight coefficient to be one. Three of its roots \(0,s,m\), with \(m\in(.0632,.0634)\), are the unmarked measured abscissae; the other five are denoted \(\zeta\). At the five known physical marks in stages \(3,4,5,7,8\), interpolate the quartic \(S\) from \(S(t)=\kappa T(t)/f(t)-f(t)\), taking \(\kappa=1/1000\). At the ninth-stage abscissa \(s(.83587)\) and at the terminal clock 1, choose the nonzero branch of \(z^2+S(t)z-\kappa T(t)=0\) specified in geometry.py.

We seek sixteen distinct marked roots of
\[
 G\coloneqq F^2+SFL-\kappa T L^2,\qquad
 f(t)\coloneqq F(t)/L(t),\qquad b(t)\coloneqq \kappa L(t)/(f(t)G'(t)).
 \tag{3}
\]
Use \(\deg F=7,\deg L=4,\deg G=16\). For \(H(t)=\int_0^1 T(x)/(x-t)\,dx\) at a root of \(T\), prescribe \(F(\zeta)=-1/H(\zeta)\). Write \(F=F_4+\prod_\zeta(x-\zeta)P_2\) using this degree-four interpolation. With \([x^4]L=10000\), the seven prescribed marked values \(F(t)=f(t)L(t)\) uniquely determine the three coefficients of \(P_2\) and the four remaining coefficients of \(L\). Those seven clocks are therefore exactly roots of \(G\). The degree-nine cofactor has nine further real roots, each in its own sign-changing interval centered near
\[
 -1.7159240,\ .0362216,\ .1585571,\ .3307645,\ .4545494,\ .5849894,\ .8633139,\ .9531809,\ 1.3535374.
\]
They and the seven prescribed roots are pairwise separated by more than .0295. All required denominators are nonzero. At each of the three unmarked sites put \(b(t)=(H(t)+1/F(t))/T'(t)\); stage two has weight zero. There are thirteen positive and six negative individual weights. Although a mark and an unmarked site share the old clock \(s\), they are separate physical stages.

Scalar quadrature is exact through degree thirteen. For a test \(p\in P_{13}\), sum the residues of \(\kappa pL^2/(FG)\) and \(p/(FT)\). There is no residue at infinity; at zeros of \(F\) their sum is regular because it equals \(p(F+SL)/(TG)\). Thus the marked contribution is \(-\sum_{T(t)=0}p(t)/(F(t)T'(t))\). The interpolation at unused roots and the weights at measured ones convert this to quadrature on all eight roots with weights \(H(t)/T'(t)\), exact because \(T\perp P_5\).

Cardinal interpolation on the sixteen simple roots gives
\[
 \sum_i b_i f_i p(c_i)=0\ (p\in P_{10}),\qquad
 \sum_i b_i f_i^2 p(c_i)=0\ (p\in P_7).
 \tag{4}
\]
The numerators are \(\kappa Lp,\kappa Fp\), of degree at most fourteen. Using \(f^2=\kappa T-Sf\) on all weighted stages likewise gives zero third-mark moments through degree two. All sixteen \(b_if_i\) are individually nonzero, with magnitude exceeding \(7.61\cdot10^{-13}\).

## Complete the higher rows without changing the actual low-stage output

Write \(Y=I-C,\ \ell^\top=\mathbf b^\top\operatorname{diag}(\mathbf f)\), and \(d_j=\mathbf b^\top Y^jA-\mathbf b^\top Y^{j+1}/(j+1)\). The terminal clock is one. In order, use corrections on the last two and last three rows to set
\[
       d_0=d_1=0,\qquad d_2=\gamma\ell^\top Y .
 \tag{5}
\]
The nonzero marked penultimate stage fixes \(\gamma\) there; the terminal entry is already zero. Next fit each of the two current rows \(d_3,\ell^\top YA\) on stages 17,18,19 by a combination of \(\ell^\top Y,\ell^\top Y^2,\ell^\top Y^3\). Their terminal entries are zero. On the last five rows set \(d_3,\ell^\top YA\) equal to those fits identically while preserving the three preceding rows. All forbidden upper-triangular corrections are zero: at the four terminal columns the prescribed change is already zero. On the last nine rows enforce
\[
        d_4|_{V_7}=(\ell^\top A)|_{V_7}=(\ell^\top Y^2 A)|_{V_7}
          =(\ell^\top Y^3 A)|_{V_7}=0 .
 \tag{6}
\]
The earlier five full rows stay fixed. Each correction uses the first twelve coordinate columns, which carry a nonsingular \(V_7\) basis minor; the last nine physical rows start at stage twelve, so these corrections are causal. The other required small systems are also nonsingular and checked with outward arithmetic.

None of the corrections changes \(A|_{V_6}\). For (5) the required weighted evaluations on \(V_6\) are already true by the prescribed low action, scalar integration and (4). The same reasoning applies to \(d_3,\ell YA\) since their fitted marked combinations vanish there, and to (6). Solving by the independent row patterns preserves the action on each such input. Thus these are statements about the completed physical tableau.

## Why all order conditions hold through twelve

For a tree \(t\), let \(p_t\) be its exact polynomial weight: the one-vertex tree gives 1, extension integrates from zero and rooted sum multiplies. A stage product made from known columns of sizes at most seven has scalar part \(p_t\). In its other terms, \(h\) is invisible to the output and the marked powers are covered by (4): at total grade (vertices minus one) at most thirteen, a single mark may carry clock degree ten, two marks at most seven, and three marks at most one. Indeed \(f,cf,c^2f,c^3f\) first cost respectively \(4,5,6,6\) grades in the known spaces. Products of known columns with an additional indicated marked factor obey the same counting rule.

For the induction, first note \(\ell^\top Y^j\boldsymbol\Phi_t=0\) for \(1\le j\le3,\ |t|\le8\). When each child has size at most six this is the marked product calculation just described, since \(fY^j\) costs at most six grades. Otherwise \(t\) is a single extension of a size-seven input; the vanishing follows from (6) or the full \(\ell^\top YA\) formula. In the latter case its three constituent marked rows annihilate \(V_7\) by (4). In addition \(\ell^\top Y\boldsymbol\Phi_t=0\) through size nine: the product case costs at most \(8+5\) grades, and a large child leaves at most one side leaf. For an extension use the complete \(\ell^\top YA\) identity and the size-eight conclusion. With a side leaf use \(C Y=Y-Y^2\) and the identities on a size-seven input.

Now prove exactness of \(\mathbf b^\top Y^j\boldsymbol\Phi_t\) when \(|t|+j\le12\), by induction on \(|t|\). If every child has size at most six, this follows from scalar quadrature and the product calculation. Otherwise there is only one large child \(v\), with \(|v|\ge7\); let \(k\) be the sum of the sizes of the other children. Then \(j+k\le4\). Their product has the expected scalar factor proportional to \(c^k\), with possible \(h\)-terms that have zero weight. A marked side correction is possible only when \(k=4,j=0,|v|=7\); this contributes zero by \((\ell^\top A)|_{V_7}=0\). Expand the scalar factor times \(Y^j\) in powers \(Y^i\). For \(i=0,1\) the adjoints transfer exactly by (5). For \(i=2\) the error is a multiple of \(\ell^\top Y\) on a child of size at most nine; for \(i=3\) it is a marked polynomial through \(Y^3\) on size at most eight. Both were just established. For \(i=4\) the input has size seven, so (6) suffices. The transferred term is \(\mathbf b^\top Y^{i+1}\boldsymbol\Phi_v/(i+1)\), in the induction range, and the matching scalar identity is integration in the opposite order. Taking \(j=0\) proves ordinary order twelve. This is an algebraic proof of equality, not an inference from intervals containing zero.

As an independent check replay.py enumerates all 7,813 original rooted trees through twelve. It also separates a size-thirteen defect in \((-.008562,-.008561)\): its root has two children, the three-leaf star and the seven-leaf star. The construction is not order thirteen. Run replay.py with Python and python-flint. No Lean or new unrestricted stage-count result is claimed.
