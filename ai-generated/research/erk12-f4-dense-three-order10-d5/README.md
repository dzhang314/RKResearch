# A 19-stage Kutta order-ten tableau with nine exact order-eleven conditions

This is a distinct physical \(4+15\) allocation, not a retuning of the closed \(5+14\) RK4 head. It gives a nineteen-stage explicit rational tableau of **strict order ten**, with a live late mirror, verified on all 1,205 original rooted-tree conditions through ten **and all nine original order-eleven conditions with five leaf children and one size-five child**. It does not improve the ordinary order-twelve upper bound.

## The four physical head rows

Start with the three-stage order-three Kutta tableau and append its actual output evaluation:
\[
 A_F =
 \begin{pmatrix}
 0&0&0&0\\
 1/2&0&0&0\\
 -1&2&0&0\\
 1/6&2/3&1/6&0
 \end{pmatrix}.
\]
The quadratic dense derivative row is
\[
 D(X)=\bigl(2X^2-3X+1,\ 4X(1-X),\ X(1-X),\ X(3X-2)\bigr).
\]
Its endpoints select the first and fourth physical head stages, and \(\int_0^1D(X)\,dX\) equals the fourth row of \(A_F\). For the normalized original profiles \(\mathbf F_t=(t!/|t|)\boldsymbol\Phi_t(A)\), \(D(X)\mathbf F_{t,F}=X^{|t|-1}\) through size three. This is exact: the four columns \(\mathbf 1,\mathbf c,\mathbf c^{\odot2},2A_F\mathbf c\) have determinant \(-1/4\) in the given order. Both the decoder and its integral are verified on these actual short trees.

## The first two honest contact equations are necessary for this scaffold

Put \(T=1-X\), \(K=T(T-1)\), \(Q=K^2\), and \(Jg(T)=\int_T^1g\). For a short input \(t\), meaning all immediate children have size at most three, its compensated source is \(h_t=X^{|t|-1}-D(X)\mathbf F_{t,F}\). Through size four the four head roots span \(K\mathbb R[T]_{\le1}\), not the old single \(Q'\) direction. For example, in \(X\) the size-four tree whose children are a leaf and a two-vertex chain gives \(X^2(X-1)\); the size-four chain gives \(X(X-2)(X-1)\). They span the two-dimensional space. Thus the chosen honest rows must integrate **two** distinct original size-four combinations. These are the individual primitives in the first two original size-five single-child conditions; equality on each honest row is an additional construction condition, not a claim that arbitrary order five makes each row honest.

In the strict base, the first honest clock \(b\) can only tap the rough clock \(a\). Write \(L_b\) for its coefficient. The honest equations give
\[
             L_b K(a)=JK(b),\qquad L_b Q'(a)=-Q(b).
\]
Here \(a,b\ne0,1\). The case \(b=-1/2\) is impossible: \(JK(b)=0\) would force \(L_b=0\) while \(Q(b)\ne0\). Otherwise the two equations give
\[
              a=\frac12+\frac{3b^2}{2(2b+1)}.
\]
It cannot be zero over the reals because \(3b^2+2b+1>0\); \(a=1\) occurs only at \(b=1,-1/3\) and is excluded. The case \(Q'(a)=0\) would require \(a=1/2\), hence \(b=0\), also excluded. The example uses \(b=1/5,a=19/35\), with all honest clocks distinct from \(a\).

## Exact new size-five compensation space

Use the base coordinates consisting of the rough stage, twelve honest nonendpoint stages, and the retained reflected-zero stage. For any stage vector \(\mathbf v\), its compensated base part is \(\mathbf v_{\rm base}-ED\mathbf v_F\); the mirror correction is separate. Write \(S_m\) for the span of these parts of original profiles through size \(m\). The true size-four honest primitives above make all external honest \(\mathbf F_t\) through size five scalar. Size-five short inputs have span \(E(K\mathbb R[T]_{\le2})\), as checked from their coefficients.

The old head endpoint is **not** truthful at size five. Let \(\tau_A\) be the size-four mixed root just described and \(\tau_B\) the size-four chain, and put \(\sigma_A=[\tau_A]\), \(\sigma_B=[\tau_B]\). Their normalized old endpoint values are \(4/3\) and \(0\); the corresponding compensation values at the actual retained reflected-zero endpoint are therefore \(-1/3\) and \(1\). The combination \(\sigma_B+3\sigma_A\), interpreted linearly on weight vectors, has endpoint-zero polynomial part. At the rough row it differs from that polynomial by
\[
           -4\int_0^{1-a}\bigl(h_{\tau_B}(X)+3h_{\tau_A}(X)\bigr)\,dX=-4Q(a)\ne0 .
\]
(The factor four is the literal size of the child.) Thus the combination yields the pure rough coordinate after subtracting the short polynomial part. An independent boundary polynomial direction comes from either unary root on its own.

Conversely, for every original tree of size at most five the polynomial part has degree at most four and vanishes at the old origin \(T=1\); the only rough correction is a multiple of the rough coordinate, since all actual grade-four primitives are honest away from the rough pair. Hence exactly
\[
              S_5=E\bigl((1-T)\mathbb R[T]_{\le3}\bigr)
                        \ \oplus\ \mathbb R e_r .
\]
The replay checks that the actual full profile matrix and this indicated basis both have rank five and the same span. This replaces the rank-four size-five space for the older \(5+14\) head.

## Exact order-ten construction

The chronological raw allocation is one rough stage, twelve honest stages, one mirror, and one retained endpoint. The honest reflected clocks are \(1/5,1/13,2/13,\ldots,11/13\), in that order. The scalar mass is the cardinal integration rule on these clocks and \(0,1\), exact through degree thirteen. The old head contributes only the mass at the scalar origin; the retained endpoint carries all of the reflected-zero mass. The rough and mirror scores \(1,-1\) exactly cancel on scalar polynomials at clock \(a\).

For the true extension of a compensated profile in the base, the decoder correction is cubic and zero at both endpoints: the values of \(D(0),D(1)\) and \(\int D\) are the actual head rows used above. Reflected leaf marking also gives a polynomial correction of degree at most three, zero at both endpoints. The mirror correction is literal \(-\nu\) on the compensated coordinates, and the terminal transmits the mirror-minus-rough profile with coefficient \(-a/\lambda_w\). Thus the unmarked residual is identically zero when \(D_0=-\nu\). Here \(D_j=\lambda^{\mathsf T}T^jB-\lambda^{\mathsf T}T^{j+1}/(j+1)\) in the compensated base.

Use \(D_0=-\nu,\ D_1=-a\nu,\ D_2=-2av\nu/3\), where \(v=11/13\) is the last honest clock. The last two donor columns give the literal two \(\nu\) values, determining its linear numerator over \((T-1)P'_{12}\) with \(P_{12}\) the monic polynomial of the honest clocks. Let \(N=\nu B\). The last three donor columns are square systems in the available receivers. Solve them first and interpolate a quadratic multiplier \(N/\nu\) through those three actual values. This is not an affine multiple fit or a requirement imported from the old RK4 head. The fourth-last column has four possible receivers and four fixed linear reads (the three pure reads and \(N\)); its determinant is checked before solving it. These four literal late columns determine the baseline cubic numerator of \(D_3\) over \((T-1)P'_{12}\), and allow a controlled quartic that vanishes at precisely those four clocks.

The other equations are linear from this point, in \(W_{ij}=\lambda_i B_{ij}\). In addition to the two honest grade-four primitives, use the fitted \(N,D_3\) on every column, and
\[
             (T\nu)B S_5=0,\qquad
             N B S_5=0,\qquad
             D_3 B S_5=0,\qquad
             D_4 S_5=0,\qquad D_5 S_4=0 .
\]
These spaces use the **actual** size-five rank-five basis from the new head. To see the order budget, every external non-scalar compensation through size seven, apart from the rough direction and scalar polynomials, comes from one leading child of size five or six. With only one such child the grade-six compensated space is contained in the sum of the pure degree-five polynomial evaluations vanishing at the origin, \(e_r\), and \(B S_5\); the grade-seven space additionally uses \(B S_6\) and \(T B S_5\). The cofactor identities and displayed constraints annihilate the required parts: \(\nu\) on \(S_7\), \(D_3\) on \(S_6\), \(D_4\) on \(S_5\) and \(D_5\) on \(S_4\). Thus the mirror agrees with the rough stage through size eight. In any order-ten mixed root with a size-four child, its primitive error is supported on the signed pair by literal grade-four honesty, and the other primitive there agrees at the two copies. The two-error contribution cancels. An original root with two size-five children first occurs at order eleven and is not claimed.

## The independent order-eleven conditions and the exact rational lift

Order eleven requires \(D_5S_5=0\). The previously paid \(D_5S_4=0\) leaves three inputs, \(E(KT^2),E(JK),e_r\), representing \(S_5/S_4\). The three equations are the single-error marks on three primitive directions: the original size-five errors \(B E(KT^2)-EJ(KT^2)\), \(B E(JK)-EJ^2K\), and \(B e_r\), with the rough-part subtraction understood. They are not the mixed Gram conditions on pairs of these vectors.

For the baseline fitted cofactor the three marks have only two independent movable outputs. The fixed combination in this particular mesh is
\[
       253605625\,E(KT^2)-3601500\,E(JK)+7204608\,e_r.
\]
To repair this, add \(s\) times the quartic vanishing at the four fixed late clocks to the numerator of \(D_3\), scaled by that numerator's value at the last honest clock. This introduces a genuine cofactor direction while keeping all its physical late pins and the literal \(N\) values. Pay two of the new equations, \(D_5e_r=D_5E(JK)=0\), in the first solve.

The exact solver holds an 84-column pivot on 115 equations. The cofactor lift changes **three** of its coefficient rows, and changes several right-hand sides. Using the inverse of the three-by-three update, it obtains a rational function of \(s\) for the tableau. The replay verifies all 115 equations as polynomial identities after multiplication by the un-canceled update determinant. The value of \(D_5\) on the displayed combination is linear-fractional in \(s\). Its exact zero is
\[
 s=\frac{80500538533109171098457526503419023311569876920226653840939259600}
        {24128732935468121532376142114247354365305940934807711778221055979}.
\]
The update determinant and the reduced denominator are both verified nonzero at the chosen root. Thus the third mark is exact as well. No real root search or numerical fitting is used.

## Original-tree replay and remaining scope

Run `python3 erk12-f4-dense-three-order10-d5-20261204.py` with SymPy. There is only one reconstructed physical tableau, at the repaired cofactor. The source checks exact membership and annihilation of the actual compensated profile spaces through sizes \(7,6,5,5\) for \(\nu,D_3,D_4,D_5\), then independently recomputes the original rooted weights of the full nineteen-row matrix. It verifies all 1,205 conditions through ten and all nine order-eleven five-leaf conditions, using the actual size-five rooted children, not just their scalar models.

The pinned digest is `0ab014be4718707b23215d2211a171081ddd334669c1e7a31587a396974f1146`. It is over the 1,205 lines `size:tree_tuple:numerator/denominator`, in the script's canonical recursive order, from the computed original elementary weights with the displayed normalization. The first size-eleven failure has four leaf children and a size-six bush; the trace prints the exact residual. All 45 original size-five plus size-five mixed roots still fail. This makes the tableau **strictly order ten**, not an order-eleven tableau. The first rough/mirror difference is at size nine; blocking the nonzero transmission changes a literal size-ten unary weight.

The new comparison isolates what is still unearned: degree-five compensation in the \(D_4\) equations, actual chronology restrictions from \(\nu S_8\) and \(D_3 S_7\), and the six signed Gram entries of the three primitive directions. The earlier order-nine and unrepaired order-ten points are superseded and are not inputs to this replay. This construction changes no ordinary order-eleven or order-twelve upper bound.
