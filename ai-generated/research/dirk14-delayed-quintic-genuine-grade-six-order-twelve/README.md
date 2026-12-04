# A delayed measured stage realizes the full four-dimensional quintic profile

We construct a real 20-stage DIRK tableau of **exact order twelve** on the [quintic double-pole geometry](../dirk14-quintic-double-pole-zero-model-basis/README.md). Its first nonorigin measured stage constructs, rather than annihilates, the necessary fourth zero-model vector of tree size seven. Both independent size-seven extension formulas, all seven complete adjoints, and the three additional projected moments hold on the original twenty rows. This is not a new unrestricted order-fourteen stage bound.

## Force the correct line before fitting the scalar quadrature

Use normalized clock $x=c/\ell$ and $u=(5-\sqrt5)/10$. Begin with the first five rows of the scaled Lobatto inlet, at $0,u,1-u,u,1$; the second physical stage is hidden. Insert a fourth rough row at $a=28/25$ before the measured row, which will occur at a **new** normalized clock $e$. Its mark is denoted by $z$. The seven low inputs are $1,x,x^2,x^3,x^4,h,f$, with the same lower targets as in the predecessor, in normalized coordinates. The scalar powers and $h$ uniquely determine the new six-entry rough row. Its action on $f$ gives a quadratic in $z$: the row is affine in $z$, and its new marked input is $z$. We choose the regular root $z=-0.026241897479287\ldots$.

Fit the size-seven defects $\widehat A x^5-x^6/6$ and $\widehat A(xf)$ on the **original three** roughs by $f$ times quadratics. Here $\widehat A=A/\ell$ and products are entrywise. Call the remaining two entries at the fourth rough $E_a,F_a$; the required hidden corrections are retained. For an as-yet unspecified clean-marked input $e$ let $E_e,F_e$ be the corresponding remaining entries. The two defects must have the same dependence on the one remaining true profile: $E_aF_e-F_aE_e=0$.

To compute this condition without mistaking a singular solve for a solution, let $T$ be the quartic matching the five marks on the distinct donor clocks $0,1-u,u,1,a$; the hidden tap of the measured row is zero. Let $B$ be their monic hull and $J$ integration from zero to the argument. The measured row integrates any quartic and annihilates the marked input. Its self-tap is therefore $JT(e)/T(e)$ provided $T(e)\ne0$. It follows that
$$
 E_e=B(e)JT(e)/T(e)-JB(e),\qquad
 F_e=J(XT)(e)-eJT(e)+[X^4]T\,E_e .
$$
**qprefix.py** clears $T(e)$ before doing any root calculation. Over the exact two successive quadratic algebras, first for $u$ and then for the chosen rough mark, its degree-ten numerator has the identity
$$
 T(e)(E_aF_e-F_aE_e)=\alpha e^4(e-1)^2 K(e)^2,
 \qquad \alpha\ne0,\quad K\ \text{monic quadratic}.
$$
Both the zero remainders and nonzero leading scalar are checked with exact rational arithmetic; this proof is for the indicated $a$, not a claim about all fourth clocks. The chosen root $e=0.42889209057039\ldots$ of $K$ has $T(e)\ne0$, a nonzero seven-donor determinant, and all four finite residuals nonzero. The other poles of the displayed measured formula are not solutions.

## Fit the scalar geometry and the fourth vector simultaneously

Fix $\ell=3/4$. The directly measured sites are $0,e\ell,m,n,1$. Determine the quintic $P$ and pole $\tau$ by the predecessor's four orthogonalities and three original mark equations, using marks normalized by $\ell^4$. Write $H(z)=\int_0^1[(MP)(x)-(MP)(z)]/(x-z)\,dx$, with $M$ the measured-site hull. The precursor's distinguished fourth vector, in an immaterial overall rescaling, is $L(c)/(c-\tau)$ on rough sites and $c/H(c)$ on nonorigin measured sites, where
$$
 H(X)L(X)\equiv X(X-\tau)\pmod{P(X)},\qquad \deg L\le4 .
$$
Subtract a unique $f$ times quadratic so its first three rough entries vanish; call this normalized vector $v$. Neither its norm nor its nonorigin measured entries are affected by this subtraction (the three subtracted columns belong to the zero-moment spaces). Give its hidden coordinate value zero. The two remaining scalar equations are
$$
 P(a\ell)=(a\ell-\tau)z,\qquad E_a v_{e\ell}=E_e v_{a\ell}.
$$
The proved proportionality, with nonzero residuals, gives the corresponding $F$ identity as well. A **separate** two-dimensional contraction in **qmatch.py**, not an assertion inferred from small residuals, proves real $m=0.23424132486962\ldots$, $n=0.87925989743640\ldots$ with $\tau=-0.7872109727908\ldots$. Its Jacobian determinant is approximately $-417.56664$. The common fourth-to-measured residual ratio is approximately $-4.41539121148$, well away from zero. The physical abscissa of stage seven is $e\ell=0.32166906792779\ldots$.

## Verify the subsequent physical donors

The new two forward targets can now be specified **at every stage** by $x^6/6+fU_2(x)+\mu v$ and $fV_2(x)+\nu v$, where $U_2,V_2$ are the initial fitted quadratics and $\mu=E_a/v_{a\ell}$, $\nu=F_a/v_{a\ell}$. Each target has its original additive hidden component. At a candidate eighth rough clock $t$, subtract the linear combinations of the seven low inputs matching each new input on the first seven rows. This leaves two input residuals and two target residuals. The new diagonal times the two input residuals must give the target residuals. Clear the known nonzero rough denominator: the resulting two-by-two determinant is a degree-thirteen polynomial. A strict sign bracket near normalized $t=0.84201357\ldots$ with a nonzero input residual gives an actual eighth donor at physical $c_8=0.631510176853\ldots$, with $a_{88}=-0.1321562857\ldots$.

Retain the five prescribed early roughs, choose five other preliminary roughs, and obtain the last four by the virtual cardinal quartic. Its four roots are each strictly bracketed by consecutive simple virtual roots. The ninth physical donor makes the nine forward inputs independent, so subsequent lower-triangular rows exist by a single square solve. Then enforce the seven physical adjoints as in the predecessor. Their corrections leave the forward equations unchanged: the new $v$ pairs to zero with the scalar and marked rows among those seven, by the exact fourteen adjoint-context cancellations in the predecessor. The actual eight- and nine-donor determinants and all nine forward/seven reverse identities are verified on the constructed coefficients.

## A rank-one correction supplies order twelve

Let $V_7$ be the span of stage weights through tree size seven. The nine forward actions give
$$
 V_7\subseteq \mathcal P_6(c)+f\mathcal P_2(c)+\mathbb Rv+\mathbb Rh .
$$
This follows by the rooted-tree recurrence: through cost three the only new term is hidden; at cost four the first marked term is $f$; at cost five it is $f$ times affine polynomials; at cost six it is $f$ times quadratics plus $v$. A componentwise product with the hidden line is again hidden. The right side has twelve independent columns on the displayed first thirteen coordinates. Because $\mu\ne0$, the fourth vector is a genuine tree combination, not just a fitted column.

Put $y=1-c$ and let $r=(bgy^2)^\top$, with juxtaposition in a row meaning componentwise multiplication. Impose the extra projected row $rA|_{V_7}=0$. On the existing nine forward inputs it already vanishes, by the genuine scalar and marked moments. Only three remaining columns need treatment: $x^6,x^2f,v$. Find a column $u_0$ supported on the last eight stages, annihilated by the seven complete adjoints, with $ru_0=1$. Find a row $w$ on the first thirteen coordinates that vanishes on the nine inputs and equals $-rA$ on those three additional columns. The exact outward invertible minors in **qrepair.py** guarantee these two ordinary linear solves. Replace $A$ by $A+u_0w$. Every possible new entry has row index at least thirteen and column index at most thirteen. Thus the tableau remains lower triangular, including its allowed diagonal. All nine forward targets and seven full adjoint equations are unchanged, and the required extra projection follows by direct multiplication.

To prove ordinary order twelve, use the predecessor's tree argument with cost budget eleven. At most one child of size greater than six can occur; follow it until only smaller children remain. Before extending such a child, at most four vertices have been spent. At cost four the only left row requiring an extension outside the seven complete equations is $bgy^2$. In that case the child must have size exactly seven, so the new projection evaluates it as zero. All other extensions give a scalar row of degree at most the cost, with a possible marked correction $bg\mathcal P_4$ at cost five (at costs three and four, respectively $bg\mathcal P_0$ and $bg\mathcal P_2$ suffice). The forward factors of cost six now have $f\mathcal P_2+\mathbb Rv$ as their marked part. For a pure scalar left row, a $v$ at cost six can be paired with a scalar of degree at most five, or with one $f$ factor of cost at least four and at most one more clock. These vanish by $bv\mathcal P_7=0$ and $bgv\mathcal P_4=0$. With a marked left row the greatest new case is $bg\mathcal P_4$ paired with $v$ alone, which is zero by the same equations. Remaining $f$ terms use the cardinal $bg$ and $bg^2$ moments within degrees ten and seven. This proves all the equalities on the exact real solution.

The [direct replay](expected.txt) verifies all 7,813 original trees through twelve, with worst outward residual below $3.1\cdot10^{-89}$. A genuine size-thirteen residual is approximately $-6.51361881529\cdot10^{-8}$. There is also a structural failure: the signed square $\sum b_iv_i^2$ is approximately $57,563,978.74047$, not zero. Since $v$ is a zero-model combination of weights through size seven, its componentwise square would have zero elementary weight at order thirteen. This is a defect of these scalar data, not a proof against all twenty-stage DIRK methods. The new geometry was required for the fourth-vector condition, not to improve the order-fourteen upper bound.

Run **python -B replay.py** and **python -B export.py** with Python 3 and python-flint 0.9.0. The source argument and isolating intervals define exact real coefficients; the exported tableau is an outward display. The preceding quintic packet is pinned recursively. This is a mathematical and certified-arithmetic result, not a Lean-native order theorem.
