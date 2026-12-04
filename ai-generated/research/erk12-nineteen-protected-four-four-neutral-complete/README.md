# Complete exclusion of the original neutral protected four/four chart

**Theorem.** No real strictly explicit nineteen-stage tableau of ordinary order twelve has all of the following actual properties:
\[
 \mathbf b^\top\! A=\mathbf b^\top(I-C),\quad
 (\mathbf b^\top\! A)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,
 \quad(\dim L_4,\dim L_5;r,q)=(4,5;4,4),\quad BF_6\subset K .
\]
Here \(B=\operatorname{diag}(\mathbf b)\), \(C=\operatorname{diag}(\mathbf c)\), and \(r,q\) are the actual forward and adjoint lengths modulo the maximal clock-invariant subspaces \(U\subset F_6\) and \(K\subset L_5\). This statement does **not** exclude the nonneutral four/four chart or nineteen stages in general.

It suffices to rule out the last five-site chronology. Indeed the [invariant advance](../erk12-nineteen-protected-four-head-invariant-advance/README.md) is already impossible. For an escaping advance the [square and marker classification](../erk12-nineteen-protected-four-head-neutral-square/README.md) gives either the [excluded six-root nonidentity](../erk12-nineteen-protected-four-four-neutral-six-root-complete/README.md) or the complementary identity. In the latter the [literal case](../erk12-nineteen-protected-four-four-neutral-complementary-literal-complete/README.md) and [two positive accessory roots](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-complete/README.md) are excluded; the [nonliteral geometry](../erk12-nineteen-protected-four-four-neutral-complementary-nonliteral/README.md) requires at least one. With exactly one, the [original physical-stage census](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-three-exterior-prefix/README.md) leaves the first honest positive \(a\) at 10, the three exterior raw stages at 11, 12, 13, and four honest positive stages and **one** defective raw \(R\) at 14–18. Stage 18 is honest. We distinguish the two possible types at stage 14.

## A fixed matrix and two different grades

Write \(x_1,\ldots,x_4\) for the four later honest abscissae in physical order, \(s_i=1-x_i\), and \(z_1,z_2,z_3\) for the three exterior reflections in physical order. They are distinct from each other and from the four \(s_i\). In this proof the subscript \(q\in\{1,2,3,4\}\) denotes the *index* of the honest stage paired with \(R\), not a head length. The actual signed row is \(\mathbf h^\top=2\mathbf b^\top(I-C)A-\mathbf b^\top(I-C)^2\). Inputs of grades six and seven that vanish through stage 10 satisfy the actual four-peer row \(\boldsymbol\ell^\top\in K\); in particular their value at \(R\) equals \(\kappa\) times their honest \(q\)-value for a fixed nonzero \(\kappa\). Write \(H_i=h_i\) on the three single honest sites and \(H_q=h_q+\kappa h_R\); all \(H_i\ne0\). This replacement is **not** made on grade-eight vectors.

Let \(J\) denote the primitive vanishing at zero, \(F\) the monic polynomial on \(0,a,x_1,\ldots,x_4\), \(G=JF\), and \(l_i\) the cardinal polynomial at \(x_i\) on the full seven honest nodes, including 0 and 1. In the adjoint matrix convention set
\[
 N_{ij}\coloneqq Jl_i(x_j)-G(x_j)Jl_i(a)/G(a). \tag{1}
\]
The honest advance of a grade-six input supported after \(a\), with zero terminal value and honest coordinates \(\mathbf u\), is \(N^\top\mathbf u\). A grade-seven input with the same support and honest values \(\mathbf v\) has honest advance
\[
 (N^\top\mathbf v)_i+\theta L_i,\qquad L_i\coloneqq G(x_i)(x_i-a), \tag{2}
\]
for some real \(\theta\). These are the [actual scalar models and correction spaces](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-first-eleven/README.md); the advance vanishes at \(a\), fixing the constant part of the correction in both grades.

The three exterior sites constrain the four unknown \(H_i\) before using stage 14. Define
\[
 d_i\coloneqq\prod_{j\ne i}(s_i-s_j)^{-1},\qquad
 \xi_i\coloneqq H_i(s_i-z_3),\qquad u_i\coloneqq d_i/\xi_i. \tag{3}
\]
The [first two exterior stages](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-complete/README.md#the-first-two-raw-sites-force-two-quadratics-to-share-a-root) force the two polynomials with nodal values \((N\boldsymbol\xi)_i/\xi_i\) and \((N\operatorname{diag}(\mathbf s)\boldsymbol\xi)_i/\xi_i\) to have degree at most two and common root \(z_2\). The preceding physical-stage census [justifies this transfer at grades six and seven](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-three-exterior-prefix/README.md#one-later-q-raw-places-all-three-exteriors-before-the-other-scores); no last-stage weight from the literal case is transferred. In particular \(\mathbf u\) is attainable in grade six by completing only the third exterior and restoring the physical \(q\)-pair. Its advance vanishes at all three exteriors. The three grade-seven signed moments then give \(H_i(N^\top\mathbf u)_i=\eta d_i\) for some \(\eta\ne0\), because \(N\) is invertible. Thus
\[
 \mathbf v\coloneqq N^\top\mathbf u
     =(\lambda I+\eta\operatorname{diag}(\mathbf s))\mathbf u,\qquad
 \lambda=-\eta z_3,\qquad H_i v_i=\eta d_i . \tag{4}
\]
In particular none of the \(u_i\) or \(v_i\) can vanish.

We now use a **new grade-seven input**: prescribe \(\mathbf v\) at the four honest sites, \(\kappa v_q\) at \(R\), and zero everywhere else, including all three exteriors and the terminal. It annihilates \(\boldsymbol\ell^\top\) and all three signed moments by (4), since the \(d_i\) annihilate every quadratic. These rows span the whole grade-seven annihilator, so this input really belongs to grade seven. Its actual grade-eight advance is zero at stage 14. The grade-eight rows are \(\mathbf h^\top,\mathbf h^\top(I-C)\).

## If stage 14 is honest

It must be \(x_1\). In (2), vanishing at both \(a\) and \(x_1\) determines the entire honest advance \(E^\top\mathbf v\): equivalently, in (1) replace \(Jl_i(a)/G(a)\) by the affine polynomial interpolating \(Jl_i/G\) at \(a,x_1\). The true grade-eight row \(\mathbf h^\top((I-C)-s_qI)\) kills both sites with reflection \(s_q\); every earlier exterior advance is zero. Therefore
\[
 \sum_{i\ne q}\frac{d_i(s_i-s_q)}{v_i}(E^\top\mathbf v)_i=0 . \tag{5}
\]
The true terminal signed entry is zero, so the terminal advance does not enter (5). Nothing assumes where \(R\) occurs after 14, or that the grade-eight \(q\) values have a fixed ratio.

## If stage 14 is the defective raw

Here \(R\)'s actual advance is zero. The four honest sites are consecutive at 15–18. To recover their **actual signed weights** for the three terminal columns, take \(\widehat H_i=d_i/v_i\); this is the same projective normalization of all the effective weights. Put \(u_i^0=(N^\top\mathbf v)_i\) and
\[
 D_0\coloneqq\sum_{i\ne q}\widehat H_i(s_i-s_q)u_i^0,\quad
 D_1\coloneqq\sum_{i\ne q}\widehat H_i(s_i-s_q)L_i,\quad
 u_i^*\coloneqq D_1u_i^0-D_0L_i. \tag{6}
\]
The grade-eight marked row eliminates \(q\), so \(D_0+\theta D_1=0\). Thus \(\mathbf u^*\) is \(D_1\) times the actual honest advance, even if \(D_1=0\). The plain grade-eight row sees no raw and gives actual signed weights, up to common scale, in the homogeneous form
\[
 h_i^*\coloneqq\widehat H_i u_q^*\ (i\ne q),\qquad
 h_q^*\coloneqq-\sum_{i\ne q}\widehat H_i u_i^*. \tag{7}
\]
If the common multiplier vanishes, the whole vector in (7) is zero, which preserves all homogeneous necessary equations. If \(q=1\), the last three signed entries are already proportional to \(\widehat H_2,\widehat H_3,\widehat H_4\); the check uses those three directly.

For clarity, the terminal condition being checked is the original three-row system, not a condition on a folded tableau. Set \(z=s_2,\ y=s_3,\ x=s_4\), and let \(\beta_i=Jl_i(1)\) denote the nonzero ordinary weights. The true last signed read is \(k=-\beta_4x^2\). At physical 17 the alignment \(\mathbf h^\top A=\tau\mathbf h^\top((I-C)-xI)\) and the definition of \(\mathbf h^\top\) force \(h_3\ne0\): otherwise \(h_4a_{18,17}=0\) and then \(h_3=-\beta_3y^2\ne0\). Write \((U,V,W)\) for the three projective signed reads at 16, 17 and 18 supplied by (7) or the \(q=1\) alternative. The [actual terminal identities (5)–(6)](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-first-eleven/README.md) give the following necessary homogeneous cubic:
\[
 \begin{aligned}
 T&\coloneqq x(-\beta_3y^2W-kV)/(2(y-x)k),\\
 A_0&\coloneqq(\beta_2z^2W+kU)/2,\\
 B_0&\coloneqq\beta_2z^3WV/3
    + kU[zV/3+(2y/(3x)-1)(z-x)T],\\
 0&=(kV/(\beta_3y)+xW)(B_0-xA_0V)
       -xA_0WV(y-x)-kUTW(y-x)(z-x).
 \end{aligned} \tag{8}
\]
Indeed, before clearing scale the auxiliary reflected contributions \(d,m\) satisfy \(d+m=A_0/W,\ yd+xm=B_0/(WV)\), \((h_3/(\beta_3 y))d-xm=h_2\tau(z-x)\), and \(\tau=T/V\). Eliminating \(d,m\) gives (8). Its homogeneous form remains necessary at the zero vector, uses no division by a computed \(D_1\) or \(u_q^*\), and allows \(\tau=0\).

## Finite arithmetic certificate

Everything below is over the characteristic-zero degree-eight field of the five fixed interior clocks. The [fixed-clock enumeration](../erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete/lobatto.py) represents the 120 permutations by 15 field-conjugacy orbits. The four roles \(q\) are tested for **each** order, not identified with each other.

Let \(D(\lambda,\eta)\) be the monic-in-\(\lambda\) quartic determinant of (4). Delete each of the four rows in turn and take the signed maximal minors of the three remaining rows. On \(D=0\) each such vector is a projective copy of \(\mathbf u\) or zero: when the rank is at most two all are zero. Use the homogeneous quadratic resultant from the [three-exterior calculation](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-complete/check.py) for the common root in (3), clearing the \(u_i\) before interpolation at the first three nodes. The stage-14 equations are likewise homogeneous after clearing the \(v_i\), so they remain necessary at every cofactor choice; (7) uses \(d_i\prod_{j\ne i}v_j\) as the homogeneous representatives of \(\widehat H_i\).

* **Honest at 14.** The four norms in \(\lambda\) of the cleared (5) have degree 26; their monic gcd in \(\eta\) has degree 17. There are two special rational slopes, \(1/5,1/2\), and one cubic factor. Over either rational slope the common intercept is exactly zero; the two original fixed-node quadratics have gcd \(X\), forcing \(z_2=0=z_3\), prohibited by the distinct exterior clocks. On the cubic the common intercept is linear over the cubic quotient, all cofactor first coordinates vanish there, and the other cofactors generate the unit ideal there. Thus the rank is three and \(u_1=0\), also prohibited. Removing these factors with multiplicity leaves a monic degree-eleven residual, on which the four common-root resultants have no simultaneous zero over \(D\).
* **Raw at 14.** The norm in \(\lambda\) of the common-root resultant from just the first cofactor choice is a nonzero degree-96 polynomial in \(\eta\). Use its monic normalization as a single finite anchor. For each \(i\), the gcd of the four norms of the \(i\)th cofactor coordinates is a cubic. On that cubic the corresponding coordinate zeros select a single linear intercept over the cubic quotient; the other coordinates collectively generate the unit ideal there, so that intercept is inadmissible. On the two rational slopes the zero intercept is inadmissible as above. This argument discards **only** those intercepts, not every point over their slopes. The complementary intercept factors have degrees \(3,3,3,3,0,3\), respectively. Removing the six slope factors from the degree-96 anchor with multiplicities leaves a monic degree-55 residual. On the residual use the full quartic \(D\), on the six special fibres use their complementary intercept factors. In all seven fixed algebras the four common-root resultants and the four homogeneous versions of (8) have no simultaneous zero, for every \(q\).

The residual checks use only the fixed good place \(479,\omega\mapsto44\). Each algebra has a basis over the fixed field because its two defining polynomials are monic of the recorded degrees and have good reduction. Over the residue field, lack of a common zero is checked by norms and univariate gcds, or by a gcd in the intercept over each remaining irreducible slope residue field. Thus the corresponding equations generate the entire special-fibre algebra. The joint multiplication map from a finite sum of copies of the algebra onto itself has full rank in the residue field, hence also in characteristic zero. This remains valid for multiple roots and for the branches where some cofactor vector is zero. No reduction of a proposed real tableau, transversality, or radicality is assumed.

This is a written proof with an exact Python/python-flint replay. It is not a claim that these computations have been formalized in Lean.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B orientation_join.py
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
