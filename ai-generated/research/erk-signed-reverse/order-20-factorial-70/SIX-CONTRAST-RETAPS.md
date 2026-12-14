# The six-contrast origin retap cannot attain order twenty

This exclusion is over **every characteristic-zero field**. It concerns the one 69-stage family obtained by averaging physical stages 54 and 55 of the pinned 70-stage ERK20, moving the resulting diagonal tap to stage 1, and varying the later taps in the specified fifteen directions. It is not an unrestricted 69-stage lower bound.

## The family and its exact affine equations

As in the [smaller retap family](ORIGIN-RETAPS.md), the fixed averaged, repaired matrix and weights are \(A_0,\mathbf b^{\mathsf T}\). The original pair has clock zero, weight one each, and \(a_{55,54}=1\); the new weight is two. The fixed prefix is the first 54 stages after merging, with matrix \(H\); the last 15 stages have matrix \(T\). Both are fixed. Let \(L\) contain the following fifteen covectors supported on the prefix:
1. \(\mathbf e_1^{\mathsf T}-\mathbf e_{54}^{\mathsf T}\);
2. the eight clock differences in stages 28–53, taking the first occurrence minus each other occurrence of its clock;
3. for \(s=38,\ldots,43\), the primitive-integer divided difference on \(\{28,\ldots,37,s\}\), with entries proportional to \(\prod_{j\ne i}(c_i-c_j)^{-1}\).

Only the feed into the last fifteen rows changes, by adding \(\Gamma L\) for an arbitrary \(15\times15\) gain matrix \(\Gamma\). This preserves strictness and every clock. All fifteen covectors annihilate the true prefix profile span \(E_9\) through grade nine: the early suffix is polynomial-exact through that grade, a same-clock difference kills equal values, and the divided differences kill powers zero through nine. The original and merged origins both remain exact in that range. The exact checker verifies low-grade closure and these right-row facts.

A retap first affects grade eleven, requiring a child of grade at least ten. No two retaps occur on the same causal path; two changed branch factors would cost at least grade twenty-two. Thus all paid outputs are affine in \(\Gamma\). For a complete source flag without enumerating trees, use the joint defect flag through grade ten as one fixed source space at grade ten. At each grade \(d=11,\ldots,19\) use the primitive source \(dA_0\mathbf c^{d-1}-\mathbf c^d\), with initial later change \(d\Gamma L\mathbf c_H^{\,d-1}\), and the products of genuine defects of summed grade \(d\). Each such product is supported in the original first 27 stages, because one factor has grade at most nine. Its first-27-coordinate projections are precisely the genuine head defect spans. Apply all words in extension and root leaf attachment up to total grade nineteen. The exact primitive/advance/clock/product recurrence proves completeness; any earlier source either stays within the grade-ten space or reaches it before the remaining extensions. This gives the full affine coefficient system, with clock quadrature unchanged.

## Exact coefficient rank at most 216

Let \(E_j\) be the true fixed-prefix tree-column span through grade \(j\) (raw or normalized, with equal spans). Let \(U_d\) be the rows obtained by words in \(T,C_{\mathrm{late}}\) of length at most \(d\) from the fixed later weights. Resolve any gain read into its one extension crossing. Its coefficient is a sum of reads
\[
  \mathbf u^{\mathsf T}\Gamma L\mathbf v,\qquad
  \mathbf u^{\mathsf T}\in U_d,\quad\mathbf v\in E_j,\quad d+j\le18 .
\]
The missing unit of grade is the crossing. This includes the initial primitive change. The encompassing tensor row space is \(\sum_{d=0}^{8}U_d\otimes LE_{18-d}\). Exact calculations give \(\dim LE_{10,11,12}=7,11,14\) and reverse ranks \(1,2,4,6,9,11,14,15\) through length seven. Use \(LE_j=0\) through \(j=9\) and \(\dim LE_j\le15\) thereafter. By taking complements in the cumulative reverse flag its dimension is at most
\[
       \sum_{d=0}^8(\dim U_d-\dim U_{d-1})\dim LE_{18-d}\le218.
\]

Two further dimensions disappear by a partial change of variables. Put
\[
 \boldsymbol\mu^{\mathsf T}=\mathbf e_{31}^{\mathsf T}-\mathbf e_{53}^{\mathsf T},
 \qquad X=\mathbf k\boldsymbol\mu^{\mathsf T},\qquad
 \Delta=XH-TX .
\]
Both \(\boldsymbol\mu^{\mathsf T}\) and \(\boldsymbol\mu^{\mathsf T}H\) belong to the **exact** row span of \(L\). The first annihilates \(E_{12}\) whereas the second does not, and both source clocks of \(\boldsymbol\mu^{\mathsf T}\) equal \(1/2\). These are rational checks.

Choose \(\mathbf k\) with \(\mathbf b_{\mathrm{late}}^{\mathsf T}\mathbf k=0\) and \(U_5(C_{\mathrm{late}}-\tfrac12 I)\mathbf k=0\). These give at most twelve constraints on fifteen coordinates. The lower block change of variables
\[
 S=\begin{pmatrix} I&0\\X&I\end{pmatrix}
\]
satisfies \(A_{\Delta}S=SA_0\), fixes every clock power, and \(\mathbf b^{\mathsf T}S=\mathbf b^{\mathsf T}\). It sends each old primitive source to its new primitive source. Pure head products are fixed by the support on stages 31 and 53, and so is the fixed grade-ten seed because \(XE_{12}=0\). When comparing propagated new sources with their transformed old counterparts, extension just propagates the suffix difference by \(T\). A clock letter adds the only new forcing, \((C_{\mathrm{late}}-\tfrac12 I)\mathbf k\boldsymbol\mu^{\mathsf T}\mathbf v_H\). It begins at grade fourteen: the head read first has a chance to be nonzero at grade thirteen. Only five further letters can be paid, so all output differences are zero. These gain directions belong to the homogeneous kernel even though the baseline average may itself fail order twenty.

If such a gain is already invisible in the encompassing tensor space, take \(j=12,d=6\) and choose \(\mathbf v\in E_{12}\) with \(\boldsymbol\mu^{\mathsf T}H\mathbf v\ne0\). Then \(\Delta\mathbf v=\mathbf k\boldsymbol\mu^{\mathsf T}H\mathbf v\), and invisibility implies \(U_6\mathbf k=0\). This kernel has dimension one. At most one of the three invisible gain dimensions was already invisible in the tensor space, so the actual coefficient rank is at most \(218-2=\mathbf{216}\).

## Checked augmented minor

Modulo 23 the deterministic checker forms the full source flag, streams all equations, and checks a **217-by-217 original-row, original-column augmented minor** with determinant **8 modulo 23**. The grade-ten basis has 32 columns; additional source counts at grades 11–19 are \(7,10,15,17,17,21,21,26,26\). Each row identifier is (source grade, word, zero-based source basis index). After grade ten, primitive index zero precedes the pure-product echelon list. Within each total grade, the checker loops over increasing source grades, words lexicographically with A before C, and ascending source indices. Gain columns are direction-major, then chronological within the fifteen later stages. Column 225 is the residual, using zero-based indices. Successive batch pivots select actual emitted rows, not elimination rows. The identifiers have compact-JSON SHA-256 e3b41866c6813356d0ea313d2618502fb8c6ab85e80d55f7749618b186327935; the selected matrix residues hash to daa4a30bc013f708fc6be0991b32c428aa860b1b6f3004aef1610c7eadc91d90. No matrix is stored.

Every literal denominator is checked prime to 23; averaging only divides by two and direction rows are integral. All paid normalizations are units modulo 23. Each modular source-basis vector can be lifted inductively to a genuine rational source, using the same linear combinations with integer representatives of pivot inverses on the exact generators. Thus the checked matrix is the reduction of a genuine rational augmented minor, giving rational augmented rank at least 217. The exact bound of 216 on the coefficient rank precludes a solution over any characteristic-zero field. The replay first finds modular inconsistency at order eighteen (171/172); no such earlier exclusion over characteristic-zero fields is claimed.

## Replay

Run both [the exact rational rank check](verify-retap-rank.py)
and [the finite-field minor check](verify-retap-minor.py) from the
repository root:

~~~sh
packet=ai-generated/research/erk-signed-reverse/order-20-factorial-70
python3 "$packet/verify-retap-rank.py"
python3 "$packet/verify-retap-minor.py"
~~~

The second script uses NumPy integer arrays reduced modulo 23. Both read
the pinned tableau with SHA-256
172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44,
write nothing, and do not invoke Lean.
