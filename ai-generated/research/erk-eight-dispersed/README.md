# Eleven explicit stages suffice for order eight over the factorial localization

**Later result.** The [characteristic-11 lower proof](../erk-eight-char11/README.md), combined with the outside-11 result, makes eleven optimal over every nonzero commutative ring with 8! invertible.

There is a single strictly lower triangular eleven-stage tableau with coefficients in \(\mathbb Z[1/210]\) and exact order eight. Thus every nontrivial commutative ring in which \(8!\) is a unit admits an exact eleven-stage method, even in characteristic zero without a field hypothesis. The result does not require selecting a chart or patching local solutions. The same factorial condition is necessary for order eight by the tall tree.

The [literal tableau](tableau.json) uses seven distinct nonzero-output clock sites. In physical stage order its clocks and weights are
\[
 \boldsymbol c=(0,\tfrac18,\tfrac14,\tfrac12,\tfrac12,\tfrac27,-1,2,\tfrac57,\tfrac12,1)^{\mathsf T},
 \qquad
 \boldsymbol b=(\tfrac7{80},0,0,0,0,\tfrac{16807}{38880},-\tfrac1{38880},
            -\tfrac1{38880},\tfrac{16807}{38880},-\tfrac{16}{405},\tfrac7{80})^{\mathsf T}.
\]
This is a signed witness for stage count, not a stability or positive-weight claim.

The common positive denominator is
\[
       746807040 = 2^8 3^5 5\,7^4 \mid (8!)^4 .
\]
For a rooted tree \(t\), write \(e_t=t!\,\boldsymbol b^{\mathsf T}\boldsymbol\Phi_t(A)-1\). The ninth-order bush and tall-tree failures obey the exact identity
\[
 e_{\rm bush}=-263/27440,\qquad e_{\rm tall}=551/210,\qquad
 -44\cdot27440\,e_{\rm bush}-21\cdot210\,e_{\rm tall}=1 .
\]
Consequently they cannot both vanish after any paid specialization, including characteristic 263.

## Independent checks

Run **python3 replay.py** in this directory. The script uses standard-library integer arithmetic to replay the 200 nonplane rooted conditions, matches the Lean literal numerators against the JSON, verifies the two ninth-order failures and their Bézout identity, and separately computes the actual defect ranks. In particular \(V_4\) has rank 2 with support \(\{2,3,4\}\), \(V_5\) has rank 4 with support \(\{2,3,4,6,7,8,9,11\}\), and \(V_6\) has rank 6. There are seven distinct active scalar clocks. Unlike the earlier rational six-site chart, this witness uses genuine dispersed defects.

The [native Lean certificate](../../lean/RKCert/ReviewedNative/ERK8FactorialEleven.lean) proves **RKResearch.Certified.ERK8FactorialEleven.exact_order_eight_iff**, with the reviewed **ERK** and **HasOrder** predicates. Run **lake build RKCert.ReviewedNative.ERK8FactorialEleven** from the configured ai-generated/lean project. All 626 reviewed constructor trees through size eight are checked with integer receipts, and the specialization proof is denominator-cleared.

Together with the [ordered-field order-eight stage floor](../erk-eight-stage-floor/README.md), this proves the minimum is eleven over \(\mathbb Q\) and every ordered field. The witness alone does not upgrade the unrestricted ten-stage lower bound over arbitrary nontrivial rings.

## How the seventh scalar site is paid

The earlier universal twelve-stage witness supplied a seven-site scalar rule. Here the repeated clock is instead \(f=\tfrac12\), present at an unweighted early stage 5 and the weighted penultimate stage 10; a linearly determined difference in their full rows permits the needed reverse tests. The actual fifth-order defects leak onto five weighted rows, including the terminal row, rather than staying at a pure head.

Start with \(\boldsymbol b\) and \(\boldsymbol c\) above. Write \(C=\operatorname{diag}(\boldsymbol c)\), \(\boldsymbol y=\boldsymbol1-\boldsymbol c\), and use the reflected reverse rows
\[
 \boldsymbol J_k=(k+1)A^{\mathsf T}(\boldsymbol b\odot\boldsymbol y^k)
                   -\boldsymbol b\odot\boldsymbol y^{k+1}.
\]
A graded rank-four terminal-coefficient argument suggests the quadratic \(P(X)=7X^2-7X+1\). The scalar identity used here is particularly simple: the degree-five moments of \(P(X)\,dX\) are exactly paid on \(0,\frac12,1\) with weights \(1/20,-4/15,1/20\). Thus the degree-four moments of \((1-X)P(X)\,dX\) are paid on \(0,\frac12\) with weights \(1/20,-2/15\).

Define the row difference \(\boldsymbol\delta\) between stages 10 and 5 from the seven-site coefficient \(b_i(1-c_i)P(c_i)\), canceling these two scalar masses on \(0,\frac12\), and placing the combined midpoint coefficient at stage 5 rather than stage 10. It has zero polynomial moments through degree four and vanishes on physical rows 2,3,4,10,11. Its scale is fixed by the second reverse equation on donor stage 9.

Let \(\boldsymbol r=\boldsymbol e_{10}-\boldsymbol e_5\) and \(y_i=1-c_i\). The stipulated reverse equations are
\[
 \boldsymbol J_0=\boldsymbol0,\qquad
 \boldsymbol J_1=-b_{10}y_{10}^2\boldsymbol r,\qquad
 \boldsymbol J_2=y_{10}\boldsymbol J_1+
      b_{10}y_{10}(3y_{10}-2y_9)\boldsymbol\delta .
\]
With stage 10 equal to stage 5 plus \(\boldsymbol\delta^{\mathsf T}\), the compatibility at donor 8 requires
\[
 y_8=\frac{y_9}{21y_9^2-14y_9+2}.
\]
The values \(y_8=-1,\ y_9=2/7\) meet that condition exactly, with no new denominator prime. The first five rows use the simple rank-two lower-defect prefix with \(c_3=f/2,\ c_4=c_5=f\), stage 5 exact through size five. The sixth through ninth rows then solve a linear system: their first three forward primitive moments, the specified reverse rows, and the paid next checks on the head defect and the cubic power. Exact \(\boldsymbol J_0=\boldsymbol0\) fixes the terminal row.

### From scalar identities to rooted order

The [same criterion](../erk-seven-factorial/README.md#from-scalar-identities-to-rooted-order)
uses the same first four spaces, now with
\(\mathbf x=A\mathbf e_2=\mathbf e_3/4-\mathbf e_4\).
The symmetric quadrature is exact on \(1,X(1-X),[X(1-X)]^2,[X(1-X)]^3\),
hence through degree seven. Use
\begin{equation}
\begin{aligned}
 F_4&\coloneqq\operatorname{ann}(\mathbf b^{\mathsf T},\mathbf b^{\mathsf T}\!C,
 \mathbf b^{\mathsf T}\!C^2,\mathbf b^{\mathsf T}\!C^3,\boldsymbol r^{\mathsf T},\boldsymbol\delta^{\mathsf T}),\\
 F_5&\coloneqq\operatorname{ann}(\mathbf b^{\mathsf T},\mathbf b^{\mathsf T}\!C,
 \mathbf b^{\mathsf T}\!C^2,\boldsymbol r^{\mathsf T}),\\
 F_6&\coloneqq\operatorname{ann}(\mathbf b^{\mathsf T},\mathbf b^{\mathsf T}\!C),\qquad
 F_7\coloneqq\ker(\mathbf b^{\mathsf T}).
\end{aligned}
\end{equation}
For \(k=0,1,2\), the stated reverse equations put
\(\mathbf b^{\mathsf T}\!C^k A-\mathbf b^{\mathsf T}(I-C^{k+1})/(k+1)\)
in \(0,\langle\boldsymbol r^{\mathsf T}\rangle,\langle\boldsymbol r^{\mathsf T},
\boldsymbol\delta^{\mathsf T}\rangle\), respectively. These give the later
advances since \(\boldsymbol r^{\mathsf T}\!C=\boldsymbol r^{\mathsf T}/2\)
and \(\boldsymbol r^{\mathsf T}\!A=\boldsymbol\delta^{\mathsf T}\).
The first three cleared primitive defects are zero, \(-\mathbf e_2/64\),
and \(-\mathbf e_2/512-\mathbf x/64\).
For \(A\mathbf x\) and \(4\mathbf d_4\) in \(F_4\), the four additional
evaluations are \(\mathbf b^{\mathsf T}\!C^3 A\mathbf x=0\),
\(\boldsymbol\delta^{\mathsf T}\!A\mathbf x=0\),
\(\mathbf b^{\mathsf T}\!C^3 A C^3\mathbf1=1/32\), and
\(\boldsymbol\delta^{\mathsf T}\!A C^3\mathbf1=0\).
For the remaining primitive defects, use the reverse equations,
quadrature, and the zero moments of \(\boldsymbol\delta^{\mathsf T}\).
Products with \(F_2\) stay on stage 2.
Products from \(F_3,F_3\) or \(F_3,F_4\) stay on stages 2, 3, and 4,
where the output weight is zero, giving \(F_6\) and \(F_7\), respectively.

The optional **seven_site_head.py** reproduces the rational solve; zero
for its free parameter gives the frozen tableau in **tableau.json**.
The independent arithmetic and Lean replays above are unchanged.
