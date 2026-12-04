# An exact \(2\times2\) coefficient block between the new clean stages

**Theorem.** Work on the [real nineteen-stage aligned, full-spread ERK12 chart with head lengths \((2,3)\)](../erk12-late-surplus-two-three-no-early-clean-terminal/README.md#which-tableau-hypotheses-are-used). If \(A_{11,10}\ne0\), then
\[
             A_{12,11}=0,\qquad
             \det A_{\{13,14\},\{11,12\}}\ne0,                    \tag{1}
\]
and **each of those four matrix entries is nonzero**. More precisely, each row of that block, after scaling by the two original charge values and its own primitive value, is the row of linear interpolation at \(c_i\) from the two knots \(c_{11},c_{12}\). The formula below determines the actual entries from the inlet and the four clocks, including their signs.

There is an unconditional chronology consequence. By reordering only the three physical stages 10–12 in a way that preserves strict explicitness, every tableau on the chart has one of two forms: either (1) with \(A_{11,10}\ne0\), or
\[
                  A_{11,10}=0,\qquad A_{12,10}A_{12,11}\ne0.       \tag{2}
\]
In (2) both earlier stages feed the twelfth, and they can be interchanged. With the original numbering fixed, if \(A_{12,11}=0\) and \(A_{11,10}=0\), its only further swap needed to reach (1) is 11 with 12; the inlet through 10 stays fixed. This statement neither rules out (2) nor is a new unrestricted stage lower bound.

## The first two rows after the seven early interpolation knots

Set \(t=c_3\), \(\widehat A=A/t,\ \widehat C=C/t\). Let \(\mathbf g\) be the genuine grade-five [first-ten charge](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction), and put \(\mathbf v\coloneqq\widehat A\mathbf g\). Under \(A_{11,10}\ne0\), the [original commutator argument](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md#1-the-original-coefficient-connecting-stages-10-and-11) gives
\[
 \mathbf g_{1:10}=0,\qquad \mathbf v_{1:12}=0,\qquad
 (\widehat A^2+\widehat A\widehat C-\widehat C\widehat A)\mathbf g=0.  \tag{3}
\]
The first assertion is unconditional on this chart; the last two are what the nonzero coefficient buys.

The key additional point is that the next two primitive values do **not** vanish. In the original [clean primitive formula](../erk12-late-surplus-two-three-finite-eleventh/README.md#1-the-usual-quadratic-and-the-exceptional-identity), \(W_d(\zeta)v_i=N(\zeta)\) on a clean stage with normalized abscissa \(\zeta=c_i/t\). Here \(W_d\) is proportional to the calibrated nonconstant marker and is nonzero on every clean by [coprimality](../erk12-late-surplus-two-three-coprimality/README.md). The nonzero polynomial \(N\) is the product of the five known inlet factors times \(\Upsilon\), of degree at most two. In (3) its distinct further roots are \(c_{11}/t,c_{12}/t\); hence it has **exactly** the seven distinct early clean abscissae as its normalized roots. The [physical census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) makes 13 and 14 clean at distinct later labels, neither an early knot. Therefore \(v_{13}v_{14}\ne0\).

Strict explicitness and the previously proved \(A_{14,13}=0\) now mean that for \(i=13,14\), \((\widehat A\mathbf v)_i=0\): the only other possible contribution for \(i=14\) would be from stage 13. Equations (3) and \(\mathbf v=\widehat A\mathbf g\) give two physical row identities using only the two new donor stages,
\[
   \widehat A_{i,11}g_{11}+\widehat A_{i,12}g_{12}=v_i,\qquad
   c_{11}\widehat A_{i,11}g_{11}+c_{12}\widehat A_{i,12}g_{12}=c_i v_i .
                                                                         \tag{4}
\]
Solving this nonsingular \(2\times2\) system gives
\[
 \widehat A_{i,11}g_{11}
    =v_i\frac{c_{12}-c_i}{c_{12}-c_{11}},\qquad
 \widehat A_{i,12}g_{12}
    =v_i\frac{c_i-c_{11}}{c_{12}-c_{11}}.                          \tag{5}
\]
All four clocks in (5) are distinct and both \(v_i\) are nonzero, so \(g_{11},g_{12}\) and all four entries are nonzero. At 12, (3) had already given \(\widehat A_{12,11}g_{11}=0\); now the **coefficient itself** must vanish. Thus interchanging 11 and 12 is allowed, not merely a formal symmetry of their quadratic. The symmetric positions 13 and 14 already had zero internal coefficient independently.

Taking the determinant of (5) gives the actual scaled minor
\[
 \det\widehat A_{\{13,14\},\{11,12\}}
       = \frac{v_{13}v_{14}(c_{14}-c_{13})}
               {g_{11}g_{12}(c_{12}-c_{11})}.                      \tag{6}
\]
The common scales also cancel entirely from the cross-ratio of the original entries:
\[
 \frac{A_{13,11}A_{14,12}}{A_{13,12}A_{14,11}}
   =\frac{(c_{12}-c_{13})(c_{14}-c_{11})}
           {(c_{13}-c_{11})(c_{12}-c_{14})}.                       \tag{7}
\]
Both \(g_j\) and \(v_i\) have the explicit original clean formulas of the cited inlet proof, so (5) leaves no independent continuous coefficient in this block after its clocks and the inlet are fixed. No order relation or positivity of the abscissae has been inferred. Separately, the already proved reverse coefficient block \(A_{\{15,17\},\{13,14\}}\) is nonsingular. Its product with (6) is nonsingular too, but that product counts only paths through 13 or 14, not all contributions to \(A^2\).

## Which three-stage patterns can still occur?

Draw an edge \(j\to i\) only for a nonzero original \(A_{ij}\), restricted to the three positions 10–12. If there are no edges, each of the three distinct new clocks can be physically placed tenth. This would give the same original nonzero tenth-stage polynomial \(A_2\) three distinct roots, impossible since its degree is at most two. A chain of two edges is likewise impossible: its physical order has \(A_{11,10}\ne0\), while (1) forces \(A_{12,11}=0\).

With just one edge one can place its source tenth, its target eleventh, and the independent stage twelfth. With two edges and no chain there are only two possibilities. If the edges share their source, place it tenth to obtain (1). If they share their target, place it twelfth to obtain (2). Three edges would contain a chain. All these reorderings use only adjacent interchanges with a zero connecting coefficient. Recompute the first-ten charge if such an interchange changes which stage is physically tenth; no claimed equivariance of that chosen charge under a change of inlet is needed.

Run `PYTHONDONTWRITEBYTECODE=1 python3 check.py` for the symbolic local equations, determinant, cross-ratio, and complete eight-pattern enumeration. This is an exact conditional theorem on the original tableau, not a Lean result.
