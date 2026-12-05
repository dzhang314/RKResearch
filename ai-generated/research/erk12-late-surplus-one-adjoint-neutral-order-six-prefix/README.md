# A true six-order submethod at each compensated fixed clock

**Theorem.** In the real nineteen-stage aligned late-surplus full-spread chart, suppose there is one adjoint escape of head length one, the second adjoint is supported on one clock, and the tableau is neutral. Every interior fixed Lobatto clock has a nonzero compensated ordinary weight among the first **twelve** reverse stages. At least ten of those twelve physical indices are thereby prescribed as distinct compensated scores or defect pivots. The conclusion uses arbitrary signed individual weights. Additionally, at most two of the five interior donor clocks can have only three nonzero pooled recipient clocks; the case of two forces strong individual stage-order conditions even on stages with zero ordinary weight.

The key is to turn a *local evaluation of stage weights* into an ordinary smaller Runge–Kutta method, rather than merely using its scalar quadrature conditions.

## Recover an actual explicit method from a clock fibre

Work in original forward physical order. Let \(\boldsymbol\ell\) be supported on the fibre \(c_i=x\) of a strictly explicit tableau, with nonzero \(x\) and nonzero mass \(B\coloneqq\boldsymbol\ell^\top\mathbf1\). Suppose it evaluates all Butcher weight vectors through grade \(k\) (tree size minus one) as their exact scalar polynomials at \(x\), multiplied by \(B\). Let \(j\) be its largest nonzero physical index. Define, on stages \(1,\ldots,j-1\),
\[
 \widetilde A\coloneqq A_{1:j-1,\,1:j-1}/x,\qquad
 \widetilde{\mathbf b}^{\,\top}
       \coloneqq(\boldsymbol\ell^\top\!A)_{1:j-1}/(Bx).              \tag{1}
\]
Then this is a strictly explicit RK method of ordinary order at least \(k\). Indeed for any tree \(t\) of size \(m\le k\), its extension \([t]\) has grade \(m\), with scalar polynomial \(X^m/t!\). Hence
\[
   \boldsymbol\ell^\top\! A\boldsymbol\Phi_t(A)= Bx^m/t!.
\]
Strictness gives no contribution after stage \(j-1\). Scaling \(A\) scales its stage weight vector by \(x^{1-m}\), proving the full tree order condition in (1). No single stage on the fibre was assumed truthful. This is the localized, signed version of the [individual honest-receiver normalization](../erk6-literal-seven-donor-paired-defect-exclusion/README.md).

Apply this to \(\boldsymbol\ell=\widehat{\mathbf b}^{\,x}\), the compensated ordinary vector from the [single-head support theorem](../erk12-nineteen-aligned-resonant-adjoint-support/README.md) restricted to the physical forward clock \(x\). We check the evaluation hypothesis, not just the support. For every \(\mathbf v\in F_6\), neutrality gives \(\operatorname{diag}(\mathbf b)\mathbf v\in K\). Its restriction to \(x\) still belongs to the clock-invariant space \(K\subset\operatorname{Ann}E_6\), and so kills \(\mathbf1\). Thus \((\mathbf b^x)^\top\mathbf v=0\). The compensation itself, as well as its clock restriction, belongs to \(K\) and hence kills \(F_6\). Consequently \((\widehat{\mathbf b}^{\,x})^\top\mathbf v=0\). Each actual weight vector through grade six differs from its nominal monomial on the tableau by an element of \(F_6\), proving the claim. All seven fixed masses, including each of the five interior masses, are the nonzero [fixed Lobatto weights](../erk12-nineteen-full-spread-neutral-head-census/README.md#1-work-on-original-clock-fibres-including-any-raw-origin).

The [seven-stage lower bound for explicit order six](../erk6-seven-final-truthful-unit-clock/README.md) now forces \(j-1\ge7\) at each nonzero fixed forward clock. The first such score in reverse order is at index \(20-j\le12\). In particular all five interior scores, and the reflected-zero score at the terminal forward stage 19, occur by reverse stage 12. The four distinct first pivots of the single-clock second adjoint and the three localized \(\mathbf g\)'s are zeros of the compensated weights. All four precede the first compensated score at the second distinct nonzero label: the first pivot of \(\mathbf g\) at that label strictly precedes its compensated score, and the earlier pivots are at or before it. Including these four distinct pivot rows gives at least ten indices used. If equality \(j=8\) occurs, the physical entry \(a_{8,7}\ne0\), since otherwise the actual extracted weight \(\widetilde b_7\) vanishes and (1) reduces to six stages.

## How many different recipient clocks can one interior donor use?

Return to physical *reflected* clocks \(Y_i=1-c_i\), here without the half-clock normalization. For each interior fixed \(u\), collect all actual incoming-column sums from stages with that compensated clock by their recipient clock \(\mu\):
\[
 T_{\mu u}\coloneqq
 \sum_{\ell:\,Y_\ell=u}\widehat b_\ell
             \sum_{i<\ell:\,Y_i=\mu}a_{\ell i},\qquad
 B_u\coloneqq\sum_{\ell:\,Y_\ell=u}\widehat b_\ell .               \tag{2}
\]
These are sums over *all* original stages of the same numerical label, not individual taps. Write \(m_u\) for the number of labels \(\mu\) where \(T_{\mu u}\ne0\). The scalar moments of (1) in reflected coordinates give
\[
       \sum_\mu T_{\mu u} f(\mu)= B_u\int_u^1 f(v)\,dv
       \qquad(\deg f\le5).                                       \tag{3}
\]
Since \(0<u<1\), the square of the nodal polynomial rules out \(m_u\le2\). If \(m_u=3\), its monic nodal cubic is orthogonal to \(1,v,v^2\) on the interval by (3), hence is the unique monic multiple of
\[
 G_u(v)\coloneqq(2v-1-u)\left[5(2v-1-u)^2-3(1-u)^2\right].       \tag{4}
\]
The displayed cubic's orthogonality is checked by integration; uniqueness follows by integrating the square of the difference after making both cubics monic.

These five possible Gauss triples are pairwise disjoint. Each avoids every fixed node and the physical half clock, which is half of one of the interior fixed nodes. Indeed the five roots of the fixed interior polynomial \(D(v)=132v^5-330v^4+300v^3-120v^2+20v-1\) are distinct modulo 1321, and the replay checks all the cubic gcds and evaluations there, with unit leading coefficients. If **all** the nonzero targets of one donor are fixed, then \(m_u\ge6\): an alleged at most five such targets are contained in a five-element subset of the seven fixed nodes, whose nodal polynomial of degree five integrates to a nonzero value on \([u,1]\). All \(5\binom75=105\) possibilities are checked at the same prime.

Let \(M\) be the number of distinct physical clocks. The map summing a row on each clock fibre has a \(19-M\) dimensional kernel. The whole four-dimensional invariant space \(K\) is in that kernel: each localized member still belongs to \(K\) and annihilates the constant. Thus \(M\le15\). The seven fixed nodes and the nonfixed half clock already occupy eight labels. Each three-target interior donor needs three more, disjoint from these eight and from the triples of every other such donor. Hence at most **two** donors can attain three; at least three of the five use four or more.

If two attain three, then \(14\le M\le15\). The invariant \(K\) has codimension at most one in the kernel of fibrewise summation. The kernel and \(K\) both decompose by numerical clocks, so, except at at most one clock, every difference of two coordinate rows on the same fibre lies in \(K\). All weight vectors through grade six are therefore constant on each such fibre. On a fixed fibre the nonzero compensated pool evaluates the exact scalar polynomial; hence **every physical stage on that fibre** has the nominal profile through grade six, even where its own output weight is zero. If \(M=15\) there is no exceptional fibre.

These conclusions distinguish pooled target counts (2) from actual stages and do not assert that the remaining one-head case, or all nineteen-stage methods, are impossible. Run `python3 check.py` for the exact Gauss and fixed-node calculations. The stage-count argument is a written proof, not a new native Lean certificate.
