# Five canonical entries and two adjugate equations for the unit rank-two residue support

**Proposition.** In the paid real regular nineteen-stage zero-affine \(F\) chart, the canonical primitive \(F\) and five fixed entries of the common integer matrix \(M\) suffice to certify the **geometric** rank-two, off-filled unit-marker support of any one selected integral \((t,r)\) residue fibre. The same entries give the necessary finite/distinct and reverse restrictions without old Cramer coefficients or a new clock solve. This is a source-only reduction. No coefficient capsule has been exported, no new fibre has been run, and there is no new stage bound.

## 1. Exact capsule provenance, not five independent normalizations

In the [canonical exact construction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), the \(4\times3\) rational matrix is obtained after the common entry clearing and the common polynomial content division. Its columns are the nonconstant coefficients of \(L,ZL,Z^2L\) modulo the fixed monic \(D=D_5/132\). Every scalar operation used for it is common to all columns, and substitution of the actual tenth affine recovery commutes with this fixed coefficient map. Apply the [common integer convention](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets/README.md) to **all twelve** entries together, as in the original replay: clear the least common denominator of their coefficients and divide the common positive integer content. Separately do that convention to the single exact numerator of \(F\) taken from the [generic source](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md). Do not normalize five chosen entries individually, replace them by rational-function specializations over a residue field, or change the original basis. Each of those could lose residue scalars, and in particular could alter which fibres have zero matrix.

Index the rows by \(Z^1,\ldots,Z^4\) and columns by \(1,Z,Z^2\). The five integer polynomials to retain are
\[
       a=M_{1,1},\quad b_j=M_{j,0}\quad(1\le j\le4).
\]
Write \(D=Z^5+\sum_{j=0}^4d_jZ^j\). The exact common-normalized polynomial in the fixed quotient is
\[
       L=a+d_1b_4+\sum_{j=1}^4 b_jZ^j .
\]
Indeed the coefficient of \(Z\) in \(ZL\bmod D\) is \(L(0)-d_1b_4\). Multiplying this recovered \(L\) by \(1,Z,Z^2\) and projecting away constants recovers all twelve entries. These are identities over \(\mathbb Q[t,r]\) before reduction, with the recovery map defined over \(\mathbb Z[1/132]\). They remain valid at primes \(47,101\), without a unit evaluated old denominator. In particular \(M=0\) if and only if \(L=0\) over any such residue field.

**One-time export design, not executed.** An exporter would verify the exact-resultant, flat-jets and generic source manifests and all relevant replay bytes. Use the same cutoff as the established fixed-fibre selectors, *before* construction of generic minors or resultants. Normalize the twelve entries together and the canonical \(F\) separately. Check the identities just given against all twelve source entries in characteristic zero, not at sampled points. The fixed payload is the six primitive-coordinate polynomials in the order \((F,a,b_1,b_2,b_3,b_4)\), with nonzero coefficient tuples \((i,j,\text{integer})\) in sorted order, plus the exact source pins, bidegrees, and payload hashes. \(F\) has bidegree \((126,36)\) and each matrix entry is bounded by \((131,33)\). An explicitly prime-specific payload may instead retain the exact coefficient reductions of those same six integer polynomials. Neither type changes a normalization; a prime-specific payload is not valid evidence at a different prime. Once there are verified payload bytes, later residues use them without redoing the rational two-variable reconstruction. The currently archived [fixed residue 37 receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-fixed-t37-projective-selector/receipt.log) exported only results, not these coefficients; one cannot recover the capsule from it.

## 2. A complete support formula on the stated branch

Fix a finite residue field \(k\) with characteristic \(p>11\), one chosen scale \(\vartheta=\bar t\in k^\times\), and assume \(D(2\vartheta)\ne0\). This is a calculation on already integral \(r\); it does not infer its integrality at a bad evaluated leader. The fixed marker inverse for \(T_0\) is integral at the displayed primes. Specialize the six capsule entries at \(\vartheta\). Let \(C_L\) be the five-by-five multiplication matrix by \(L\) on \(k[r][Z]/D\), in order \(1,Z,\ldots,Z^4\), and form
\[
             \delta=\det C_L,\qquad u=\operatorname{adj}(C_L)e_0 .
\]
The index \(0\) means the constant column; explicitly \(u_i=(-1)^i\det(C_L)_{\widehat{0},\widehat{i}}\) for \(0\le i\le4\). This is polynomial, including at \(\delta=0\). Where \(\delta\ne0\), \(u/\delta\) is the coefficient vector of \(L^{-1}\).

At a true off-filled **unit-marker, rank-two** point, the primitive marker multiplication is a unit. The common scalar transfer from the [finite/distinct matrix gate](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate/README.md) has unit reduction in rank two, so the canonical \(L\) is a unit too. Conversely where \(\delta\ne0\), the exact expression \(R_*=(L T_0)/(Z-2\vartheta)\bmod D\) is a primitive unit in this residue quotient. Multiplication by \(L\) is injective and projection to the nonconstant coefficients can lose at most one dimension from the inputs \(1,Z,Z^2\). It loses exactly one if and only if \(L^{-1}\) has degree at most two, equivalently \(u_3=u_4=0\). No separation of the geometric roots of \(F_\vartheta\) enters this equivalence. The condition \(\delta=0\) is not a rank test for the singular-marker branch.

On this unit rank-two locus the candidate new-double polynomial in forward \(Z\) is proportional to \(u_0+u_1Z+u_2Z^2\): the inverse cubic is \(-(Z-2\vartheta)L^{-1}/\vartheta\) modulo \(D\), and both sides have degree at most three. The fixed filled factor is removed as a polynomial; a new double is not excluded merely for sharing its *reduced* label. The two true double residues can both be finite and distinct only on
\[
       u_2\ne0,\qquad \Delta=u_1^2-4u_0u_2\ne0 .
\]
The original off-marker reverse identity additionally gives \(c_0=u_0+u_1+u_2\ne0\), excluding a reflected zero in this distinct case.

If \(F_\vartheta\ne0\) as a polynomial in \(r\), one may compute the determinants **inside** \(k[r]/(F_\vartheta)\), whose dimension is at most 36, by division-free cofactors. Nonreduced \(F_\vartheta\) is allowed. Lift their residues by any polynomial representatives and set
\[
\begin{aligned}
 G&=\operatorname{rad}\gcd(F_\vartheta,u_3,u_4),\\
 G_{\rm unit}&=G/\gcd(G,\delta),\\
 G_{\rm fd}&=G_{\rm unit}/\gcd(G_{\rm unit},u_2\,\Delta\,c_0).
\end{aligned}
\]
The monic radical and gcd here represent the scheme's geometric support, not multiplicity or rational-root counts. This follows by evaluating the polynomial equalities and inequalities at every root in an algebraic closure, or by squarefree factor divisibility. \(\delta\) is required only for the unit rank-two flag; \(u_2,\Delta,c_0\) enforce the finite/distinct reverse ingress separately. A changed representative modulo \(F_\vartheta\) cannot change any of these gcds. In \(k[r]/G_{\rm fd}\) the coefficient \(c_0\) is a unit. Use
\[
                  S=(u_1+2u_2)/c_0,\qquad P=u_2/c_0
\]
in the already proved symmetric norm, and take a gcd with that norm's representative. This is necessary for the original reverse orientation, not a lifting claim or an original old-coefficient recovery. A nonconstant factor of the resulting polynomial is a concrete certified nonempty **residue** place for the next guarded test; it need not be the shadow of any real tableau.

## 3. Explicit edge cases and limits

If \(F_\vartheta\) is a nonzero constant, the integral affine fibre has no root. If \(F_\vartheta\equiv0\), do not divide out a residue-only vertical factor or use the degree-36 quotient. Form the same cofactors directly in \(k[r]\), each of degree at most \(4\cdot33=132\) (the full determinant has degree at most \(5\cdot33=165\)). A nonzero \(u_3\) or \(u_4\) then provides a finite support polynomial to which the same gcd and saturation apply. If both vanish identically, an identically zero required nonvanishing factor instead makes only its *respective target* empty. Otherwise a nonzero homogeneous cleared reverse polynomial could give additional support, but without a separately paid nonzero necessary polynomial the fibre is **open**, not empty. In particular the good-prime result for the top degree in \(t\) of the canonical characteristic-zero resultant is not a proof that every specialized \(F_\vartheta\) is nonzero.

A zero canonical matrix has \(L=0,\ \delta=0\) and is removed **only from this rank-two target**. It remains compatible with a true rank-two matrix in characteristic zero after an unknown common valuation scale, as shown by the [common jet lemma](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-zero-common-leading-jet/README.md). The known residue-37 receipt has thirteen geometric common roots and all are rank zero; it is not a nonempty rank-two test site. No positive canonical rank-two fibre follows from the earlier degree-1686 coarse projected support alone. Separately, nonunit true old tenth coefficients or a zero reduced cleared square are not paid by the adjugate even at a surviving rank-two residue. In particular an exactly nonzero \(j_1\) or \(D_g(X_{10})\) is not an evaluated unit.

For each hypothetical actual paid tableau the exact nonzero resultant makes \(t\) algebraic. Irreducibility and positive \(r\)-degree of \(F\) ensure \(F(t,r)\) is not the zero polynomial in \(r\) at that exact \(t\): otherwise the minimal polynomial of \(t\) would divide every coefficient. Thus \(r\) is algebraic as well. Its canonical \(L,\delta,u_2,\Delta,c_0\) have the required nonvanishing in characteristic zero and are integral with the needed unit conditions at all but finitely many rational primes, by the elementary number-field bad-denominator and bad-norm argument. This is a conditional good-place existence statement, not evidence that an actual tableau exists, or that any presently selected small prime is good for it. No further residue sweep or coefficient export is prescribed without a substantive target or separate approval. The unrestricted real ERK12 interval remains **19–20**.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
