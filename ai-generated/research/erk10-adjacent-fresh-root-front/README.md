# Distinct physical clocks: allowing actual entries at removable Lobatto poles

This is a two-sided **linear** front lemma for the [adjacent order-ten cyclic chart](../ERK10-ADJACENT-INVISIBLE-KRYLOV-TERMINAL.md). It strengthens the [six-row regular front exclusion](../erk10-adjacent-ten-label-exclusion/README.md). In particular an isolated physical middle stage at a root of the scalar denominator is not discarded as a generic point.

## Transfer hypotheses and conclusion

Put \(L(X)=42X^4-84X^3+56X^2-14X+1\). Work over a characteristic-zero field, and let \(h=4\) or \(5\). Use chronological middle sites \(x_i\), nonzero amplitudes \(v_i\), and \(r_i=x_i/v_i\). Require these actual linear tests: a single strictly lower matrix maps the input columns
\[
 1,X,\ldots,X^{h-3},\quad r,Xr,X^2r,X^3r
\]
to zero for the first group and to \(X^k r/(k+1)\), \(k=1,\ldots,4\), respectively for the second group, **modulo a possibly different polynomial of degree at most \(h-2\)** for each output. This is the normalized true forward grade-four-to-five bank when \(h=4\). A genuine reverse bank with \(h=5\) is justified separately in the [nine-label application](../erk10-adjacent-nine-label-exclusion/README.md); it is not presumed to exist in every chart.

At the middle sites away from \(L\), suppose \(r_i=B(x_i)/L(x_i)\), with \(B\ne0,\deg B\le h-2\) and \(\deg B<4\). A site at a root \(a\) of \(L\) is allowed only if \(B(a)=0\), but its **actual \(r_i\) may be arbitrary** there. No lower bound of four on the number of nonzero pole residues is assumed.

**Test.** If the first \(h+1\) sites are distinct, write \(t=x_h,z=x_{h+1}\). Necessarily
\[
               (t,z)=(2/5,0)
\]
and all four corrected residues at step \(h\) are nonzero. If the first \(h+2\) sites are distinct, there is **no solution**. These are implications for truly active input stages. A physical repeated clock, or a vanishing input amplitude, is not automatically analyzed by this lemma.

## Corrected residues and the new-root equation

For a distinct prefix of length \(m\), let \(D_m(X)=\prod_{i=1}^m(X-x_i)\). At a genuine pole \(\alpha\) of the reduced rational function \(R=B/L\), put \(U_{m,\alpha}=B(\alpha)/(L'(\alpha)D_m(\alpha))\). At a cancelled root \(\alpha\) of \(L\) which has already occurred at row \(i\), use
\[
                U_{m,\alpha}=-(r_i-R(\alpha))/D'_m(\alpha);
\]
at an unused cancelled root put zero. Here \(R(\alpha)\) is evaluated **after cancellation**. The correction is precisely a physical singleton's extra summand in the divided difference. For each root, including the first appearance of a cancelled root,
\[
                U_{m-1,\alpha}=(\alpha-x_m)U_{m,\alpha}.
\]
At least one genuine pole remains. The divided-difference proof of the [regular transfer equation](../erk10-adjacent-ten-label-exclusion/README.md#1-a-local-six-row-statement-and-the-actual-transfer) now applies to the reduced \(R\), adding the displayed discrepancy summand at each visited cancelled root. The numerator degrees at infinity are unchanged by cancellation. For \(m=h,h+1,h+2\) the errors of degree \(\le h-2\) vanish, and the first \(h-2\) input moments make the incoming interpolation polynomial \(V_m\) have degree \(\le m-h\). Thus exactly the same four scalar equations hold, with \(V_h\) constant, \(V_{h+1}\) affine, \(V_{h+2}\) quadratic.

Let \(m_j=\sum U_{h,\alpha}\alpha^j\). The fixed-root recurrence, \(s=1/V_h\ne0\), and \(\Phi(t,s)=0\) are as in the linked proof. For \(z\) off \(L\) the existing fifth-row fibre ledger applies *unchanged*, including \(t=0\). It leaves only \(s=4,t=2/5,z=0\); here \(m_0=m_1=m_2=0,\ m_3\ne0\). Three or fewer nonzero pole masses could not have these moments, so all four are nonzero. If a further distinct site \(w=x_{h+2}\) were a root of \(L\), it must be a new cancelled root and its previous residue must be zero. This contradicts full residue support, preserved by the step \(z=0\). If \(w\) is off \(L\), the previous sixth-row test gives \(w=0=z\). This proves the last assertion once \(z\) itself on \(L\) has been excluded.

Suppose now that \(z=a\) is a root of \(L\). Distinctness makes it a first visit, so \(U_{h,a}=0\). With \(L=\sum L_j X^j\), define
\[
 P(A)=\sum_{k=1}^4L_k\sum_{i=0}^{k-1}m_i A^{k-1-i}.
\]
The actual moment numerator has \(P(a)=0\): \(P(A)=\sum_\alpha U_{h,\alpha} L(A)/(A-\alpha)\), evaluated as polynomial quotients. The new mass at \(a\) is **not** set to zero or divided by \(a-a\). Write \(n_j=\sum_\alpha U_{h+1,\alpha}\alpha^j\). Then \(n_{j+1}=m_j+a n_j\) with free \(n_0\). The affine transfer requires \(n_{j+1}/(j+2)=b_0m_j+b_1m_{j+1}\) for \(j=0,\ldots,3\). In particular the determinant \(\Delta\) of the four rows
\[
 \left(m_j,\ m_{j+1},\ \frac{a^{j+1}}{j+2},
                 \frac{\sum_{i=0}^j m_i a^{j-i}}{j+2}\right)
\]
must vanish. This necessary determinant does not assume independence of the first two columns.

For \(t\ne0\) substitute \(m_j=(j+1)!\,t^j\prod_{r=j+2}^5(r-s)\) as before. For each of \(P(a),\Delta\), take its resultant with \(\Phi\) in \(t\), then its norm with \(L(a)\) in \(a\) (reducing modulo the fixed quartics is harmless). The exact monic gcd of these two univariate restrictions is
\[
                  s^{12}(s-2)^4(s-3)^8(s-4)^{12}(s-5)^{16}.
\]
For \(s=2,3,4,5\) the gcds in \(t\) of \(\Phi\) and the two norms are \(t,t^2,t^3,t^4\), respectively; \(s=0\) was impossible already. The separate \(t=0\) recurrence leaves only \(s=k+1\) with \(m_k=1,\ m_0=-L_k\) and the other positive moments zero. In all four cases the actual \(P(a)\) is coprime to \(L(a)\). Hence no fresh root can be the \((h+1)\)-st distinct stage, even if previous stages hit *other* cancelled roots.

The [exact rational replay](replay.py) reconstructs the two norms, their gcd and every specialized gcd (python-flint 0.9). The [stock Lean receipt](../../lean/RKCert/ReviewedNative/ERK10AdjacentFreshRoot.lean) checks the four integer Bézout identities for the \(t=0\) branch on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The unspecialized elimination and rooted application are separate from those kernel checks.
