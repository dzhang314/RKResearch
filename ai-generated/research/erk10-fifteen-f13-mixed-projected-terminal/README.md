# A causal rank-one projection closes the leaking seven-label F13 tilt

This completes the [genuine size-five mixed rank-one F13 chart](../erk10-fifteen-f13-mixed-six-pure-seven/README.md) with six or seven nonzero high labels and the unique endpoint \(x=1\) last in forward order. For seven labels this packet covers the remaining **leaking** \(D_4\) case. All physical score zeros are allowed, all dirt values and placements at the affected label are allowed, and the shared cofactor may have zero entries. It is not an unrestricted characteristic-13 lower bound.

A separate corollary over any paid field: when there are **eight** nonzero high labels and the actual \(D_3\) is pure, a saturated width-ten high tableau with \(\dim D_3=2,\dim D_4=3\) is impossible. This corollary does not assume a particular dirt support or even use the tilt once the actual grades are earned. It does not cover leaking \(D_3\).

## The projection uses real physical rows and a causal representative at the dirty color

Write \(B\) for the strict high block in forward order, \(K=B^T\), \(Y=I-C\), \(Z\) for the raw zero-pool subspace, and \(\boldsymbol w\) for literal high scores. No positivity is needed. The preceding packet proved in the leaking seven-label case that one ordinary label \(h\) supports all of the genuine dirt \(\boldsymbol\delta\), with at least two distinct values among the physical copies at \(h\), and that
\[
 D_3=Z\cap\boldsymbol\delta^\perp,\qquad
 D_4=\{\boldsymbol v:\operatorname{pool}(\boldsymbol v)\in
           \langle\boldsymbol\gamma\rangle,\
           \boldsymbol\delta^T\boldsymbol v=0\}.
\]
The weighted dirt moment is \(\boldsymbol w^T\boldsymbol\delta=0\). The actual grade containment \(K D_3\subseteq D_4\) holds by definition.

For each physical row \(i\) let \(\boldsymbol r_i\) be its row of *unweighted* sums of \(B\)-taps into each clock group, and set \(z_i=(B\boldsymbol\delta)_i\). If \(\boldsymbol v\in D_3\), then
\[
       \sum_i v_i\boldsymbol r_i\in\langle\boldsymbol\gamma\rangle,
       \qquad \sum_i v_i z_i=0.
\]
These are respectively the pool and the dirt pairing of \(K\boldsymbol v\). This allows us to change the **coarse projected** \(h\)-column:
\[
          \boldsymbol r'_i=\boldsymbol r_i-\alpha z_i\boldsymbol e_h .
\]
Here \(\boldsymbol e_h\) is the unit clock-group coordinate. This change retains the same \(D_3\)-to-cofactor condition; it is not a claimed change to the literal RK tableau.

It also preserves **all first four weighted transpose moments of group columns**. For \(k=0,1,2,3\), the true actual vector
\[
       K(Y^k\boldsymbol w)-Y^{k+1}\boldsymbol w/(k+1)
\]
lies in \(D_{k+1}\subseteq D_4\) and hence annihilates \(\boldsymbol\delta\). The nominal term also annihilates \(\boldsymbol\delta\): on its support \(Y\) is a scalar and \(\boldsymbol w^T\boldsymbol\delta=0\). Consequently \(\sum_i w_i y_i^k z_i=0\), which proves the asserted preservation.

Let \(i_1\) be the earliest physical \(h\)-row, with dirt value \(d_1\). Let \(i_2\) be the earliest \(h\)-row with a different dirt value \(d_2\ne d_1\). If \(d_1=0\), use \(\alpha=0\) and anchor the \(h\) representative at \(i_1\). If \(d_1\ne0\), use \(\alpha=1/d_1\) and anchor it at \(i_2\). In the latter case every physical \(h\)-column before \(i_2\) has dirt \(d_1\), so its contribution to the adjusted \(h\)-coordinate is multiplied by \(1-\alpha d_1=0\). The adjusted \(h\)-tap is therefore zero in every physical row up to and including \(i_2\), using explicitness at \(i_2\) itself. This is valid even if every score of those earlier columns is zero, and does not discard their literal taps.

For each clean label \(x\ne h\), set the representative row \(\boldsymbol m_x\) to \(\boldsymbol r'_i\) at its earliest physical \(i\). At any other copy \(j\), the row difference is a multiple of \(\boldsymbol\gamma\), since \(\boldsymbol e_j-\boldsymbol e_i\in D_3\).

At \(h\), use the two reference rows to define the function
\[
    d\longmapsto\boldsymbol m_h+d\boldsymbol n_h,\qquad
    \boldsymbol m_h+d_a\boldsymbol n_h=\boldsymbol r'_{i_a}
       \quad(a=1,2).
\]
Its intercept \(\boldsymbol m_h\) is \(\boldsymbol r'_{i_1}\) if \(d_1=0\); otherwise it is a linear combination of the two reference rows. Any other physical \(h\)-row with value \(d\) differs from the displayed affine row by a multiple of \(\boldsymbol\gamma\): subtract the linear combination of \(\boldsymbol e_{i_1},\boldsymbol e_{i_2}\) that matches both raw sum \(1\) and dirt value \(d\). The remaining vector is in \(D_3\).

Let \(M\) have the rows \(\boldsymbol m_x\) in increasing order of the chosen physical anchors. It is **strict** in this ordering:

* For \(x\ne h\), any nonzero coordinate of \(\boldsymbol m_x\) at a different clean label reads an earlier physical column, whose earliest occurrence is earlier still. The adjusted \(h\) coordinate can be read only after its anchor.
* For \(h\), the intercept reads only coordinates available before its anchor: if \(d_1=0\) it is the actual first coarsened row; otherwise its two defining rows occur at or before \(i_2\), with all adjusted \(h\)-coordinates zero. Any other nonzero group coordinate has a first physical occurrence strictly before \(i_2\).
* The endpoint is unique and its physical anchor remains last. There is no requirement that a representative row have nonzero individual score.

Within each label take the true weighted sum of coarse rows. The \(h\)-slope cancels because the weighted dirt moment there is zero, so for a scalar \(\theta_x\) at each label,
\[
       \sum_{i:\,x_i=x} w_i\boldsymbol r'_i
           =W_x\boldsymbol m_x+\theta_x\boldsymbol\gamma .
\]
Every clean \(\theta_x\) that can be nonzero costs a repeated physical slot; \(\theta_h\) needs a third physical copy because both reference rows have no cofactor remainder. In width ten with seven clocks this leaves at most two possible update labels. The main contradiction below does **not need** that support bound.

## Universal two-terminal-column obstruction to a rank-one pooled defect

Write \(y_x=1-x\). Since \(D_1,D_2,D_3\) are pure, and \(D_4\) pools along \(\boldsymbol\gamma\), the true primitive identities, the preservation of moments, and the last displayed row identity give
\[
 \sum_t W_t y_t^k M_{t,x}
   = W_x\,\frac{y_x^{k+1}}{k+1}+\gamma_x T_k,\qquad k=0,1,2,3.
\]
The scalar \(T_k\) is independent of \(x\): it subtracts \(\sum_t\theta_t y_t^k\), and for \(k=3\) also includes the actual fourth-grade leak. No shape or value is asserted for \(T_k\). All these equations follow from the literal transpose and pooled weighted moments; an equation for a clock with \(W_x=0\) remains an actual constraint.

The following argument applies to **any strict** \(M\) with these three positive moments \(k=1,2,3\) and at least two distinct ordinary clocks of nonzero pooled mass. Let \(z\) and \(x\) be, in that order, the last and second last **nonzero-pool ordinary** labels. Set \(Z=1-z\), \(X=1-x\). Both are nonzero, distinct, and paid. The endpoint can have any score; \(y_1=0\) kills its positive moments. All intervening or later zero-mass rows are equally harmless for this calculation.

In column \(z\) the left side is zero for every positive \(k\); its \(k=1\) equation implies \(\gamma_z\ne0\). It fixes \(T_k=-W_z Z^{k+1}/((k+1)\gamma_z)\). In column \(x\) the **only** nonzero-\(y\) weighted receiver is \(z\). Multiply that column by \(\gamma_z\), put \(R=W_x\gamma_z,\ S=W_z\gamma_x\), and write \(a_k\) for the multiplied moment. Then
\[
   (k+1)a_k=R X^{k+1}-S Z^{k+1},\quad
             a_2=Za_1,\quad a_3=Za_2.
\]
No division by \(\gamma_x\) occurs. This implies the two fraction-free equations
\[
 R X^2(2X-3Z)+S Z^3=0,\qquad
 R X^3(3X-4Z)+S Z^4=0.
\]
Subtracting \(Z\) times the first from the second gives \(3R X^2(X-Z)^2=0\), incompatible with \(R\ne0\) over a paid field. This proves the projection impossible. In this application the nine exact F13 scalar meshes each have at least five nonzero ordinary masses, so the two scored representatives always exist. The two-terminal contradiction is algebraic; no finite chronological census is needed.

## Immediate eight-label implication

If there are eight distinct nonzero high labels, then \(\dim Z=10-8=2\). When the actual \(D_3\) is pure and has rank two, \(D_3=Z\). Rank-three \(D_4\) then has a one-dimensional pool, spanned by some \(\boldsymbol\gamma\), with no requirement that its individual entries be nonzero. Each same-clock difference vector is in \(D_3\), so **all** physical row differences within a label have pooled forward responses along \(\boldsymbol\gamma\). Choose each label's earliest physical row as representative, without the dirty-color adjustment. The same strict projected matrix and moment identities result. The shifted Hilbert/scalar moment rank from the regular chart ensures at least two live ordinary pooled labels. Hence the general terminal argument closes this **pure-\(D_3\)** eight-label stratum over any paid field with the stated grade ranks.

## Replay and native scope

     lean --threads=1 ERK10MixedProjectedTerminal.lean
     python3 -B pair_bridge.py | diff -u projection-exact.log -
     sha256sum -c sources.sha256

The portable Lean module proves the exact generic ring polynomial factor, the two cleared terminal equations, and the zero-mass consequence under a no-zero-divisor hypothesis. All four stock versions pass with only standard axioms. The actual grade and chronological projection is the mathematical adapter above. The optional independent Python replay exhausts 97,200 projected representative-order/two-update choices on the same nine scalar meshes, accepting none; the analytic proof is stronger and does not need the replay or a support bound.
