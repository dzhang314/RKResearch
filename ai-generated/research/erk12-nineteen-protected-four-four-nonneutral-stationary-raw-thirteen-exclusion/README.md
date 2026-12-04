# Exclusion of the last possible unscored raw at physical 13

**Theorem.** Under the original [stationary nonneutral protected four/four hypotheses](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md) at real width nineteen and ordinary order twelve, the later positive fixed failure at physical 14 cannot have an unscored \(\rho\)-active raw at 13. With the [previous cutoffs](../erk12-nineteen-protected-four-four-nonneutral-stationary-fifteen/README.md), **the earlier fixed failure and every such unscored raw both occur by stage 12**. Their earlier member occurs by 11. This is a restriction on this stationary chart, not an exclusion of every width-19 tableau.

The [finite-spectrum calculation](../erk12-nineteen-protected-four-four-nonneutral-stationary-raw-thirteen-spectrum/README.md) gave three candidate reflected clocks \(x,z,u\) at 15,16,17. We now exclude the entire quartic algebra by checking the original adjoint equations at one additional **physical predecessor**. In particular none of the 38 real candidate triples gives a tableau in this chart. All calculations below use the exact characteristic-zero coefficient field, not a split-prime inference.

## The four types of nonzero successor columns

Write \(a_0,a\) for the two positive fixed forward abscissae in physical order, \(A_*=1-a\), and \(p\) for the monic reflected cubic. The true later-root input starts at 13; its first and second normalized advance weights use interval \([0,A_*]\). The earlier-failure input starts at \(j_0\le11\) by the [paired-selector theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-joint-selectors/README.md). That theorem requires a nonzero first-advance canonical pool at a *fourth distinct reflected abscissa*, different from \(x,z,u\). Since 15–17 are the only canonical sites after 13, this pool is from the earlier-failure input and contains at least one actual nonzero physical contribution strictly between \(j_0\) and 13.

Choose the **latest physical canonical occurrence after \(j_0\)** whose abscissa is outside \(\{x,z,u\}\), and denote its reflection by \(v\). The preceding nonzero pool guarantees there is such an occurrence. We need its canonical adjusted score and amplitude to be nonzero, not that the first-advance quadrature mass is nonzero at this particular maximum. All canonical stages belong to effective clocks with nonzero global canonical pool. After this maximum, any canonical site has a reflection in \(\{x,z,u\}\), even if there are repetitions before 13. All nonterminal adjusted zero-amplitude scores following \(j_0\) have reflection \(A_*\), by the fixed-failure detector. Terminal 19 makes no contribution to the marked or amplitude-weighted advances below; neither does adjusted-zero 18 or any unscored stage. At a repeated canonical clock the amplitude always equals the same nonzero \(p\), so its contributions can be pooled in these six rows; a zero-amplitude site is kept as the separate type \(A_*\). No canonical site has reflection \(A_*\). Thus the genuine predecessor has
\[
                      v\notin\{A_*,x,z,u\},
\]
and its six outgoing sums can use only **four types** of columns. One must not simply assume four physical stages or discard repeated-clock contributions.

## Obtain six paid original adjoints

Rescale the original rows by constants so that \(\Omega_k=\widehat b_k p(y_k)\) on canonical sites and zero otherwise, and \(\Omega=\rho(Y-A_*I)\); these are compatible because the true coupling is a nonzero scalar times \(y-A_*\). Here \(y_k=1-c_k\) and at a canonical site \(\rho_k/\widehat b_k=p(y_k)/(y_k-A_*)\). At physical 14, \(\rho_{14}/\widehat b_{14}\ne0\), but that last quotient cannot be used there. The [stationary pole theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md) gives the true rows
\[
\begin{aligned}
 \widehat b YA&=\widehat b Y^2/2+\alpha\Omega,&
 \widehat b Y^2A&=\widehat b Y^3/3+\beta\Omega,\\
 \Omega A&=\rho U(Y),&
 \widehat b Y^3A-\widehat b Y^4/4&=\rho V(Y),\\
 \Omega YA&=\rho W(Y),&
 \widehat b Y^4A-\widehat b Y^5/5&=\rho Z(Y).
\end{aligned}
\]
The first two coefficients satisfy \(\alpha=-u^2/(2p(u)),\ \beta=-u^3/(3p(u))\). The polynomials \(U,V\) have degree at most two, \(W,Z\) at most three. For the last row, ordinary Fubini with any sixth-grade vector gives the quartic primitive discrepancy in \(\operatorname{Ann}E_6\) (total cost at most eleven). Replacing the ordinary row by the adjusted one adds only multiples of the single-clock invariant row \(h\) and its advance \(hA\in\operatorname{Ann}E_8\). The resulting 18 entry is zero by strictness and the zero marked terminal read. As \(\operatorname{Ann}E_6=\langle h\rangle+\rho\mathcal P_3(Y)\), \(\rho_{18}=0\), \(h_{18}\ne0\), this gives exactly the displayed cubic, not an assumed extra order condition. The other three polynomial rows follow from the cited degree-seven/six annihilators by the same evaluation at 18.

## Reconstruct the actual late sums, including the score at 14

Use the squarefree quartic for \(u\) and the rational formulas for \(z,x\) already proved. On the three canonical sites let \(w_x,w_z,w_u\) denote the normalized **first-advance quadrature masses** of the raw-13 input; these are not the stage amplitudes. They are uniquely determined from the moments of the spectrum proof: for example
\[
 w_x=[m_2-(z+u)m_1+zu m_0]/[(x-z)(x-u)].
\]
The noncanonical mass at 14 is the previous \(E\ne0\); the other is at 19. The second advance has no score at 14. Its canonical masses are exactly \((A_*-y)w_y\), and its terminal mass is \(A_* E_0\): multiplying the first quadrature by \(A_*-y\) gives the four required moments and removes stage 14. Uniqueness follows from degree-three Vandermonde on the four reflections \(0,x,z,u\), which are proved distinct in the whole quartic. In particular the factor lost in the earlier-endpoint argument has not been divided out.

For two adjusted-scored physical sites write \(K_{lk}=\widehat b_l A_{lk}/\widehat b_k\); subscripts below are their distinct reflections. The first two primitive rows determine all edges among \(x,z,u\) that enter these six sums. Put \(d_1(y)=y^2/2+\alpha p(y)\) and \(d_2(y)=y^3/3+\beta p(y)\). Then
\[
 K_{uz}=d_1(z)/u,\qquad K_{zx}=[u d_1(x)-d_2(x)]/[z(u-z)],
 \qquad K_{ux}=[d_2(x)-z d_1(x)]/[u(u-z)] .
\]
Use the known second mass at \(l=x,z,u\) to recover each outgoing edge from the zero-amplitude 14:
\[
 K_{lA_*}=\bigl[(A_*-l)w_l-\sum_{k<l}^{\rm physical}K_{lk}w_k\bigr]/E .
\]
Only earlier canonical sites from among \(x,z,u\) occur in this sum: the first advance vanishes through physical 13. An unscored stage 18 cannot be a predecessor at 15–17.

For each canonical site, evaluate \(\Omega A\) and the cubic marked discrepancy using these actual edges. Division by the nonzero \(\rho_k/\widehat b_k\) gives \(U,V\) at its reflection. Quadratic interpolation then fixes both polynomials. At 14 the same edges give the normalized left sides \(R_U,R_V\) and therefore
\[
       (R_U,R_V)=(\rho_{14}/\widehat b_{14})(U(A_*),V(A_*)).
\]
The pair on the right is nonzero by the pole theorem. The checker obtains the common ratio with an invertible component on the full quartic in each orientation, verifies the *other* equation too, and verifies the ratio is a unit. Now the two remaining marked rows evaluated at all four sites give the four evaluations of each of \(W,Z\), hence fix both cubics. These are calibrations of necessary actual rows, not freely fitted values at the additional predecessor.

## The earlier predecessor fails the six original equations

For a canonical successor of reflection \(l\), put \(p_l=p(l)\); for the zero-amplitude type set \(p_{A_*}=0\), **not** \(p(A_*)\). Its column of six outgoing coefficients is
\[
                    (l,l^2,p_l,l^3,l p_l,l^4)^\top .
\]
After division by the nonzero earlier adjusted score, the target column at \(v\) is
\[
 \bigl(d_1(v),d_2(v),s(v)U(v),v^4/4+s(v)V(v),
                     s(v)W(v),v^5/5+s(v)Z(v)\bigr)^\top,
 \qquad s(v)\coloneqq p(v)/(v-A_*).
\]
It must lie in the span of the four columns at \(A_*,x,z,u\), since all actual possible contributors have one of their types. Multiply by \(v-A_*\ne0\) and eliminate those four constant columns over the degree-four algebra. Four unit pivots leave two necessary univariate sextics. In **all twenty** fixed orientations their gcd, after exact division by its factors on \(v=A_*,x,z,u\), is the constant one. There is no fifth reflected value at which the six equations can hold. This contradicts the physically earlier, distinct canonical site established above and closes raw-13/failure-14.

The computation works in the quotient of the characteristic-zero number-field polynomial ring by the prior squarefree quartic; it does not treat a reducible algebra as a field. Every division is accompanied by an extended-Euclidean unit check across the entire quartic. The final polynomial gcd likewise checks all its leading-coefficient inversions, so a different surviving component or degree drop cannot be hidden. This excludes nonreal as well as real candidates for these fixed-root orientations. No Lean or unrestricted width exclusion is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
