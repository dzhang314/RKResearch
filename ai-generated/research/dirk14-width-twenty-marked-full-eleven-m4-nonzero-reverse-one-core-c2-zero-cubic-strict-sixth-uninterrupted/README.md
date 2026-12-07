# Full-eleven M4 one-axis C(2) zero pools: no numerical exception before the sixth proper grid debut

**Scoped theorem.** In the original real lower-triangular width-twenty order-fourteen rank tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with \(C(2)\), one-dimensional reverse invariant core, and all numerical \(q\)-pools zero, the actual causal projection along \(U_f\) has no zero-base row with nonzero projected head, and no pair of base-live rows of equal clock with different projected head, **strictly before the sixth distinct proper base-live grid debut**. This extends the preceding [first-five theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-c2-zero-cubic-first-five-uninterrupted/README.md), including all possible interpositions between fifth and sixth. The sixth debut and subsequent rows are not excluded here. The result uses only the true cubic bank, not full forward refund.

## 1. One additional prefix with its scalar root refund

Use the preceding first-five theorem and its actual projected numeric laws. With the causal projected \(T\), normalized base \(\boldsymbol\beta\) and head \(\mathbf g\), one has
\[
 T(\boldsymbol\beta p)-\boldsymbol\beta Jp\in\mathbf g\mathcal P_3(C)
                  \quad(\deg p\le6),\qquad
 T\mathbf g,\ T(C\mathbf g),\ T(C^2\mathbf g)\in\mathbf g\mathcal P_3(C),
\tag{1}
\]
where \(Jp(x)=\int_0^x p(t)\,dt\). Only zero and the six fixed ordinary interior Lobatto roots are base-live nonterminal clocks. The literal first origin retains base one, head zero and a zero row. All first five proper distinct base-live debuts have nonzero head, with their actual ordered scalar labels \(g_1,\ldots,g_5\) scaled to \(g_i=2R_i/R_1\) for distinct ordered roots \(R_i\) of the fixed degree-six polynomial \(D_6=L_7'/56\). Let \(w_i=1/g_{\text{head},i}\) be the reciprocal of the actual head component at the \(i\)-th such grid debut (the scalar labels \(g_i\) themselves are not head components).

Define an exceptional clock as in the preceding theorem: a zero-base row at that clock has nonzero head, or two base-live rows there have different heads. Suppose the first actual exception appears after the fifth proper debut but strictly before the sixth. Consider the entire physical retained prefix through that first nonzero zero-base head, or through the row where the first unequal pair is completed. It has exactly five distinct proper base-live clocks, and just one exceptional clock \(\theta\). All earlier equal copies of base and head are allowed.

The scalar input \(p_5(x)=x\prod_{j\le5}(x-g_j)\) has identically zero numerical \(\boldsymbol\beta p_5\)-input on this entire prefix, including any head-only rows. Its degree is six, so its scalar primitive values there have a genuine cubic head multiplier by (1). At the exceptional clock, either a zero-base row with nonzero head forces that multiplier to vanish, or subtraction of the two equal-clock base-live identities with unequal heads forces the same. In particular \(\theta\) cannot be any \(g_i\), since then the corresponding ordinary scalar primitive \(Jp_5(g_i)\) would be zero, contrary to the checked nonzero fixed primitive evaluations in the preceding theorem.

Dividing this cubic head multiplier by \(x-\theta\) and putting \(z_i=w_i/(g_i-\theta)\), all five \(z_i\ne0\), shows that
\[
                       z_i Jp_5(g_i)\qquad(1\le i\le5)
\tag{2}
\]
are the values of a degree-at-most-two polynomial. In particular normalize \(z_1=1,z_2=X,z_3=Y\) by a common nonzero factor. The degree-two extrapolation from the first three nodes gives
\[
 z_j=C_j+B_jX+A_jY,\quad j=4,5,\qquad
 (C_3,B_3,A_3)=(0,0,1).
\tag{3}
\]
All coefficients are fixed algebraic quantities: for \(j=4,5\), they are the three cardinal weights on \(g_1,g_2,g_3\) evaluated at \(g_j\), multiplied respectively by \(Jp_5(g_i)/Jp_5(g_j)\). The replay verifies \(A_4,A_5\ne0\) in every ordered role, together with all these fixed primitive denominators.

## 2. Four necessary erased-mark comparisons

Consider both marked inputs \((C-\theta I)\mathbf g\), \(C(C-\theta I)\mathbf g\). Their advances belong to \(\mathbf g\mathcal P_3(C)\) by (1). Their entries are zero on all zero-base rows of this prefix: a nonzero head there would occur at the sole exceptional \(\theta\) and is killed by the factor. They are also zero on all base-live zero-clock rows by the literal origin and the same factor if zero is exceptional. At each proper base-live grid label the heads agree, because no such label is exceptional. Thus each of these marked inputs agrees on the *entire prefix through the first exception* with the scalar \(\boldsymbol\beta P(\mathbf c)\), where \(P\) is its degree-at-most-five scalar interpolant on zero and the five proper labels.

Compare their numerical actions using the paid scalar/marked laws (1). Subtracting the scalar discrepancy from the marked advance shows that \(\boldsymbol\beta JP\) itself agrees with a cubic head expression on this prefix. This expression must have root \(\theta\), by the same actual zero-base or unequal-pair argument. Therefore \(z_i JP(g_i)\), after division by \(g_i-\theta\), satisfies a degree-two interpolation requirement. For the two erased marks, their scalar interpolant values on the proper grid are respectively \(1/z_j\) and \(g_j/z_j\), up to the common reciprocal normalization, which does not affect the comparisons.

Define the integrated anchored cardinal matrix
\[
 J_{ij}=\int_0^{g_i}
       \frac{x\prod_{k\ne j}(x-g_k)}{g_j\prod_{k\ne j}(g_j-g_k)}\,dx ,
\]
and for target \(d=4,5\) let \(\lambda_i^{(d)}\) be the coefficients of its scalar value minus degree-two extrapolation on the first three grid labels. Then the four actual necessary marked equations are
\[
         \sum_{j=1}^5\frac{1}{z_j}
                          \sum_{i=1}^5
                    \lambda_i^{(d)}J_{ij}g_j^\ell z_i=0,
                       \qquad d=4,5,\quad \ell=0,1.
\tag{4}
\]
They use cubic marked laws followed by the earned root division, not an assumed quadratic scalar/marked bank before the fifth.

## 3. Fixed four-column linearization and no regular or singular solution

Insert the affine forms (3), and in each of the four equations (4) write the inner numerator for source \(j\) as
\[
                      \ell_{j0}+\ell_{jX}X+\ell_{jY}Y ,
\]
with fixed coefficients. Introduce \(v_j=X/z_j,\ j=3,4,5\). These use actual nonzero \(X,z_j\). Multiplying (4) by \(X\) and using the identity
\[
                         Yv_j=(X-(B_jX+C_j)v_j)/A_j
\]
(the fixed \(A_j\) are nonzero by (3)) gives, in each equation,
\[
\begin{split}
 (\ell_{1Y}X+\ell_{2Y})Y+
   \sum_{j=3}^5\left[
      \ell_{j0}-\frac{\ell_{jY}C_j}{A_j}
      +\left(\ell_{jX}-\frac{\ell_{jY}B_j}{A_j}\right)X
                                  \right]v_j\\
 =-\left[\ell_{1X}X^2+
         \left(\ell_{10}+\ell_{2X}+
                     \sum_{j=3}^5\ell_{jY}/A_j\right)X+\ell_{20}\right].
\end{split}
\tag{5}
\]
The rows give a four-by-four system
\[
 M(X)(Y,v_3,v_4,v_5)^{\mathsf T}=\mathbf t(X),\qquad
                            z_jv_j=X\quad(j=3,4,5),
\tag{6}
\]
with all coefficient entries of degree at most one and right hand sides of degree at most two. Set \(\Delta=\det M\); write \(N_0,N_3,N_4,N_5\) for the four column-replacement determinants with the corresponding column replaced by \(\mathbf t\). Then \(\deg\Delta\le4,\deg N_j\le5\).

If \(\Delta(X)\ne0\), Cramer's rule and the genuine inverse consistencies in (6) give the three necessary polynomial equations
\[
                        N_j\bigl(A_jN_0+(B_jX+C_j)\Delta\bigr)
                                 -X\Delta^2=0,\qquad j=3,4,5.
\tag{7}
\]
Each polynomial has degree at most ten. The replay verifies all three attain degree ten and have gcd one in both split prime fields, for all 720 ordered mesh roles. Thus they have no common characteristic-zero root by the lifting below, excluding the regular case.

If \(\Delta(X)=0\), multiply the original four linear equations (6) by the adjugate of \(M\). Compatibility requires all four \(N_j(X)=0\) at that value, regardless of the rank of \(M\). The replay proves \(\Delta\) has full degree four and
\[
                           \gcd(\Delta,N_0,N_3,N_4,N_5)=1
\]
at both split places. This excludes all singular cases as well, with no assumed inverse of a singular analytic or numeric matrix.

Hence the first exception between fifth and sixth is impossible. The argument only considered the prefix through the *first* such exception; if any later interpositions existed there would necessarily be such a first one. This completes the uninterrupted strict sixth prefix.

## 4. Exact arithmetic

The standalone standard-library replay uses the fixed split prime fields of sizes 202751 and 202987. It checks primality, all six distinct nonzero roots of \(D_6\) not equal to one, the fixed normalized role denominators, the weight forms (3) and all fixed \(A_j\ne0\). For each of the 720 ordered five-role choices, it verifies the exact coefficient arrays of (5), the full determinant degree four, the three regular polynomial degrees ten and gcd one, and the gcd-one singular compatibility of the determinant and all four replacement determinants.

The same coefficient-field lifting as the preceding first-five theorem applies. The six unscaled proper roots lie in the splitting field of \(D_6\), are integral at these prime places because the leading coefficient 429 is a unit, and reduce distinctly to the six enumerated roots. All fixed divisions are by units tested in the replay. Every degree bound for the polynomials compared in a gcd is attained, in particular the determinant and regular consistencies. A possible common real root of the regular polynomial triple or a root of the singular determinant would be algebraic and integral at an extending place by its leading-unit polynomial, and would reduce to a common root in the checked field extension, impossible. This doesn't reduce unknown arbitrary tableau values without algebraicity/integrality guards.

This is an exact necessary chronology in the original real one-core \(C(2)\) zero-pool chart, with all true pure and numerical grade premises retained. It does not exclude a sixth base-live debut or subsequent interpositions, nor the remaining missing-refund cases simply from the uninterrupted prefix. No unrestricted stage bound or native Lean theorem is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
