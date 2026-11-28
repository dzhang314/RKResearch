# Eight-clock F=0: mixed two-D/one-D openings are impossible

Assume a strict ten-stage SDIRK method over a characteristic-zero field, of ordinary order at least eight, no physical zero quadratic defect, and exactly eight distinct clock labels. In the [\(F=0\) complete intersection](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md), the two doubled labels are two Gaussian roots of \(L_3(t)=t(t^2-3m^2/5)\); the third root \(\rho=am\) is unused. The singleton residual is \(g=(t-\rho)/M(t)\), with \(M\) linear and \(M(\rho)\ne0\). The two actual end triples have distinct literal clocks by the [end-count ledger](../sdirk-eight-all-dirty-eight-clock-fzero-two-d/END-COUNT-LEDGER.md). This packet excludes the mixed two-D/one-D count in either orientation. It does not exclude the balanced one-D/one-D count or \(F\ne0\).

## Literal prefix ingress

Orient using the true weighted mirror so the front triple contains two D and one S, and the rear triple one D and two S. The mirror preserves \(F=0\) and the clock count up to reflection. It has the same nonzero common diagonal, reflected centered clocks, and residuals scaled by a nonzero constant; no arbitrary permutation of rows is made. Use the arithmetic and star coefficients
\[
 (a_i,b_i)=(0,1),(1,1),(2,1)\quad\text{or}\quad
           (0,1),(1,1),(-1,3)
\]
so the original centered readings are \(b_i+a_i u-m\) at the front, and \(m-b_i-a_i v\) at the rear, with the literal phases and defect formulas of the [first-three gates](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md). The side with two D labels has fixed \(m,u\) in \(K=\mathbb Q(\sqrt{15})\) for each phase and role placement, by the two full-rank Gaussian clock equations in the [both-two-D packet](../sdirk-eight-all-dirty-eight-clock-fzero-two-d/README.md). All arithmetic/star orientations and allowed role permutations are kept.

Suppose the rear D occurs at position \(j\) with label \(bm\). For \(j=2,3\), its nonzero phase coefficient \(a_j\) fixes
\(v=((1-b)m-b_j)/a_j\), including both star roles and both arithmetic roles. For \(j=1\), the literal clock instead requires \((1-b)m=1\), and \(v\) can be free. In that situation a star is impossible because the two later S residuals are equal, contrary to injectivity of the Möbius residual on distinct S clocks. Thus the free branches are exactly the guarded **D-first arithmetic** rear placements that pass the fixed Gaussian \(m\) equation. Every S is checked to avoid all three Gaussian clocks, including the unused one. The three measured S labels across the disjoint end triples must differ physically.

## Explicit scale pivot and last three exact scalar rows

Write \(s\) for the known forward S clock, \(s_1,s_2\) for the two rear S clocks, and \(g_{\rm f},g_{\rm r}\) for residuals as measured in their respective normalized orientations. Let \(\lambda\ne0\) convert a mirror residual to the original one. The sole rear D label \(d\) is shared with the forward triple; these are its two physical occurrences, distinct as \((t,g)\) pairs. Their product equation fixes
\[
                 J=B\lambda=-\frac{L_4(d)}{g_{\rm f}(d) g_{\rm r}(d)}\ne0 .
\]
No other doubled pair is assumed to be observed twice. In the D-first free branches the physical rear D defect is \(1/2\), so \(J\) is fixed independently of \(v\).

The two rear S reads uniquely determine the **linear polynomial** \(\lambda M\):
\[
                 \lambda M(s_i)=\frac{s_i-\rho}{g_{\rm r}(s_i)},\qquad i=1,2.
\]
Use the forward S as an actual scale pivot,
\[
            \lambda=\frac{g_{\rm f}(s)}{s-\rho}\,(\lambda M)(s).
\]
Its denominator is nonzero by the Gaussian role guard. The real requirements \(M'\ne0,\ M(\rho)\ne0,\ \lambda\ne0\), and \(g_{\rm f}(d)\ne\lambda g_{\rm r}(d)\) are tested, not substituted by positivity or a nonvanishing grouped-mass hypothesis.

The three forward reads, at both D and the S, fix the entire quadratic \(\lambda A_2\):
\[
           \lambda A_2(t)=\frac{\lambda L_4(t)}{g_{\rm f}(t)}-Jg_{\rm f}(t).
\]
At the two rear S readings, \(U=0\) requires the two further scalar rows
\[
           (\lambda A_2)(s_i)-\frac{L_4(s_i)}{g_{\rm r}(s_i)}
                       +J\lambda g_{\rm r}(s_i)=0 .
\]
Finally, impose the [uniform normalized trace](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md#uniform-f0-trace-retaining-canceled-doubled-masses) multiplied by \(\lambda\), which is linear in \(\lambda A_2,\lambda M\), and does not divide by \(M(d)\) or the pure aggregate at either doubled factor. This gives three scalar equations evaluated at the uniquely fixed scale without any free rank pivot.

## Exact census and replay

For each Gaussian omission type the two-D end has ten admissible literal prefix frames. The finite one-D rear frames number 20 for central omission and 16 for noncentral omission, after the physical role and phase guards. None passes the actual scale, chart and scalar tests. The D-first arithmetic rear has six free-gap frames when the omission is central, four when noncentral. On all ten frames the three exact univariate numerators in \(K[v]\) have unit gcd even before removing nonzero guard factors. For each free frame the replay checks that every scalar equation and recovered pivot denominator is supported by true nonzero phase and role guards. The two noncentral signs are conjugate, and a unit polynomial gcd forbids solutions in every extension, not just \(K\).

Run **SYMPY_GROUND_TYPES=flint python check_mixed.py** (SymPy 1.14, Python-FLINT 0.8). This packet is source mathematics plus exact algebraic replay, not an end-to-end Lean theorem; it reuses the earlier scalar gates. With the all-singleton and both-two-D exclusions, **the only remaining \(F=0\) eight-clock end count is one D on each side**, without claiming that count is achievable.
