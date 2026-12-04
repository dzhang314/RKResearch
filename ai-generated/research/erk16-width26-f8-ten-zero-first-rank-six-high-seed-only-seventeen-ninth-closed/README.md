# Seed-only seventeen-site seventh rank nine is impossible

Consider the original real strictly explicit width-26 order-sixteen chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic seed labels on seventeen physical seed sites, and seed-supported \(P=E_8^\perp\). Then \(f_7\le8\). The [rank-nine seed-only midpoint](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-nine-closed/README.md) of \(P+CP\) was already excluded. At its remaining rank eight, the [sixth-rank cap](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-eight-sixth-eight-closed/README.md) and the [actual one-probe clean exclusion](../erk16-grade-five-one-probe-clean-exclusion/README.md) remove \(f_6=8,7\) at \(f_7=9\). We finish the surviving \(f_6=6,f_7=9\) cases. This does not exclude the lower seventh ranks or the entire physical width.

## 1. A genuine terminal cardinal forces a fixed Lobatto support

Whenever \(f_7=9\) and \(P\) is seed-supported in this chart, \(F_7\) is not invariant under \(C\): an invariant pure space has zero ordinary mass separately on each clock and its genuine grade-seven outgoing gain four cannot fit in \(f_8=10\). Thus \(F_8=F_7+CF_7\) by exact rank. All actual \(F_7\) values at individually living offseed sites are zero (their ordinary fit lies in seed-supported \(P\)), so this equality makes \(F_8\) quiet on those same sites.

The literal terminal coordinate \(\mathbf e_t\) belongs to \(E_8\) because \(P\) is seed-supported and the literal terminal is offseed. Decompose it by the [actual polynomial-plus-defect decomposition](../../lean/RKCert/ReviewedNative/GradedSeparation.lean) as
\[
            \mathbf e_t=\mathbf u+Q(\mathbf c),\qquad
                 \mathbf u\in F_8,\quad \deg Q\le8,\quad Q(0)=0.
\]
The zero anchor is the original literal origin, where all genuine pure values vanish. Pair with \(\mathbf b\odot\mathbf c^{\odot j}\), \(0\le j\le7\). The true pure budget kills \(\mathbf u\), so the actual scalar moments give
\[
                             \int_0^1 X^j Q(X)\,dX=b_t
                                      \quad(0\le j\le7)
\]
because the original terminal is live at clock one. The anchored polynomial is uniquely determined (subtract two and test in the positive weight-\(X\) Gram). If \(\ell_8=(8!)^{-1}(d/dX)^8[X^8(X-1)^8]\) is the shifted Legendre polynomial normalized to equal one at the unit endpoint, its orthogonality and integration by parts give
\[
                              Q(X)=b_t X\ell'_8(X).
\tag{1}
\]
This is the [original terminal cardinal argument](../erk16-three-label-exact-lobatto-residual/README.md#3-a-terminal-cardinal-polynomial-fixes-every-live-outside-clock), now paid by the true eighth clock span instead of its earlier coordinate-algebra condition. At the literal terminal \(\mathbf u_t=0\) and \(Q(1)=1\), so \(b_t=1/72\); \(\ell'_8(1)=72\) follows directly from the coefficient of \(X-1\) in the Rodrigues formula. At every other individual living offseed site \(Q(c_i)=0\). Thus their clocks are among the fixed nine-point Lobatto nodes
\[
                  \mathcal L=\{0,1\}\ \cup\ \{\ell'_8(X)=0\}.
\]
All the living offseed clocks are distinct: any two such rows at the same clock agree on the actual pure \(F_8\) and on all scalar powers through eight, hence their offseed difference is in \(P=E_8^\perp\), impossible. In particular there is no earlier live copy of the unit terminal.

## 2. Positive uniform fifth trace: a small exact Lobatto interpolation

The [actual sixth-rank-six census](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-eight-ninth-sixth-six-nonuniform/README.md) leaves, when the fifth uniform trace is positive, \(v=2\) or \(3\) of uniform sixth rank, \(h=v+3\) or \(v+4\) individually living offseed sites, and a true fifth generator \(J\) of degree at most \(7-v\). If \(h=v+4\), the actual silent kernel is full. The true sixth uniform span is \(J\mathbb R[X]_{\le v-1}\) and its actual seventh mark is \(J\mathbb R[X]_{\le v}\). Its top fit gives signed seed partner degree at most \(6-v\) (or \(5-v\) in the localized form), with signed moments through fourteen or thirteen respectively. For the hull \(H\) of the \(h\) living offseed clocks the actual order conditions therefore give
\[
                        \int_0^1 J(X)H(X)R(X)\,dX=0
                                        \quad(\deg R\le 8+v-h).
\tag{2}
\]
Indeed the ordinary degree is at most fifteen and the signed degrees are at most fourteen/thirteen. All true offseed terms vanish by \(H\).

The ordinary nine-node Lobatto rule is exact through degree fifteen, with all weights nonzero. For completeness, divide any such scalar polynomial by the monic hull \(L=X(X-1)p_7\) of the nine nodes; the quotient has degree at most six and its product with \(L\) has zero integral by \(X(1-X)\)-orthogonality of \(p_7\). Integrate the cardinal interpolation polynomials of the degree-at-most-eight remainder. Each interior weight is positive by testing \(X(1-X)\) times the square of the hull of the other proper internal nodes; analogous \(X\) or \(1-X\) factors isolate the endpoint weights, all within degree fifteen.

As \(H\) divides \(L\), apply that exact quadrature to (2). A polynomial \(R\) of degree at most \(8-h\) can isolate each of the \(9-h\) remaining fixed nodes individually. At such a node its weight and \(H\) are nonzero, so \(J\) vanishes there. Thus
\[
                           J=J_0 S,\qquad J_0=L/H,\qquad
                           \deg S\le h-v-2.
\tag{3}
\]
Here \(J_0\) represents the monic fixed complement; it is not an actual pure trace assumed independently of \(J\).

For \(v=2,3\), the true right tests at the physically last nonunit \(b\) are
\[
                      \int_b^1 X^j(1-X)J(X)\,dX=0,\qquad
                                     0\le j\le v-1.
\tag{4}
\]
Their signed weighted input belongs to \(P\) by the true top-fit degree bounds, \(NP\subset T_7\), and the actual reflected scalar credit through degree seven belongs to the same seed-only \(T_7=P+CP\). All later living scalars are at unit. If \(v=2,h=6\), the full silent kernel and \(F_8\) quietness also give the true stopped left tests
\[
                                \int_0^a X^jJ(X)\,dX=0,\qquad j=1,2
\tag{5}
\]
at the first physically proper nonzero living offseed clock \(a\). Indeed genuine \(X^jJ\) lifts exist in \(F_7\) and their scalar input degrees are at most seven. The pure advances and primitive errors vanish through \(F_8\) at \(a\); the genuine silent axes remove silent contributions, earlier living zero inputs are masked, and the unique unit is terminal. The numeric clocks \(a,b\) are distinct in this six-clock hull.

The attached exact replay inserts (3) into (4), and into (5) when indicated. It checks that the moment matrix on the coefficients of \(S\) has full column rank modulo the split prime 100483, which has nine distinct Lobatto residues including the endpoints. It checks all \(H\) containing unit and all allowed \(b\) (including zero); in the \(v=2,h=6\) case it further checks all distinct proper \(a\). The exact results are:
\[
\begin{array}{c|c|c|c}
v&h&\text{required column rank}&\text{checks}\\ \hline
2&5&2&280\\
3&6&2&280\\
2&6&3&980\\
3&7&3&168
\end{array}
\]
All denominators are units at the prime. Any characteristic-zero labeling of the fixed algebraic nodes reduces at a place above that prime to one of the checked labelings, and a nonzero residue minor is nonzero in characteristic zero. Full column rank then forbids the nonzero real polynomial \(S\), even if its coefficients were not assumed algebraic. This closes the positive uniform fifth trace.

## 3. The local fifth trace cannot support that terminal polynomial

The only remaining case from the census has \(h=1\) and a single local fifth seed trace, at a numerical clock \(\xi\), with no uniform sixth trace. The entire sixth seed trace is that same local line: \(\mathbf d\odot F_6\subset T_7=P+CP\) allows only one direction outside uniform degree six, and the old localized line is still present. Let \(\Pi\) read the original seed rows whose clock is not \(\xi\); it commutes with the clock diagonal and annihilates \(F_6\).

The genuine \(F_6\) is not \(C\)-invariant. If it were, its degree-five target \(F_6+AF_6+\delta_{\le5}\) would have rank at most \(f_6+1=7\), since \(AF_5,\delta_{\le5}\subset F_6\) and \(f_5=5\). Its invariant outgoing gain three requires nine. Thus \(W_7=F_6+CF_6\) is rank at least seven in the kernel of \(\Pi\), inside rank-nine \(F_7\). Its next mark has rank at least eight: only a rank-seven invariant \(W_7\) could prevent this, and its degree-seven gain four into \(F_8\) would be impossible. Consequently \(\dim\Pi F_7\le2,\ \dim\Pi F_8\le2\).

But (1) gives a true \(\mathbf u=\mathbf e_t-Q(\mathbf c)\in F_8\). Its projection is nonzero at at least \(n-1-8\ge6\) distinct seed clocks (delete the one numerical clock \(\xi\) and at most eight roots of \(Q\)). Since \(\Pi F_8=\Pi F_7+C\Pi F_7\), the rank of \(\Pi F_7\) cannot be zero. If it were two, its mark would preserve it, and an invariant rank-two space for the numerical clock diagonal is supported at at most two distinct clocks: the corresponding clock projections preserve the space and give independent nonzero components. This contradicts the projected terminal polynomial. Therefore \(\dim\Pi F_7=1,\ \dim\Pi F_8=2\), the latter because the same support argument excludes invariance of the rank-one projection. The two kernel spaces of \(\Pi\) in \(F_7,F_8\) both have rank eight and coincide. Their genuine first mark carries the former into the latter, so this kernel is invariant. Its original degree-seven outgoing target inside \(F_8\) must have rank at least twelve by the paid gain four, contradicting \(f_8=10\).

This exhausts \(f_6=6,f_7=9\) and proves the stated seventh-rank bound in the high-label seed-only seventeen-site chart. No higher unrestricted stage floor or independent Lean theorem is implied.