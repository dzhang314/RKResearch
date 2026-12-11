# One-core M5 nine-clock pole: sixth diagonal and its same-clock peer

**Theorem (real, scoped).** In the original width-twenty order-fourteen \(M_5\)-double rank tuple \((13,15,16,18,19,20)\), with one reverse invariant core, nine dirty clocks and zero numerical reverse-head pools, use the actual reverse projection and the [uninterrupted first five clean proper debuts](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-nine-clean-five/README.md). If there are at most two distinct extra numerical labels before the sixth proper clean debut, its own dirty peer cannot precede it. Its actual diagonal must be zero when there are at most one such extra label, or when there are two and no untested zero-clock pole as specified below. This does not exclude a later peer, all interpositions, or the full nine-clock cell.

The new argument uses the commutator only up to grade five. A hypothetical nonzero sixth diagonal makes a rationally weighted head into a polynomial profile at six fixed clocks. The primitive then makes that profile a monomial, incompatible with the actual square-zero-commutator first-pivot test.

## 1. Genuine sixth match under a nonzero diagonal

Use the notation \(T,X,\beta,q\) of the first-five theorem in actual reflected order. Grade is rooted order minus one. The first five proper clean debuts and their sixth successor \(t_1,\ldots,t_6\) are the six distinct interior roots of \(D=L_7'/56\). Every retained extra is zero-base, nonzero-head, with its only possible proper-grid clock \(t_6\) itself. The literal reverse terminal is at zero with nonzero base and \(q=0\). Write \(E(x)=\prod_e(x-e)\) for the monic squarefree hull of the extra labels strictly preceding \(t_6\), and suppose \(\ell=\deg E\le2\). All earlier nonterminal coordinates are the five clean debuts or those extras, including any repeated extra at a single label.

Suppose the sixth diagonal is nonzero. For each \(S\in\mathcal P_{2-\ell}\), choose the unique \(p\in x\mathcal P_4\) making
\[
                             Y_S=\beta p+q E S
\]
zero at the first five proper rows. Existence and uniqueness follow by polynomial interpolation after dividing out \(x\) at the five nonzero clocks. The same vector is zero throughout the whole strict sixth prefix. Its scalar part is actual degree at most five, and the marked \(qES\) is in the true grade-five band \(q\mathcal P_2\). Thus \(K Y_S\in q\mathcal P_4\), where \(K=XT-TX-T^2\). For the scalar part this is the first-five commutator bound. For the mark use the genuine two advances \(M_5\to M_6\to M_7^0\), and the projection correction of the omitted \(d\), whose first advance lies in \(M_4\); hence all three commutator terms on the mark are in \(q\mathcal P_4\). The strict prefix has five distinct proper nonzero-head rows, forcing \(K Y_S=0\). At the first possible nonzero input, the sixth row, \(K Y_S\) is minus the square of the diagonal times the input. It follows that \(Y_S\) vanishes there too.

For \(S=1\), let \(B\in x\mathcal P_4\) be the interpolant with
\[
                             \beta_i B(t_i)=q_i E(t_i)
                                      \quad(1\le i\le6)
\]
just obtained. It is nonzero, since at the first five none of its three factors on the right vanishes. The same interpolation for \(S=x^j\) implies \(\deg B\le3+\ell\): if \(B/x\) had excessive degree, take the least \(j\le2-\ell\) raising its degree to five. It could not have the same values at six distinct clocks as a polynomial of degree at most four.

Now take \(Y=q E-\beta B\). Its true primitive discrepancy is \(T Y+\beta JB\in q\mathcal P_3\). The input and output vanish through the sixth debut (the input also zero at the sixth), so the multiplier has all \(\ell\) extra roots. Hence for \(S_0\in\mathcal P_{3-\ell}\) one has
\[
                     T Y=q E S_0-\beta JB,\qquad
                     JB(t_i)=B(t_i)S_0(t_i)\quad(1\le i\le6).
\]
The second equality uses \(\beta_i\ne0\), not division by \(E(t_i)\), and therefore remains valid when an extra shares the sixth clock. The polynomial \(JB-B S_0\) has degree at most six and vanishes at those six nonzero values and at zero, so it is identically zero. Over the complex numbers (or the algebraic closure), every distinct root of \(B\) is then a root of \(JB\) of strictly greater multiplicity, because \((JB)'=B\). The degree difference is one and \(B(0)=0\), so \(B=\alpha x^m\) with \(\alpha\ne0\) and \(m\ge1\). Thus \(S_0=x/(m+1)\), and
\[
                              T Y=XY/(m+1),\qquad K Y=0.
\tag{1}
\]

## 2. Exclude the implicit sixth where its zero-clock support is paid

If \(Y\) vanishes at every reflected zero row, any first nonzero \(Y\) is at a nonzero clock. Equation \(K Y=0\) forces its diagonal to be zero, while (1) makes the output nonzero at that row, a contradiction. If \(Y=0\), summation after multiplying by \(x\) gives
\[
                      0=\sum_i x_i Y_i
                          =-\alpha\int_0^1 x^{m+1}\,dx\ne0 .
\tag{2}
\]
Here \(q\) has zero numerical pools after local projection of \(d\), and retained ordinary scalar moments are exact. The reflected zero coordinates are the literal terminal (where \(q=0\)), and possibly off-grid pole rows at \(1-\rho=0\). Thus \(Y\) does vanish at all of them if \(\rho\ne1\) or if \(0\) is one of the extra labels in the hull \(E\).

For \(\ell\le1\) the possible untested pole at reflected zero is also harmless. The input \(XY\) uses mark \(q xE\in q\mathcal P_2\) and scalar polynomial \(xB\) of degree at most five. Its commutator is in \(q\mathcal P_4\) and vanishes at the first five clean clocks, so \(K(XY)=0\). From (1) and \(K Y=0\),
\[
                              T(XY)=X^2Y/(m+2).
\]
A first nonzero coordinate of \(XY\) is at a nonzero clock. Its zero commutator forces diagonal zero, contrary to this exact primitive. Therefore \(XY=0\), again contradicting (2). When \(\ell=2,\rho=1\) and \(0\notin E^{-1}(0)\), \(K(XY)\) has not been paid; no blanket diagonal claim is made there.

## 3. The same-clock peer is independently impossible in the two-or-fewer cell

If an extra preceding sixth is at \(e=t_6\), a hypothetical nonzero sixth diagonal made \(B(e)=0\) in §1, contrary to its nonzero monomial form. So in this same-clock case, even the zero-pole exception of §2 cannot allow a nonzero diagonal.

On the other hand, the actual scalar probe \(p_6=x\prod_{i=1}^{5}(x-t_i)\) has zero input throughout the strict sixth prefix, at every extra and at the reflected origin. Its degree-six primitive residual is \(q\mathcal P_4\). At the earlier same-clock peer, both base and true numerical output are zero while \(q\ne0\). Thus its residual multiplier is zero at the shared clock \(t_6\). The genuine primitive is consequently exact there at the later weighted clean row. Triangularity gives
\[
                     T_{66}=Jp_6(t_6)/p_6(t_6),
\]
where the index \(6\) denotes the sixth proper representative, not the sixth literal reflected row. The denominator is nonzero by distinctness. The replay verifies the numerator nonzero for all six fixed choices of \(t_6\), at two splitting primes with the leading coefficient of \(D\) and every integration denominator a unit. This contradicts the just-earned zero diagonal. Neither hypothesis requires two extras to occupy exactly two physical rows.

## Replay

The direct pin supplies true ranks, chronology, and primitive/commutator bands. Both exact modes check the six actual primitive roles at two split places. No whole-tableau Lean-native certificate or unrestricted floor change is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
