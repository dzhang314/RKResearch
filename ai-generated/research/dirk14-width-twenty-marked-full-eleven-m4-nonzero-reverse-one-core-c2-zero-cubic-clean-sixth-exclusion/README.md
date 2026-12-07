# Full-eleven M4 one-axis C(2) zero pools: the sixth proper grid debut must be head-live

**Scoped theorem.** In the original real ordinary lower-triangular width-twenty order-fourteen rank tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with \(C(2)\), one-dimensional reverse invariant core, and every numerical \(q\)-pool zero, the sixth distinct proper base-live grid debut of the actual causal forward invariant projection has nonzero head. Combined with the [strict-sixth uninterrupted theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-c2-zero-cubic-strict-sixth-uninterrupted/README.md), this rules out a clean sixth debut even without any full-refund hypothesis. It leaves the head-live sixth case for separate analysis.

## 1. The actual clean-row constraints

Retain the paid cubic scalar and marked bands of the preceding strict-sixth theorem, with numerical array \(T\), base \(\boldsymbol\beta\) normalized to zero or one and escaping head \(\mathbf g\):
\[
 \begin{gathered}
 T(\boldsymbol\beta p)-\boldsymbol\beta Jp
       \in\mathbf g\mathcal P_3(C)\quad(\deg p\le6),\\
        T\mathbf g,\ T(C\mathbf g),\ T(C^2\mathbf g)
                                      \in\mathbf g\mathcal P_3(C).
 \end{gathered}
\tag{1}
\]
The exact fixed base-live nonterminal labels are zero and the six interior roots of the normalized shifted-Legendre derivative \(D_6\), all encountered; literal origin and terminal are retained. The preceding theorem shows that, strictly before the sixth proper base-live debut, there is no zero-base row with nonzero head and no unequal pair of head values at a shared base-live clock. The first five proper base-live debuts have nonzero head. Since the sixth row itself is a fresh proper base-live clock, the prefix through that row has the same no-exception property.

Use the chronological six distinct proper grid labels \(g_1,\ldots,g_5,e\), with \(e=g_6\), scaled by a common factor so \(g_1=2\). They are the six fixed roots of \(D_6\) in an ordered role, with this normalization. Let \(h_i\ne0\) be the numerical head value at the \(i\)-th grid debut \(g_i\), \(1\le i\le5\). Suppose the sixth head at \(e\) is zero. For each true marked input \(C^\ell\mathbf g\), \(\ell=0,1,2\), its entire numerical input through the sixth row agrees with \(\boldsymbol\beta P_\ell(\mathbf c)\), where \(P_\ell\) is the unique scalar polynomial of degree at most six on zero and the six grid labels, with values \(0\) at zero and \(e\), and \(g_i^\ell h_i\) at the first five proper labels. This follows from the no-exception property on the entire prefix, not from deletion of any arbitrary physical row.

Both its marked numerical output and the scalar discrepancy in (1) are zero at the sixth row since that actual head is zero. The scalar-base value there is one. Consequently
\[
                                JP_\ell(e)=0\qquad(\ell=0,1,2).
\tag{2}
\]
The fixed degree-six anchored cardinal for \(g_i\) on the full seven nonterminal grid labels has integrated value at \(e\)
\[
             c_i=\int_0^e
                  \frac{x\prod_{j\le6,j\ne i}(x-g_j)}
                            {g_i\prod_{j\le6,j\ne i}(g_i-g_j)}\,dx .
\tag{3}
\]
Here \(g_6=e\), and each \(c_i\ne0\) by the exact fixed-grid checks below. Therefore (2) says
\[
                   \sum_{i=1}^5 c_i h_i g_i^\ell=0
                                  \qquad(\ell=0,1,2).
\tag{4}
\]
There are no other source terms, because the interpolant's values at zero and the sixth row vanish and all zero-base rows are silent as inputs.

Let \(D_i=\prod_{j\le5,j\ne i}(g_i-g_j)\). The five-vector \(s_i=c_i h_i\) in (4) belongs to the two-dimensional Vandermonde kernel of the scalar moment system on the five distinct nonzero \(g_i\). The two vectors \(1/D_i\) and \(g_i/D_i\) lie in that kernel by the degree-four highest divided difference, and are independent. Hence
\[
               h_i=\frac{A+B g_i}{c_i D_i},\qquad i=1,\ldots,5
\tag{5}
\]
for real \(A,B\) not both zero. Every numerator is nonzero since every \(h_i\ne0\).

## 2. The nodal primitive and three marked comparisons

Write \(p_5=x\prod_{i=1}^5(x-g_i)\). Its scalar input vanishes on the earlier entire first-five prefix. Thus by (1) its normalized primitive \(Jp_5(g_i)/h_i\) interpolates in degree at most three on those five values, giving the highest fourth divided difference zero:
\[
                    \sum_{i=1}^5 \frac{Jp_5(g_i)}{h_iD_i}=0 .
\]
Substitution of (5) yields
\[
                    \sum_{i=1}^5
                              \frac{c_i Jp_5(g_i)}{A+B g_i}=0 .
\tag{6}
\]
If \(B=0\), multiplying by the nonzero constant \(A\) gives the fixed sum \(\sum_i c_i Jp_5(g_i)=0\), excluded by the exact nonzero guard in every six-grid role.

Otherwise normalize by \(B\ne0\), and put \(t=-A/B\). After common head normalization (which does not change any of the marked comparison equations) we have
\[
                         h_i=\frac{g_i-t}{W_i},\qquad W_i=c_iD_i\ne0 .
\tag{7}
\]
No \(g_i-t\) is zero. Clearing the true nonzero denominators in (6) gives the necessary polynomial
\[
                    S(t)=\sum_i c_iJp_5(g_i)
                          \prod_{\substack{k\le5\\k\ne i}}(g_k-t)=0,
\tag{8}
\]
of degree at most four.

Through the earlier first-five prefix, the same three marked inputs agree with their anchored degree-five scalar interpolating polynomials on zero and \(g_1,\ldots,g_5\). Their true numerical actions are still given by (1). Thus \(JP(g_i)/h_i\) for either interpolant fits degree three on the five proper labels, by subtracting its scalar discrepancy from its marked advance. This uses only the genuine cubic bank and the earlier no-exception chronology, not the hypothetical clean row in that earlier prefix.

Let \(J_{ij}^{(5)}\) denote the integrated cardinal on these six nodes (zero and the five proper labels) for source \(g_j\), evaluated at \(g_i\). Let \(\lambda_i\) be the coefficients of the fifth value minus degree-three extrapolation from the initial four labels. The three marked primitive comparison equations using (7) become
\[
 R_\ell(t)\coloneqq
   \sum_{i=1}^5\lambda_i W_i
      \left(\sum_{j=1}^5 J_{ij}^{(5)}g_j^\ell\frac{g_j-t}{W_j}\right)
                      \prod_{\substack{k\le5\\k\ne i}}(g_k-t)=0,
                         \qquad \ell=0,1,2,
\tag{9}
\]
after clearing the nonzero product of denominators. Each has degree at most five. The exact finite-field replay verifies full degrees four for (8) and five for all three of (9), and gcd one for their four-polynomial family, at both split primes for every ordered role. Hence these have no common real root by the argument below, excluding the branch \(B\ne0\). Together with the constant branch this contradicts the clean sixth row.

## 3. Exact arithmetic and scope

The standalone replay uses two prime fields, 202751 and 202987, in which the six fixed roots of \(D_6\) are distinct nonzero and not one. It checks primality and every one of the 720 ordered selections of the six labels, including the fixed nonzero cardinals (3), denominators \(W_i\), the constant branch guard, and all bounds and gcds of (8)–(9). These six roots in characteristic zero lie in the splitting field of \(D_6\); at the selected prime places its leading coefficient 429 is a unit so they are integral and reduce to the six distinct enumerated labels. All fixed normalization, cardinal, integration and \(W_i\)-denominators are units by the checks. The degree bounds of the four polynomials are attained there, giving actual full degrees and unit leading coefficients. A hypothetical common real root of them is algebraic and integral at an extending place and must reduce to a common root of the verified gcd-one family, contradiction. No freely chosen tableau parameter is reduced without this algebraicity/integrality justification.

The sixth proper base-live grid debut therefore has nonzero head in the stated true projected cubic bank. This is a necessary structural/chronological result, not a proof that the remaining head-live sixth allocation is impossible. No unrestricted bound increase or native Lean certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
