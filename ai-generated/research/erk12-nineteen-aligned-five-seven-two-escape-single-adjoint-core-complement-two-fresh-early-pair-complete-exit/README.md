# The early middle pair cannot support a complementary two-fresh inlet

**Theorem.** Retain the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) complementary single-clock core with \(\alpha=0,\delta=1,\beta=0\). If both actual first-seven inlets are fresh, the remaining sole pair at physical \((8,9)\) is impossible. Together with the previous late-pair exit, this closes the complete two-fresh branch. The unrestricted real ERK12 interval remains **19–20**. Exact original-tableau proof, not native Lean.

## 1. Actual paired supports and their scalar models

Use the [actual complementary inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md), §§2–4. The true once-advanced middle pairing has rank three, equal to the rank of the strict five-by-five middle block \(D\); its sole pair is now physical \((8,9)\). Let \(\lambda\) be that clock, \(t=c_3,\ p=2t=c_4=c_5\), and \(\xi\) be the actual shared fixed host; set \(q=1-\xi\). The paid three-step scalar pairing is positive for the true seed models
\[
                      f(X)=X^2(X-p)^2,\qquad s(X)=(1-X)^2(X-\xi)^2.
\]
It follows that the last corner tap is zero. Otherwise the unequal last two clocks force the last reverse seed read to vanish by the actual commutator. Rank three and the nonzero last corner then kill the only length-three path ending at the penultimate middle stage. The three-step pairing would vanish, contradiction.

Therefore \(D^2\) uses only the first two source columns and \(\ker D\) consists of the two last axes. Indeed the last two columns of \(D\) are zero, the third maps into their span, and its first three columns are independent. The exact positive paired clock formula is
\[
                     \lambda l=n,\quad l=\int_0^1sJ^2 f>0,\quad
                             n=\int_0^1sJ^2(Xf)>0,              \tag{1}
\]
where \(J\) is integration from zero. This follows by paying \(D^2(C-\lambda I)f=0\) in the original tableau. The clean half of the pair differs from the earlier clean \(p\), by the saturated clean census. Thus \(t\), \(n\), and \(n-pl\) are all nonzero.

Use the anchored bases \(X^j,(1-X)^i\), \(1\le i,j\le5\). The paid once-advanced, ordinary, and clock pairings have matrices
\[
 B_J(i,j)=i!j!/(i+j+2)!,\qquad
 B_0=D_* B_J+B_JD_*,\qquad B_C=B_JD_*,
 \quad D_*=\operatorname{diag}(2,3,4,5,6).
\]
The forward hyperplane defining row is \(\ell_f=(1-\rho_f,2p,3p^2,4p^3,5p^4)\). The reflected fresh row is \(\ell_r=(1-\rho,2q,3q^2,4q^3,5q^4)\), with its actual \(\rho\ne0\). By rank three a right null has scalar coefficients \(v=B_J^{-1}\ell_r^{\mathsf T}\ne0\). Its actual middle column is killed by \(D\): its image is in the right annihilator of the true suffix-zero rows and has zero first read, whereas that annihilator line has nonzero first read. Hence it vanishes at both first-pair sites, regardless of which is raw.

Write \(\phi(X)=\sum_j v_jX^j\), and \(J_5^*(X)=X(D_5(X)-D_5(\xi))/(X-\xi)\). At the clean prefix stage5 the pure fifth coefficient is fixed by \(\phi(p)\) and the known nonzero \(w_5\). Therefore at the clean half of the middle pair the zero actual read gives
\[
                        B=\phi(\lambda)J_5^*(p)
                                -\phi(p)J_5^*(\lambda)=0 .      \tag{2}
\]
This equation is affine in the reverse derivative parameter \(\rho\); we will not divide by its coefficient.

## 2. Three actual supported linear constraints

The four-dimensional actual reverse row space on the five middle coordinates intersects the plane of the first two axes nontrivially. Choose a nonzero such row and write \(d^{\mathsf T}\) for its anchored coefficients. It is nonzero as a scalar model by inlet injectivity. Since its only middle coordinates share \(\lambda\),
\[
                 d^{\mathsf T}(B_C-\lambda B_0)=u\ell_f
\]
for some scalar \(u\). Put \(\eta=d^{\mathsf T}B_J\), \(x_*= \eta_1\); both \(x_*,u\) cannot be zero. The last four columns of \(B_J^{-1}D_*B_J\) are \(j e_{j-1}-(j+1)e_j\), \(2\le j\le5\). Hence
\[
  \eta_j=x_*\frac{2\lambda^{j-1}}{j+1}
            +u\frac{\sum_{k=2}^j\lambda^{j-k}k p^{k-1}}{j+1},
                  \qquad 1\le j\le5 .
\]
The empty sum is zero. This necessary recurrence has no coefficient involving \(\rho_f\).

Let \(F\) be the coefficient column of \((X-\lambda)f\). Its genuine actual prefix-zero model is zero at both first-pair coordinates after one advance by strictness, so \(\eta F=0\). Membership of \(d\) in the true reverse hyperplane is \(\eta v=0\). Finally its middle support is disjoint from the right null, so the ordinary scalar pairing gives \(\eta B_J^{-1}B_0v=0\). Thus all three two-by-two minors of these three equations in \((x_*,u)\) vanish, regardless of any rank drop of the row equations. The first equation uses the true advance through order twelve; the last uses only a true ordinary pairing. No actual ordinary weight or anonymous tableau coordinate has been inverted.

## 3. Characteristic-zero elimination

For each of the three minors take its exact resultant with (2) in \(\rho\), then homogenize in \(\lambda\) via (1), using \(n,l\) scaled by the same positive denominator. Their formal \(t\)-degrees are \(27,27,40\). Each is exactly divisible over \(\mathbb Q(\xi)\), with \(\xi\) initially a formal variable, by the earned \(t^2 n(n-pl)\); the three quotient coefficient arrays are polynomials in \(\xi\) with rational coefficients. Their degrees in \(t\) are \(20,20,33\).

The rational center has simple fixed-host residue 246 modulo 491. The irreducible off-center host quartic (proved in the [rank-three echo proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-rank-three-complete-exit/README.md)) has a simple place at residue 232. At both places the three original quotient degrees survive and their common gcd is one. The coprimality therefore lifts to each characteristic-zero coefficient field; one off-center place suffices for all its conjugates. This does not require an unknown \(t\) or \(\rho\) to be integral. The exact resultant implications also retain any realized eliminated-degree drop. Hence there is no early middle pair and no complementary two-fresh chart.

## Replay

Python with SymPy and python-flint reconstructs the supported row conditions, the three exact polynomial resultants and guard divisions, and both good-place coprimality checks. Cold exact runtime 16.616s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
