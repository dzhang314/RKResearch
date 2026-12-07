# Exact grouped mantissa correlations and coefficient-conversion equivalence

Status: independently audited written proof and exact arithmetic replay (PASS); not native Lean. This is a coefficient-storage theorem, not a fitted accuracy score or execution-roundoff analysis. It complements the earlier independent-relative, binade-weighted and conditional phase/covariance results.

## 1. Which mantissa errors are exactly the same?

Use binary round-to-nearest, ties to even, with \(q\ge2\) significant bits and no exponent-range clipping. Write each nonzero real coefficient as \(x_i=s_i2^{e_i}m_i\), where \(s_i=\pm1\), \(e_i=\lfloor\log_2|x_i|\rfloor\), \(1\le m_i<2\). Put \(u=2^{-q}\), \(\Delta=2u\), and
\[
d_q(m)=\operatorname{RNE}_q(m)-m,\qquad |d_q(m)|\le u.
\]
On this binade the mantissa rounds to the uniform lattice \(\Delta\mathbb Z\), including both endpoints. Correct binary rounding commutes exactly with sign and integer powers of two. Consequently the coefficient error is \(s_i2^{e_i}d_q(m_i)\).

For clarity there are two grouping statements.

**At a fixed precision.** Two nonzero mantissa error magnitudes are equal if and only if their mantissas are congruent up to reflection modulo \(\Delta\mathbb Z\). Necessity follows immediately from \(d_q(m_i)=\eta d_q(m_j)\), \(\eta=\pm1\): the rounded mantissas are lattice points, so \(m_i-\eta m_j\) is a lattice multiple. For sufficiency, if \(m_i=\eta m_j+k\Delta\), nearest-lattice rounding commutes with reflection and integer translation away from midpoint ties, giving \(d_q(m_i)=\eta d_q(m_j)\). At midpoint ties translation by an odd \(k\) reverses the choice of even endpoint and adds a minus sign; translation by even \(k\) preserves it. Exactly representable mantissas form a zero-error group and can be omitted. In the midpoint case both congruence signs may be possible, but this parity-corrected error sign is unambiguous. This is an exact lattice statement, not an independence assumption.

**Eventually, uniformly for a fixed finite tableau.** Let \(\mathbb D=\mathbb Z[1/2]\). Nondyadic mantissas \(m_i,m_j\) have eventually equal or opposite errors if and only if
\[
                    m_i-\eta m_j\in\mathbb D,\qquad \eta\in\{1,-1\}. \tag{1}
\]
In fact necessity needs only one precision with an exact equality, and sufficiency holds as soon as the fixed dyadic translation is an integer multiple of \(\Delta\), since nondyadics cannot be midpoint ties. If the translation is an integer divided by \(2^k\), \(q\ge k+1\) suffices. The sign \(\eta\) is unique for nondyadics: both signs would imply \(2m_j\in\mathbb D\), hence \(m_j\in\mathbb D\). Dyadic mantissas themselves are exactly representable eventually.

Partition the nondyadic mantissas by (1). For each class \(C\) choose a representative \(m_C\), with signs \(\eta_i\) from \(m_i-\eta_i m_C\in\mathbb D\). On the full real coefficient coordinate space define a column \(v_C\) by \((v_C)_i=s_i2^{e_i}\eta_i\) for coefficients in this class and zero otherwise. For all sufficiently large \(q\) the exact rounded tableau vector is
\[
             \widehat x_q=x+\sum_C v_C d_q(m_C).                 \tag{2}
\]
Changing representative changes at most the sign of its perturbation coordinate, leaving the following magnitudes invariant. For rational data all tests are exact denominator arithmetic. For algebraic data (1) requires a proved dyadic relation, e.g. exact arithmetic in a common number field; a numerical near-equality is not a merge certificate.

## 2. Grouped derivatives and exact higher-degree effects

For a normalized elementary weight \(F_t(x)=t!\,b^T\Phi_t(A)\), and also for any polynomial of the tableau coefficients, define the exact grouped polynomial
\[
P_t(d)=F_t\Bigl(x+\sum_C v_C d_C\Bigr)-F_t(x).
\tag{3}
\]
At the actual class errors (2), this is the exact finite coefficient-conversion leakage. Its linear coefficients are \(g_{t,C}=\nabla F_t(x)v_C\). Hence
\[
|F_t(\widehat x_q)-F_t(x)|\le uG_t+O(u^2),\qquad
G_t=\sum_C|g_{t,C}|
      \le\sum_i 2^{e_i}|\partial_iF_t|
      \le\sum_i|x_i\partial_iF_t|.                             \tag{4}
\]
All constants are for the fixed tableau. \(G_t\) is the exact first-order worst-case support for the *relaxed* box of independent class variables \(|d_C|\le u\). A grouped Euclidean norm similarly gives variance \(u^2\sum_C g_{t,C}^2/3\) for independent centered uniform class errors at linear order; no such stochastic behavior is asserted for deterministic RNE. Unlike the L1 inequality, no general ordering of grouped and independent Euclidean energies is claimed.

More precisely, if the first nonzero homogeneous piece of (3) has degree \(j\), its relaxed-box maximum equals
\[
u^j\bigl(\max_{\|z\|_\infty\le1}|P_{t,j}(z)|+O(u)\bigr).
\tag{5}
\]
The leading maximum is positive since a nonzero polynomial cannot vanish on the whole box. This is a uniform Taylor expansion on a compact set and proves a sharp relaxed-box power law. Actual rounding leakage is \(O(u^j)\), possibly smaller or zero along all actual phases. If (3) is identically zero, the weight is exactly preserved at every sufficiently high precision. Vanishing grouped first derivatives alone need not imply this.

For example the two coefficients with mantissas \(4/3\) and \(5/3\) are reflections (their sum is the dyadic translation 3). Thus \(b=(1/3,5/12,1/4)\), with equal scales \(1/4\) on its first two mantissas, has exact consistency preservation and \(G_\bullet=0\). In contrast the two positive weights \((1/3,2/3)\) have the same mantissa \(4/3\), scales \(1/4,1/2\); the grouped consistency bound is \(3/4\) and actual residual is \(\pm u/2\) on the two parity phases.

The partition is not a complete characterization of deterministic correlations between different classes. Consider the positive weights
\[
                         b=(2/7,9/28,11/28).
\]
Their mantissas are \(1+r/7\) with \(r=1,2,4\), at the common scale \(1/4\). They belong to three distinct reflection/dyadic classes, so \(G_\bullet=3/4\) and the grouped consistency polynomial is nonconstant. Yet every \(2^{q-1}\) permutes the residue set \(\{1,2,4\}\) modulo 7. The nearest-integer rounding errors for those residues, multiplied by 7, sum to \(-1-2+3=0\). Thus the rounded sum is exactly one at **every** precision \(q\ge2\). These weight-only examples can be realized by zero explicit stage matrices. This exact cross-class cancellation is why (4) and (5) must not be interpreted as exact phase predictions or necessary leakage lower bounds.

## 3. Exact commutation with stage replication and certain quotients

Coefficient storage is a property of a representation, not only of its unrounded B-series. To specify the invariance that grouped errors do enjoy, consider an expanded tableau \((\widetilde A,\widetilde b)\) with a partition of its stages into classes \(I_i\) corresponding to an original tableau \((A,b)\). Suppose its exact aggregate row and output identities are
\[
\sum_{k\in I_j}\widetilde a_{rk}=a_{ij}\quad(r\in I_i),
\qquad \sum_{r\in I_i}\widetilde b_r=b_i.                         \tag{6}
\]
Smaller-tree induction shows every expanded stage in class \(I_i\) has the original stage-\(i\) Butcher weight, so every elementary weight agrees. This holds for arbitrary implicit matrices as well as explicit ones; it is an identity of tree polynomials, not a choice of global implicit solver branch.

Group the mantissas of **both** tableaux together by (1). Write \(\nu(x)\) for the vector of signed scales of any coefficient in this union (one nonzero component for a nondyadic coefficient, zero for a dyadic or zero coefficient). The map \(T_d(x)=x+\nu(x)\cdot d\) is the exact formal grouped perturbation. The same quotient identities (6) hold under this perturbation for all independent \(d\) **if and only if**
\[
\begin{split}
\sum_{k\in I_j}\nu(\widetilde a_{rk})&=\nu(a_{ij})\quad(r\in I_i),\\
\sum_{r\in I_i}\nu(\widetilde b_r)&=\nu(b_i).
\end{split}                                                       \tag{7}
\]
These are just the coefficient equalities of the affine aggregate polynomials. Under (7) the full grouped polynomials (3) of the two tableaux agree, including every homogeneous degree and both first-order norms, and actual RNE commutes with this quotient at all sufficiently high precisions. This iff concerns the stated aggregate identities for all independent class errors; equality of elementary weights alone could have further unobservable cancellations.

A useful case requires no eventual threshold: split any entry \(a_{ij}\) or \(b_i\) among stage copies into multiples \(\lambda_k x\) where \(\lambda_k\) is zero or a signed integer power of two and \(\sum_k\lambda_k=1\); ensure (6) in every row copy. Then \(\nu(\lambda_kx)=\lambda_k\nu(x)\), so (7) holds. Moreover \(\operatorname{RNE}_q(\lambda_kx)=\lambda_k\operatorname{RNE}_q(x)\) exactly at every \(q\ge2\). Therefore the actually rounded tableau also has the original rounded quotient at every precision. For an explicit source, place each set of copies together in original stage order, distributing strict taps only to earlier classes; the construction is still explicit. Signs/nonnegativity of original entries can be retained by using positive splits. Other implicit structural restrictions must be checked separately.

In particular replicate the entire tableau in \(M=2^k\) uncoupled identical blocks, dividing each block's output weights by \(M\). The elementary weights are unchanged both before and after RNE, and all grouped polynomials agree exactly. In the ordinary independent-relative gradient, each block contributes \(1/M\) times the original gradient: differentiation of its independent block weight gives this factor for both output and stage variables. Thus the independent L1 norm is unchanged whereas the independent L2 norm shrinks by \(1/\sqrt M\), with *identical actual conversion leakage at every precision*. This is a strict invariance failure of the independent Euclidean score; it is not an improvement in coefficient arithmetic, and redundant execution may cost much more. The grouped scores avoid this particular failure.

## 4. A stronger obstruction to representation-independent storage scores

Even grouped conditioning cannot be invariant under **all** equivalent representations. We can split a coefficient into a dyadic part and a small residual, distribute those pieces among stages with identical profiles, and thereby improve coefficient conversion arbitrarily. Here the precise claims involve representation redundancy and exact mathematical aggregation, not a high-precision implementation of the stage sums.

### 4.1 General real ERK: an effective precision increase by cloning

For each original coefficient \(x\), choose a decomposition \(x=\sum_{\ell=1}^{M}x^{(\ell)}\) (zero pieces allowed). Replace each source stage \(i\) by \(M\) copies \((i,k)\) in increasing source-stage order. The row of every copy \((i,k)\) taps predecessor \((j,\ell)\) with entry \(a_{ij}^{(\ell)}\), independent of \(k\). The output weight on \((i,\ell)\) is \(b_i^{(\ell)}\). All copies within a class have identical rows, the expansion is strictly lower triangular, and (6) holds exactly. Thus this \(Ms\)-stage tableau is the same unrounded RK method in elementary weights of every order. After independent deterministic rounding of every stored entry, copy rows are still identical; the exact rounded quotient is obtained by summing the rounded pieces of each original coefficient. This is exact by the same induction even if those sums would require more than \(q\) bits to represent as single coefficients.

Fix \(q\ge2\). For each nonzero real \(x\), recursively truncate the current residual toward zero to \(q\) significant binary bits, removing \(M-1\) such exact pieces; the last piece is the remaining residual. Every piece has the sign of \(x\), or is zero. If the current residual has binade exponent \(e\), its new residual lies strictly below \(2^{e-q+1}\) in magnitude, hence has exponent at most \(e-q\), unless it vanishes. The first \(M-1\) pieces are exactly representable at precision \(q\); only the last can round. Therefore the rounded sum satisfies
\[
\left|\sum_{\ell=1}^{M}\operatorname{RNE}_q(x^{(\ell)})-x\right|
                    \le 2^{\lfloor\log_2|x|\rfloor-Mq}.           \tag{8}
\]
This is an effective \(Mq\)-bit absolute error *bound*, not an assertion that the sum equals \(\operatorname{RNE}_{Mq}(x)\) (it can be still more accurate after leading zeros in a residual). All coefficients simultaneously enjoy (8) on the rounded quotient. Nonnegative entries/output weights and the exact unrounded clocks are preserved by the expansion.

There is also a fixed expansion independent of \(q\). Truncate each \(x\) to \(K\) leading significant binary bits and express that dyadic part as at most \(K\) signed powers of two, each exactly representable at every \(q\). Use the tiny residual as the last piece and pad zeros to \(M=K+1\). Its exponent drops by at least \(K\); for all \(q\ge2\) the rounded aggregate obeys
\[
                       |\widehat x_{\rm agg}-x|
                              \le 2^{-K}\,u\,2^{e(x)}.            \tag{9}
\]
This gives an arbitrarily small uniform half-ulp amplitude bound as the finite redundant representation grows. It is not an assertion of improvement over an already exact or accidentally cancelled direct RNE leakage in every particular phase.

### 4.2 Rational ERK: exact uniform contraction of all coefficient errors

For a rational tableau choose an integer \(K\ge1\) with
\[
                         2^K\equiv1\pmod{d_o}
\]
for each odd part \(d_o\) of a reduced coefficient denominator (the \(d_o=1\) restrictions are vacuous). Such \(K\) exists by finiteness of the unit groups, and arbitrary positive multiples also work. Put \(\rho=2^{-K}\). Then
\[
                            x=(1-\rho)x+\rho x,                  \tag{10}
\]
where the first summand is dyadic for every coefficient. Express it as a finite sum of signed binary powers, all of the same sign as \(x\) and exactly representable at every \(q\), and keep \(\rho x\) as the last piece; choose a common sufficient \(M\) by zero padding. Use the duplication construction in §4.1. All exact original coefficients are recovered on quotienting.

Since power-of-two scaling commutes with rounding, the rounded quotient satisfies the **exact vector identity**
\[
               \widehat x_{\rm agg,q}
                =(1-\rho)x+\rho\operatorname{RNE}_q(x)
                =x+\rho(\widehat x_q-x)                           \tag{11}
\]
simultaneously for every original coefficient and **every precision**, with no clipping. In the eventual grouped model, the dyadic powers have zero errors and the residual \(\rho x\) has the same mantissa class as \(x\), with signed scale contracted by \(\rho\). Thus the entire grouped polynomial of the expanded tableau is precisely
\[
                             P_t^{\rm expanded}(d)=P_t(\rho d). \tag{12}
\]
In particular both grouped first-order norms contract by the exact factor \(\rho\), and each homogeneous piece of degree \(j\) contracts by \(\rho^j\), for *every* tree. This is not a phase-average estimate. Taking larger multiples of \(K\) makes the coefficient-conversion error vector arbitrarily small at every precision without changing the unrounded B-series. For any fixed finite collection of weights, the actual normalized leakage is uniformly \(O(\rho u)\) by polynomial continuity and the half-ulp bound; this does not require nonzero direct leakage. When lower homogeneous degrees vanish they have the sharper exact scaling (12).

For example in Ralston2, the non-dyadic coefficient \(a_{21}=2/3\) is split as \(1/2+1/6\), with \(\rho=1/4\); its output weights \(1/4,3/4\) are dyadic. Tapping two identical origin copies reduces its exact rounded second-order moment error by a factor of four at every precision, since the rounded output weights are exact for \(q\ge2\). Larger even \(K\) and the corresponding dyadic pieces reduce this error by \(2^{-K}\). Conversely the redundant tableau with zero stage rows and \(b=(1/3,2/3)\) rounds with a nonzero consistency error, whereas its one-stage aggregate \(b=1\) rounds exactly. Thus canonical stage reduction can improve *or worsen* deterministic coefficient conversion. Neither direction is a universal theorem for actual RNE.

Equations (8)–(12) rule out a representation-invariant positive lower bound on actual coefficient-conversion leakage or on the grouped response over all unrounded B-series-equivalent representations with unrestricted redundant stages. A score of a specified (for example, canonical minimal) representation remains meaningful, but is not an exact measure of every equivalent representation's storage error. Power-of-two replication invariance from §3 remains useful, but it is more limited. The exact dyadic-ring order barrier remains intact: these rounded tableaux still have only dyadic coefficients, and arbitrary accuracy by expansion is not exact attainment of forbidden orders. These constructions may increase stage count, row sparsity, arithmetic work, and summation error; they are **not** a recommendation to execute redundant RK stages in low precision. They describe coefficient storage in exact arithmetic after conversion, and should be read together with the existing separation of storage leakage and execution roundoff.

## Exact replay

`verify.js` is dependency-free exact rational binary rounding, with no floating approximation in the comparisons. It checks the finite lattice equivalence and tie signs on small rational mantissas, eventual reflection classes, all three consistency examples, actual class reconstruction on six rational tableaux, full direct tree weights through order five across replicated and refined tableaux, exact independent-gradient norm reduction, grouped homogeneous coefficients along a fixed class direction, signed q-bit chunk bounds and fixed uniform amplitude bounds, and rational coefficient contraction at every tested precision. The algebraic proofs establish the unrestricted claims; these are finite exact checks, not numerical ODE experiments. Run `node verify.js` and compare with `expected.json`.
