# DIRK14 width-19 M₄ f₅=3: exactly five earlier heads in the omitted-root pocket

This is a scoped real rank-three result, not an exclusion of the
whole width-19 chart. Assume the same real C(2), terminal-one,
full-E₁₁ M₄, \(f_5=3,\ k=0,\ z=2\) [omitted-root situation](../dirk14-m4-rank-three-corefree-omitted-clock/README.md).
Let \(P\) be the quartic head divisor of \(D\), with omitted roots
\(\tau,a\). The first proper clean row is \(i_a\). Let \(X\) be the
distinct actual head labels outside \(\tau\) before \(i_a\), as in the
[minimal prefix proof](../dirk14-m4-rank-three-corefree-minimal-prefix/README.md).
That proof and the [four-head pencil exclusion](../dirk14-m4-rank-three-corefree-four-head-pencil-exclusion/README.md)
give \(|X|\ge5\). This packet proves **\(|X|=5\)**, via a fixed
five-point rational interpolation obstruction that retains the active
hidden \(\tau\)-block rather than discarding it.

## 1. Two literal columns with the same earlier zeros

Set \(Q=(x-\tau)P\), and use the paid clean contrast \(\Theta\in E_5\),
with numerical support the three clean sites \(0,a,1\) and model \(Q\).
The true \(C\Theta\in E_6\) has numerical support only at \(i_a\)
and the terminal. Since \(Ae_s=0\),
\[
 Ae_{i_a}=T(c)+u+wR_3(c),\qquad
 T=\frac{J[xQ]}{aQ(a)},\quad u\in U_f,\quad \deg R_3\le3,
\]
by the exact grade-seven primitive error. The denominator is nonzero.
The full literal column gives the actual diagonal \(A_{i_ai_a}=T(a)\ne0\)
because the row is clean; it vanishes on every earlier physical row.
The fixed contacts \(J[xQ](r)\ne0\) at the interior \(D\) roots were
already verified in the [quintic diagonal packet](../dirk14-m4-rank-three-corefree-rational-head/README.md).

The commutator \(K=CA-AC-A^2\) on \(C\Theta\) is a genuine \(F_8\)
vector (the scalar primitive identity is \(xJ-Jx=J^2\)). It also
vanishes on every earlier physical row by the exact earlier zero
prefix of \(C\Theta\). At the clean pivot \(i_a\) its literal value is
\(-A_{i_ai_a}^2 aQ(a)\ne0\).
The canonical \(E_8=P_7(c)+U_f+wP_4(c)\) decomposition has scalar
band for pure \(F_8\) equal to a multiple of \(H_8=L_6+L_7\),
where \(L_j\) are shifted Legendre, \(L_j(1)=1\). Its head and core
vanish at clean rows; hence the coefficient of \(H_8\) in this
commutator is nonzero. Divide by it:
\[
   K(C\Theta)/\lambda=H_8(c)+u'+wR_4(c),\qquad
    u'\in U_f,\quad \deg R_4\le4.
\]
No higher grade error is used.

On each earlier head row outside \(\tau\), \(w=P(c)\); every core
component there is zero (the separate literal \(h\)-mask has \(w=0\)).
Thus the polynomials
\[
   N=T+P R_3,\qquad M=H_8+P R_4
\]
vanish on the actual labels \(X\), with degrees at most seven and
eight, respectively. In particular \(N\) is nonzero because it
equals \(T\ne0\) at every root of \(P\). This includes any head
row at zero or a repeated physical label; only distinct roots
are used.

## 2. Pay the exceptional clock by its actual signed trace

At \(\tau\), write \(g=q_{j_\tau}\ne0\) at its unique clean row,
and \(q_0=\sum_{c_i=\tau}q_i\ne0\). The earlier theorem gives
all \(q\)-active hidden \(\tau\)-rows strictly before \(i_a\).
The local \(U_f\) has zero clean value and zero full \(q\)-pair,
so the hidden-only \(q\)-row kills it as well. This same hidden
row acts on the unit by \(q_0-g\), and on \(w\) by \(P(\tau)q_0\)
(from the proved local \(q(P-v)=0\) and \(w=0\) on the clean row).
Pair that hidden row with each of the prior two literal zero
prefixes. It gives
\[
 (q_0-g) T(\tau)+P(\tau)q_0 R_3(\tau)=0,\qquad
 (q_0-g) H_8(\tau)+P(\tau)q_0 R_4(\tau)=0.
\]
Consequently \(q_0 N(\tau)=g T(\tau)\) and
\(q_0 M(\tau)=g H_8(\tau)\). It is unnecessary to assume that
the hidden-only \(q\)-pool \(q_0-g\) is nonzero. The pooled
\(q_0\), the single clean \(g\), and \(T(\tau)\) are all
nonzero in this precise pocket.

## 3. Fixed interpolation contradiction if six heads are early

If \(|X|\ge6\), divide \(N,M\) by the monic true hull
\(\Omega=\prod_{\xi\in X}(x-\xi)\). Write \(N=\Omega A_1\),
\(M=\Omega B_2\); then \(\deg A_1\le1,\ \deg B_2\le2\).
If \(|X|>7\) then already \(N=0\), impossible; in the rest
\(A_1\ne0\). The four roots of \(P\) are not labels in \(X\),
and \(\tau\) is excluded in its definition, so \(\Omega\) is
nonzero at all five \(D\)-roots other than \(a\). At the four
\(P\)-roots, \(N=T,\ M=H_8\). At \(\tau\) the previous section
gives the same ratio. Hence
\[
       A_1(r)H_8(r)-B_2(r)T(r)=0
       \quad\text{for every }r\in\operatorname{roots}(D)\setminus \{a\}.
\]
The \(5\times5\) coefficient matrix with columns
\(H_8,\ xH_8,\ T,\ xT,\ x^2T\) on these five numerical labels
is nonsingular for each of the six choices of \(a\).
Indeed, the monic \(Q\) here is the degree-five divisor of \(D\)
omitting \(a\), so the matrix after multiplying the last three
columns by the nonzero constant \(aQ(a)\) depends on no unknown
tableau coefficient. The exact replay gives products of the six
determinants 1182 and 526 modulo the split places 1237 and 1361.
The leading coefficient 429 and the primitive denominators at
most seven are units, and the six fixed roots are distinct there.
Thus no characteristic-zero determinant can be zero. This
contradicts \(A_1\ne0\) and proves the upper cardinality bound.

Together with the earlier lower cardinality proof, exactly five
distinct off-\(\tau\) heads precede \(i_a\). There is at most one
physical unmasked dirty head row at each such label, by the
full local \(D_{12}\) trace. The omitted-root
[head-count theorem](../dirk14-m4-rank-three-corefree-head-count/README.md)
therefore leaves exactly three, six, or seven distinct off-\(\tau\)
head labels after \(i_a\), for total head counts \(9,12,13\).
This count does not restrict \(q\)-zero masked physical rows or
the placement of the true ordinary clean clock at \(\tau\).

    python3 -B replay.py
    lean -j1 ContactRatio.lean
    sha256sum -c SHA256SUMS

Python replays the two fixed split-field determinant batches.
Stock Lean checks the signed trace refund and the shared-quotient
ratio cancellation; the full chronological argument is mathematical.
