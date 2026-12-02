# A genuine two-affine-hull ninth gate for the nonzero-shift quintic

This proves an exact finite ninth-read reduction on the
[real nonzero-shift scalar curve](../dirk14-diffuse-d2-quintic-nonzero-shift-scalar/README.md).
It uses a physically realized prior eight and its true zero-self
extension identity as assumptions. The specific
[scalar-plus-eight prefix](../dirk14-diffuse-d2-quintic-nonzero-shift-eight/README.md)
does not automatically satisfy the new hull conditions. The six
exact candidates below are **cofactor and hull gate pairs**,
not signed realised ninth rows, a completed forward restore,
or an ordinary order-fourteen tableau.

## Preserve literal causality and the eighth discrepancy

Use the notation of the
[exact first-eight gate](../dirk14-diffuse-d2-quintic-nonzero-shift-gate/README.md):
on the earlier origin and six distinct proper donors,
\(q=\Phi E+M m\), \(\deg E\le4\) with \(q\in P_3\) iff
\(E\in\ker L\), \(L(E)=[Y^{-1}](\Phi E/M)\).
Define \(\mathcal I(m)=J(Ym)/Y\) and
\(M\mathcal I(m)=\Phi C+V\).
Write \(t\) for the paid eighth clock, \(c_8\ne0\)
for its actual cofactor, \(\lambda_8\) its proved regular
discrepancy parameter, and \(K(E)=(E+\lambda_8m)(t)\).
Then its **literal** raw input differs from the prior
scalar polynomial \(Ym\) by \(c_8\Phi(t)K(E)\).
Neither a donor is removed nor a column is made noncausal.

At prospective ninth \(y\ne0\), separated from its earlier
donors, let \(c_y\ne0\) be the actual cofactor and let
\[
     \lambda=(c_yM(y)-y)/(c_y\Phi(y)).
\]
The new normalized self is \(\gamma\); its true tap \(a_{9,8}\)
on the already-realized eighth is encoded as
\(\beta=a_{9,8}\,c_8\Phi(t)/(c_y\Phi(y))\).
The last physical first-forward restoration anchor is kept
last in reverse. All physical late weights in this chart are
individually live. All divisions in these definitions use
nonzero distinctness or true cardinal guards.

For any \(E\in\ker L\), the original \(q\) target polynomial
was already fixed on the first six proper rows and paid at
the eighth. Comparing the true ninth weighted input with
its scalar polynomial \(Ym\) leaves only the two literal
terms at donors 8 and 9. Subtracting the already-paid
scalar action of \(Ym\) cancels the entire original scalar
correction polynomial. After division by \(c_y\Phi(y)\),
the original remaining condition is
\[
     \lambda(\gamma m-\mathcal I(m))(y)
          +\gamma E(y)+C(y)+\beta K(E)=0 .
\]
All four marked actions hold exactly if and only if this
linear functional in \(E\) vanishes on \(\ker L\).

## A quadratic with one genuine affine control

Write \(U=\lambda\gamma\). Since \(L\ne0\), vanishing
on \(\ker L\) is equivalent to equality with \(\mu L\).
The original five equations, on \(E=1,Y,\ldots,Y^4\),
are linear in \((U,\lambda,\gamma,\beta,\mu)\) with rows
\[
      (m_k(y),-\mathcal I(m_k)(y),y^k,K(Y^k),-\ell_k)
\]
and right hand side \(-C_k(y)\).
Only the last entry in the last column uses \(\ell_4\).
The polynomial parts \(m_k,C_k\) and \(K(Y^k)\) use only
the earlier \(\ell_0,\ldots,\ell_3\), which are fixed by
the scalar branch. Thus the matrix determinant
\(D\) and all replaced-column numerators \(N_i\) are
affine in \(\ell_4\). If \(D\ne0\), the genuine remaining
bilinear equation is the quadratic
\[
                         N_U D-N_\lambda N_\gamma=0 .
\]
This is a necessary and sufficient grade-action condition
together with the actual cofactor matching below and the
earlier real scalar rows. The literal ninth is recovered
by the chronological square on the first seven donors,
after fixing its two actual taps. No generic saturation
or donation through a zero weight is assumed.

For this real scalar branch the three eligible physical
proper fillers, in increasing numerical order, are
approximately \(0.26329939,\ 0.77692148,\ 0.93081706\);
the physical test is \(y=X/\eta\).
For each one the exact quadratic leading coefficient and
discriminant are strictly nonzero, with positive discriminant.
The two roots of \(\ell_4\) lie in the following outward
intervals:
\[
\begin{array}{c|cc}
1&(.00694570,.00694571)&(.00707162,.00707164)\\
2&(.00695145,.00695147)&(.00738939,.00738941)\\
3&(.00695184,.00695186)&(.00748594,.00748596)
\end{array}
\]
At all six the original \(5\times5\) determinant, \(N_\lambda\),
\(N_\gamma\) and \(N_\beta\) are strictly live. For each
receiver the sole possible singular affine determinant value
has live \(N_U\), so is inconsistent with the original
system rather than a discarded division. These statements
are checked outward on the already certified real scalar box
and the exact filler intervals.

## The other true ninth condition is affine in the earlier hull

For each exact regular \(\ell_4\) candidate, the true scalar
weight fixes the actual \(c_y\); it cannot be chosen after the
grade solve. In dimensionless geometry \(\Phi\), let \(X_y=\eta y\)
and let \(R_7\) be the fixed exact residual physical scalar hull.
The actual cardinal integral at this proposed filler is
\[
     I_y=\int_0^1
           (X-\eta t)\Phi_X(X)\frac{R_7(X)}{X-X_y}\,dX .
\]
For the original scalar normalization it must equal
\[
                         \Theta\eta^5(M(y)-\lambda\Phi(y)).
\]
This is **affine in the coefficients** of monic \(\Phi\)
since \(R_7,\eta,t\) are already fixed, and \(M\) is a fixed
Laurent truncation of \(\Phi\). The other constraint on the
actual six-node hull is that its fifth negative Laurent
coefficient equal the chosen \(\ell_4\); it is also affine,
by series division using monic \(M\) and already fixed
earlier Laurent coefficients. Thus selecting any four
proper donors reduces these two conditions to a literal
linear solve in the sum and product of the two remaining
proper labels, when its \(2\times2\) determinant is live.
The remaining discriminant, nonzero normalization, all six
distinct physical labels and the two original low causal
gates must still be paid before claiming a ninth.

Requires Python 3, SymPy and python-flint and the immutable
nonzero-shift scalar predecessor (its transitive old
dependencies are already pinned there).

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
