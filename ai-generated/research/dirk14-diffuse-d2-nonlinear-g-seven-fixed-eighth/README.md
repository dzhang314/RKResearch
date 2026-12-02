# Two exact eighth tests after the nonlinear zero-self seventh

This gives the actual next-row compatibility and a **fixed scalar fixture** exclusion after the [exact nonlinear scalar-plus-seven](../dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven/README.md). It does not exclude moving the paid shape or using other real scalar rules. No universal width conclusion follows.

Use the original six-donor hull \(F_6\), the paid seventh clock \(\tau\) with actual self zero, the polynomials \(q_j,r_j\) from dividing \(Y^jg\) by \(F_6\), and the predecessor's \(e=r_1-\rho r_0\), \(\ell,c\). Let \(A_j=gV_j-C(r_j)\), where \(V_0=H,V_1=S,V_2=Q\) are the three fixed actual ratios and \(C\) uses the true scalar polynomials through degree five. Set \(A_e=A_1-\rho A_0\), \(\Delta_e=F_6(q_1-\rho q_0)\), and \(L(Y)=\sum_{j=0}^6[Y^j]F_6 \, T_j(Y)\) with the **genuine** seventh scalar interpolant \(T_6\). Thus \(L\) is the required actual scalar action on the input \(F_6\).

At a proposed separated eighth \(y\), write \(p\) for its actual tap on the seventh donor and \(d\) for its own self. All earlier taps kill \(F_6\), so the original scalar and first mark require
\[
 \begin{pmatrix} F_6(\tau)&F_6(y)\\
 F_6(\tau)q_0(\tau)&F_6(y)q_0(y)
 \end{pmatrix}\binom{p}{d}=\binom{L(y)}{A_0(y)} .
\]
This is invertible: \(F_6(\tau)F_6(y)\ne0\), and \(q_0\) has degree one with leading coefficient that of the actual degree-seven \(g\), so \(q_0(y)-q_0(\tau)\ne0\). The other six taps are then a literal six-site causal Vandermonde solve for the scalar inputs through degree five. The remaining actual residues are
\[
 R_e=p\Delta_e(\tau)+d\Delta_e(y)-A_e(y),\qquad
 R_2=pF_6(\tau)q_2(\tau)+dF_6(y)q_2(y)-A_2(y).
\]
These conditions are necessary and sufficient for all seven scalar and three original mark outputs of this prospective row.

There is a useful exact transfer for \(R_2\). The prior primitive identities give \(Je-gU_e=-\ell\Delta_e-c\Delta_0\) and
\[
 (1+\ell')\big(J(Ye)-gU_{Ye}\big)=(Y-\ell(0))(Je-gU_e)-c(Jr_0-gU_0).
\]
Insert the actual two taps, and use the first paid mark and the fact that \(\ell(\tau)\Delta_e(\tau)+c\Delta_0(\tau)=0\) at the genuine zero-self previous row. This gives the undivided identity
\[
 (1+\ell')(R_2-\rho R_e)
       =d^2\Delta_e(y)+p(d+\tau-y)\Delta_e(\tau)
                      +(y-\ell(0)-d)R_e .
\]
Thus after \(R_e=0\), both high pieces are covered exactly by the square plus actual preceding tap. No tap is divided out. In particular if \(\Delta_e(y)\Delta_e(\tau)\ne0\), an admissible separated eighth either has both \(p,d\ne0\) or both zero. This does not give a sign cap for moving clocks.

On the frozen seven-row scalar attachment there are precisely five unused proper roots other than the two old weighted sites. One is reserved for the old first-forward anchor; interpreting all five as potential receivers only strengthens the veto. For each, the original two-tap square is live and its first unpaid \(R_e\) has strict sign \(+,-,-,+,+\) and magnitude \(>.011\). This already rules out the eighth for every orientation; the actual independent \(R_2\) and the full unfactored identity are also cross-checked.

Requires Python 3, SymPy, python-flint and the pinned positive seven-row fixture and its canonical inputs.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
