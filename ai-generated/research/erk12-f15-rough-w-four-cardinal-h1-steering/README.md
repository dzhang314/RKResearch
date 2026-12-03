# Actual rough-\(w\) \(H_1\) steering and a second feed quadratic

This is a local and algebraic result on the already paid
[low/safe/\(E_2\) manifold](../erk12-f15-rough-w-four-cardinal-chain8-sensitivity).
It is **not** an \(H_1\) zero or an order-eleven witness.
The next scalar equation is bound to a specific original
rooted condition, and one genuine regular steering direction
is certified without releasing an earned equation.

## 1. Original order-eleven test and projected derivative

The safe size-seven bush has actual high \(r_1\) coefficient
one. In its first true unary, the earlier raw difference is
the actual \(V^{a,b}\) transfer, and its old degree-eight
coefficient is \(-[X^8]L\). Since \(E_2\) and the two prior
\(\mathcal B\) reads are paid, the second unary's
raw-minus-old \(w\) profile at size nine is exactly
\[
                           \delta H_1 .
\]
Here \(H_1=\mathcal H(L_1)\) and
\(\delta=\nu_a-\nu_b\rho_a/\rho_b\ne0\).
A true size-eleven comparison of the \(T\)-marked unary
parent and the \(T^2/2\) root mark of that size-nine tree
reads this gap with the original coefficient
\(-\lambda_w(1-w)^2/2\). Two independent physical recursions
check the original comparands, not only the polynomial
parameters.

On the exact original low/safe/\(E_2\) manifold, \(H_1\)
has nonzero outward derivative in physical \(e\), about
\(-.2699419956\), and in early physical \(u\), about
\(+.02888833876\). The projected derivatives retain four
implicit pivots and the exact safe radical branch.
Outward bounds also distinguish the actual physical
gap, \(x/y\) source determinant and safe discriminant
under each free coordinate. The \(3\times3\) minor on
\(u,b,e\) for the remaining three normalized original
gates is about \(+3.78359627\cdot10^{-11}\), in particular
nonzero. This gives local independent adjustment,
not an assertion that a finite simultaneous root exists.

## 2. Original \(H_1\) determinant, without a chosen radical branch

Let \(G_h=I_X[K_5(X)(X-h)]\). After the original
\(\mathcal C\) and \(\mathcal B\) first-two payments,
subtract the \(h\) multiple of the first row from the
second. The two real taps at frequency \(e\) lie in
the \(C_z,C_w\) span. The actual frequency-\(z\)
term is itself a multiple of \(C_w\); it does not
change a determinant which already contains its
real column. Thus the original \(H_1\) is exactly
\[
 H_1=\frac{\det[(\mathcal C,\mathcal B,\mathcal H)^{\mathsf T}
                    (C_z,C_w,G_h)]}
            {\det[(\mathcal C,\mathcal B)^{\mathsf T}(C_z,C_w)]}.
\]
The literal denominator \(E_D\ne0\) is the actual
two-receiver feature pivot, not a quotient regularity
assumption inferred from a formal node count.

Put \(p=\rho_a,\ s=\rho_b,\ Q=pK_a+sK_b,\ g=a-b\).
Let \(\ell_8=[X^8]\) denote the linear leading functional.
On the three actual columns in the numerator set
\[
 D_0=\det(\mathcal C,V_b,V_a),\quad
 D_1=\det(\mathcal C,V_a,\ell_8),\quad
 D_2=\det(\mathcal C,V_b,\ell_8).
\]
Since \(\mathcal B=pV_a+sV_b\) and
\(\mathcal H=V_a-\tfrac{Q}{pg}\ell_8\), the actual
\(H_1\) determinant multiplied by \(pg\) is
\[
                   g p s D_0-Q(pD_1+sD_2).
\]
For any specified target \(h_0\) subtract
\(h_0pgE_D\) from this expression. Both \(p=\rho_{a,0}+
\rho_{a,1}d\) and \(E_D\) are affine in the true
feed release \(d\) when the other geometry is fixed.
Thus the target is a second original polynomial of
degree at most two in \(d\), over the guarded real geometry,
to join the first original safe quadratic. The formulas
match the nonzero actual target \(H_1\) at the certified
\(E_2\) point.

Write these two polynomials \(A(d)=p_2d^2+p_1d+p_0\)
and \(B(d)=q_2d^2+q_1d+q_0\).
If the actual \(g_1=p_2q_1-q_2p_1\ne0\), the unique
joint possible release is
\[
                     d=(q_2p_0-p_2q_0)/g_1 .
\]
Evaluating the original \(A\) there suffices for both
scalar equations since \(p_2\ne0\) under the original
safe quadratic guards. The other physical, old-rank,
and \(E_D\) guards still apply. In the separate \(g_1=0\)
case, \(p_2q_0-q_2p_0\ne0\) excludes a common root;
otherwise the two quadratics are proportional and the
safe equation remains. Neither boundary is discarded
by this formulation. This reduction avoids imposing
a particular sign of the first radical during a real
search; it is not a nonexistence claim.

## Replay

Python 3, SymPy and python-flint. For out-of-tree
replay set RK_RESEARCH_DIR to the canonical
ai-generated/research directory with the pinned chain
packet and its dependencies.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B local_h1.py | cmp - local_h1.log
    python3 -B original.py | cmp - original.log
