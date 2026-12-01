# Exact scalar attachment and two paid reverse rows on the regular old root

Use the [certified reversible-quadratic ten-old root](../dirk14-degree-six-reversible-quadratic-old-root/README.md). On **that same real root**, this provides fifteen distinct real scalar sites, individually live signed cardinal weights, all seven true physical top-correction moments, and the first two literal normalized reverse rows of a ten-new construction. The other eight reverse rows are unspecified. In particular no ordinary order-fourteen tableau or width-20 improvement is claimed.

Let $B,Q,C,P$ and the old interpolation correction be those of the predecessor. Take nine fixed new rational clocks
\[
                     x_j=-23/100+(147/1000)j,\qquad 0\le j\le8 ,
\]
and their monic hull $H$. Let $F(U)=\operatorname{rem}(B U C-V_{B U},Q)$, using the predecessor's ordinary polynomial divided difference $V$. It is linear in $U$. With $F(H)=u_0+u_1 X$ and $F(XH)=v_0+v_1 X$, the exact outward guard $|u_1|>10^{-5}$ permits
\[
                  z=v_1/u_1,\quad \tau=v_0-z u_0,\quad
                  L=(X-z)H .
\]
Then the actual affine scalar attachment is $F(L)=\tau$ exactly, not a numerically tiny residue.

The ten new clocks, in physical reverse chronology, are $z,x_0,\ldots,x_8$. Together with the five old sites they are all distinct and separated by more than $.053$, with $z\in(-.389,-.388)$ and every actual scalar site satisfying $|Q|>.011$. For $\Omega=BL$, take the actual weights
\[
       b_i=\frac{\int_0^1\Omega(t)/(t-X_i)\,dt+\tau}{\Omega'(X_i)} .
\]
These pay ordinary scalar degree thirteen by exact cardinal cancellation. The outward arithmetic shows $3\cdot10^{-11}<|b_i|<.33$ at all fifteen sites. The other five old physical rows retain zero weight. Both the old and the late physical correction vectors are literal: use the old $I$ and new $k_i=I(X_i)+B(X_i)P(X_i)/Q(X_i)$, restoring the common old scale $a^7$ on $I,P$. All seven correction moments, and the five $\gamma$ marks, follow from the exact old equations and the exact affine rule, by the predecessor's residue proof. No reverse row condition is inferred from scalar moment containment.

For the true new mark choose its common scale $\lambda$ by matching the actual first self. With $g_i=\lambda Q(X_i)/(M_i+\tau)$ and $x=z$, set
\[
        \lambda=\frac{x^2(M_x+\tau)}{2Q(x)},\qquad
        \mathcal A_{00}=x .
\]
Thus the actual first row has sum $x$ and true first defect $g_x=x^2/2$. All $g$ are individually live. For $y=x_0$ the actual second row (in normalized weighted reverse coordinates) is
\[
          a_0=\frac{y^2/2-g_y}{y-x},\qquad a_1=y-a_0 .
\]
Therefore it too has actual zero constant defect and true first defect $g_y$. These two rows are lower triangular with live diagonals. Their degree-$j$ scalar surplus divided by their actual $g$ (for $2\le j\le5$) and actual $g X^j$ action divided by $g$ (for $0\le j\le3$) give live affine interpolation on their two distinct clocks, of allowed degrees $j-1$ and $j+1$, respectively. The replay evaluates all twenty actual low scalar/marked reads; their equalities follow algebraically from the exact two rows and these interpolants. The $(j=2)$ scalar ratio and $(j=0)$ marked ratio are now fixed affine functions for any later row. Merely continuing the scalar rule does not pay either at a later row.

The scalar defect is strictly $\tau\in(-1.70,-1.69)\cdot10^{-5}$. If a future physical completion retains this same scalar rule and pays full order fourteen, its order-fifteen bush will fail by $15\tau$. This is only a scalar statement at present.

## Replay

With SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B scalar.py | diff -u expected.txt -

This reruns the certified old root and verifies the divisions and strict scalar/row guards in the same outward real box.
