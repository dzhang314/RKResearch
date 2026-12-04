# An independent short grade-six primitive in the exterior F5 architecture

This is an exact scoped obstruction to **keeping the scored primitive error space rank one at grade six**, not a lower bound on ERK12 and not a no-go for the rank-one grade-five chart. Both of the first two honest receivers are assumed to have nonzero output scores. Use the fixed dense-three head, the exterior rank-one grade-five relations, and distinct actual clocks \(a,b,x\), with \(b,x\notin\{0,1\}\) and \(Q'(a)\ne0\).

Let \(h\) be a short primitive source discrepancy, \(J h(T)=\int_T^1h\). The primitive error at the first honest receiver \(b\) forces its coefficient along the rough extension \(L\) to be \(h(a)-Jh(b)/L_b\). After subtracting exactly that multiple of \(L_x\) at the second honest receiver \(x\), the residual is
\[
 -(x-b)\frac{Q(x)}{Q(b)}h(b)-Jh(x)
 +Jh(b)\frac{Q(x)}{Q(b)}
       \left(1-(x-b)\frac{Q'(b)}{Q(b)}\right).
\]
The crude rough clock has canceled. For \(h=K\) the residual is
\[
 \frac{(x-b)^2(x-1)^2(2bx+b+2x)}{6b^3},
\]
giving \(x=-b/(2(1+b))\) in this layout. For \(h=KT^j,\ j=0,1,2\), it vanishes at that genuine contact. But for \(h=KT^3\) it is
\[
       \frac{b^4(2b+3)^2(3b+2)^2}{384(b+1)^6}\ne0 .
\]
The only possible zeros besides \(b=0\) give \(x=b\) or \(x=1\), both excluded. This calculation is exact for any allowed real \(b\), not only the positive-witness mesh.

The actual original size-six bush already detects the new direction: its compensated old/nominal discrepancy has leading term \(-T^5\) and vanishes at both endpoints, hence is \(-KT^3\) modulo the already rank-one \(KP_2\). Therefore the rough-extension line and this **actual** primitive are independent on the two scored honest sites. At order twelve a true \(5+6\) mixed inner product with this direction has to be paid. It cannot be suppressed by replacing the whole size-six error space with the grade-five line. The companion SymPy replay checks the identities and the collided roots.