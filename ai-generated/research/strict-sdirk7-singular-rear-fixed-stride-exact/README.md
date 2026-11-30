# Direct exact singular-front subfibres at rear arithmetic strides 1 and 2

For an eight-stage strict SDIRK tableau of ordinary order seven, let
\(z=\gamma^{-1}\), \(u\) and \(v\) be the actual forward and reverse
gaps normalized by \(\gamma\). In the singular-front branch assume
\(\kappa(u)=1+2u-u^2=0\), first output weight zero, and actual
arithmetic rear phase. This independent small check excludes the four
choices front Z/A and \(v\in\{1,2\}\). It does **not** assume any other weight nonzero
beyond the actual rear A premises. Those four cases previously arose
as four joint quartic fibers of the larger singular projection; this
check starts directly from the two literal special strides and does
not compute that projection.

Use the paid scalar contacts \(Q=P=0,\ zL=aT,\ zM=cT\) with actual
middle coordinates \(a,c\). Use the integer \(Q,P\) tape scales
\(5040\cdot36\cdot4\), \(5040^3\cdot36\cdot4^3\), and the common
scale \(q=5040\cdot6\cdot4\) for \(T,L,M\).
Set \(t=qT\). The seven positive-address physical clocks, multiplied
by the same \(t\), are
\[
 [\,t(1+u),\ t(3-u)\text{ or }t(1+2u),\ z(qL),\ z(qM),\
 t(z-1-2v),\ t(z-1-v),\ t(z-1)\,].
\]
No division by \(t\) has been used. The retained nodal sextet discards
the fourth entry of this list (actual physical stage 5). The defined
difference \(r\) is that discarded entry minus the sixth entry for
\(v=1\), and minus the seventh for \(v=2\). Let \(I\) be 420 times the
uniform mean of the six-factor monic nodal polynomial, with horizon
\(zt\). This value is polynomial with integer coefficients.

Each receipt verifies identities in the exact coefficient algebra
\(\mathbb Q[u]/(u^2-2u-1)\):
* \(UQ_{\rm tape}+VP_{\rm tape}=n_1 z^d f\), with \(f\) a quartic,
  \(d=1\) only at \(v=1\) and otherwise zero.
* \(n_2 r=f C\).
* \(D f+E I=n_3\).

All three integers are nonzero. Therefore the actual \(Q=P=0\) and
\(z\ne0\) give \(f=0\), then the paid clock equality \(r=0\). The
sextet nodal polynomial now vanishes on all seven positive-address
physical clocks, including the duplicate. Its degree is six;
the first output weight is zero and the original bush moments
through degree six force \(I=0\). This contravenes \(n_3\ne0\).
Even if \(t=0\), this argument stays valid (the arithmetic itself
rejects that value). It needs no irreducibility, real root isolation,
or unverified divisibility.

With Python 3 and SymPy, from this directory run
`python3 -B singular-fixed-v.py .. singular-fixed-v.json`. `--generate` is optional and regenerates the exact cofactor arrays. Checked symbolic identities only; no native HasOrder endpoint for these four subfibres is claimed by this packet.

