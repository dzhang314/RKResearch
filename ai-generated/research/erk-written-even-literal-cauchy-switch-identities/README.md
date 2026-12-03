# Cauchy formulas for the fixed even-order forward switches

These are characteristic-zero scalar lemmas for the fixed model
in the [arbitrary-length literal forward exit](../erk-written-even-literal-arbitrary-head-forward-exit/README.md).
They replace the real-sign comparison in the two full-support
switches and give a short alternative polynomial proof of the
one-free \(P_0,P_1\) steps. They do not assert a new tableau
exclusion or give order conditions on virtual nodes.

Let \(D\) be a monic degree-\(n\) normalized shifted Legendre
derivative, \(n\ge5\); its actual scalar normalization may
always be changed to monic. Work in a characteristic-zero field
splitting it into distinct simple roots \(S\), all avoiding
\(0,1\). The Jacobi equation and its two top coefficient ratios are
\[
 X(1-X)D''+(2-4X)D'+n(n+3)D=0,\quad
 \frac{d_{n-1}}{d_n}=-\frac n2,\quad
 \frac{d_{n-2}}{d_{n-1}}=-\frac{n(n-1)}{4n+2},
 \qquad d_i=[X^i]D .
\]
The ratios follow by comparing the coefficients in the displayed
equation at powers \(n-1,n-2\). In particular all three top
coefficients used below are nonzero. The Jacobi equation at the
endpoints gives \(D'(0)/D(0)=-n(n+3)/2\) and
\(D'(1)/D(1)=n(n+3)/2\). At a model root \(x\), it gives
\(D''(x)/D'(x)=-2/x+2/(1-x)\).

## 1. Consecutive full-support profiles cannot switch

For shift zero a full-support profile from the fixed rigidity lemma
is proportional to \(X^j\), \(1\le j\le n-1\). For shift one it is
proportional to \(X^2D'/(X-1)^d\), with \(0\le d\le k+1\)
for a \(P_k\) flag. A consecutive full \(P_2,P_1\) step has first
clock factor \(X\) or \(X-1\), since the two clocks are distinct.

For order \(0,1\), equality of the two profiles after this first
factor would give \(D'\) proportional on \(S\) to
\(X^{j-1}(X-1)^d\) with \(0\le d\le2\). Its degree is at most
\(n\). Below degree \(n-1\), comparison on \(n\) distinct roots
forces polynomial equality and contradicts the degree. At
degree \(n-1\), it forces polynomial equality but the product
vanishes at one of \(0,1\), whereas \(D'\) vanishes at neither.
Degree \(n\) is possible only at \(j=n-1,d=2\). This time the
difference of the profiles is a constant multiple of \(D\).
The product vanishes at both endpoints, but the two displayed
\(D'/D\) endpoint ratios have opposite nonzero values.
Thus this order is impossible.

For order \(1,0\), after the first factor, the comparison on
\(S\) is between \(D'\) and \(X^{j-2}(X-1)^{d-1}\)
with \(1\le j\le n-1,\ 0\le d\le3\).
When the two exponents are nonnegative the degree is at most
\(n-1\), already handled. Otherwise multiply by the missing
linear factors (nonzero on \(S\)). The top \(X^{n-1}\)
coefficients of the respective remainders modulo \(D\) are
\[
 \begin{array}{c|c}
  XD' & -d_{n-1}\\
  (X-1)D' & d_{n-1}\\
  X(X-1)D' & \dfrac{n+2}{2(2n+1)}\,d_{n-1} .
 \end{array}
\]
For the first two subtract \(nD\). For the third subtract
\((nX-n/2)D\); the next coefficient is
\(-2d_{n-2}+(1-n/2)d_{n-1}\), as stated by the two Jacobi
ratios. None is zero. The comparison product after clearing has
degree at most \(2\) or \(n-3\), either below \(n-1\).
The two remainders therefore cannot coincide on \(n\) nodes.
This proves the switch obstruction without ordering the field.

## 2. The one-free comparison from two Cauchy profiles

Use \(H\) for the inverse integral on model values:
interpolate \(v/X^2\) in degree at most \(n-1\) into \(U_v\),
then \(Hv=(X^2U_v)'\) evaluated on \(S\).
Let \(C_S\) multiply model values by \(X\),
\(\ell(v)=[X^{n-1}]U_v\), and \(u=X^2D'\) on \(S\).
Then \([H,C_S]=I-u\ell\) by interpolation top-slot removal.

For a particular \(\gamma\in S\) let \(e_\gamma\) be its
model coordinate. The doubly anchored interpolant of \(e_\gamma\)
is \(X^2D/((X-\gamma)\gamma^2D'(\gamma))\).
Denote its derivative by \(p\). The doubly anchored interpolant
of the values \(He_\gamma\) is
\(p+2XD/(\gamma^3D'(\gamma))\): its slope at 0 cancels and
its sampled values are unchanged. Taking its highest slot,
and differentiating and dividing by \(p\) off \(\gamma\), yields
\[
 \ell(He_\gamma)=\frac{2}{\gamma^3D'(\gamma)},\qquad
 \frac{H^2e_\gamma}{He_\gamma}
   =\frac2{1-X}-\frac2{X-\gamma}+\frac2\gamma,\qquad
 \frac{u}{He_\gamma}=\gamma^2D'(\gamma)(X-\gamma).
\]
The off-\(\gamma\) divisions are legitimate because all model
roots are simple and nonzero. In the differentiated ratio the
correction contributes \(2/\gamma-2/X\), canceling the
\(2/X\) from the Jacobi logarithmic derivative of \(p\).

Suppose a one-free room \(zP_k+Ke_\gamma\), with \(z\) nonzero
off \(\gamma\), \(k=0,1\), is invariant under \(H(C_S-a)\) for
\(a\ne\gamma\). Applying it to \(e_\gamma\) puts \(He_\gamma\)
in the room. Thus on the other models \(He_\gamma/z=L(X)\)
for a nonzero polynomial \(L\in P_k\).
Applying invariance again to \(He_\gamma\), use the commutator
and the three displayed formulas. Its ratio to \(z\) would be
in \(P_k\), but the exact ratio off \(\gamma\) is
\[
 L(X)\left(\frac{2(X-a)}{1-X}-\frac{2(X-a)}{X-\gamma}
                         +3-\frac{2a}{\gamma}\right).
\]
The two highest affine terms from the constant \(2/\gamma\)
and the top-slot correction have canceled. Clearing the two
denominators gives degree at most \(k+2\le3\) on at least
\(n-1\ge4\) nodes, so it is a polynomial identity.
At the two poles it requires
\((1-a)L(1)=(\gamma-a)L(\gamma)=0\).
Since \(a\ne\gamma\), \(L(\gamma)=0\). This is impossible
for \(k=0\); for \(k=1\) it requires \(L\propto X-\gamma\)
and therefore \(a=1\).

For this last option, set \(z(\gamma)=0\) by the available
free axis and rescale so that
\(z=X^2D'/(X-\gamma)^2\) on the other nodes. Write
\(\widehat D=D/(X-\gamma)\) and
\(s=\widehat D'(\gamma)/\widehat D(\gamma)\), well defined by
simplicity. The degree-\((n-1)\) interpolant of \(z/X^2\) is
\[
 U_z=\frac{\widehat D'-s\widehat D}{X-\gamma}+t\,\widehat D,
\]
where \(t\) is the unique coefficient making \(U_z(\gamma)=0\).
The quotient is a polynomial since its numerator vanishes
at \(\gamma\); at other model nodes this is the required
\(\widehat D'/(X-\gamma)\). Its top slot is \(t\).
Therefore the interpolant of the shifted profile divided by
\(X^2\) is
\[
 U_{(C_S-1)z}
   =(X-1)\frac{\widehat D'-s\widehat D}{X-\gamma}
                     +t(\gamma-1)\widehat D .
\]
Differentiate its \(X^2\) multiple and divide the sampled
result by \(z\) off \(\gamma\).
The logarithmic derivative relation
\(\widehat D''/\widehat D'=D''/D'-2/(X-\gamma)\)
there gives exactly
\[
 -1-(X-1)s-\frac{3(X-1)}{X-\gamma}
                   +t(\gamma-1)(X-\gamma).
\]
If affine off \(\gamma\), clearing the last pole would give
a degree-at-most-two polynomial identity from at least four
model values. Its numerator at \(\gamma\) is
\(-3(\gamma-1)\ne0\), impossible.
Thus the one-free invariance fails in both degrees.

The standalone replay checks both Cauchy-top and last-pole
formulas at all reduced model roots for \(q=6,\ldots,10\),
plus the stated top residue coefficients. The proofs above
are polynomial identities and do not require these five
finite cases, only the indicated Jacobi and root hypotheses.
