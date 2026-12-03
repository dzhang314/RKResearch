# Scalar quadrature support at order one less than the prime characteristic

Let (q) be an odd prime and consider a Runge–Kutta tableau
over (mathbb F_q) satisfying the ordinary scalar order conditions
through order (q-1). For each (xinmathbb F_q), let (B(x)) be
the sum of output weights of the stages with abscissa (x). Put
[
   L_q(X)coloneqq sum_{k=1}^{q-1} X^k/k. 	ag{1}
]
The scalar conditions are equivalent to
[
   B(x)=1+L_q(x)+aqquad (xinmathbb F_q) 	ag{2}
]
for some constant (a). In particular the minimum number of nonzero
pooled weights, among scalar quadratures alone, is (q) minus the
maximum fibre size of (L_q). If (B(alpha)=0) at a prescribed
site, the nonzero pooled support consists exactly of the complement
of the fibre containing (alpha).

**Proof.** For any polynomial (P) of degree at most (q-2), the
finite-field interpolation identity is
[
 P(X)=sum_{xinmathbb F_q} P(x)
       igl(1-(X-x)^{q-1}+X^{q-1}igr).
]
Indeed (1-(X-x)^{q-1}) is the usual degree-((q-1)) cardinal.
The added top-power terms cancel since (sum_x P(x)=0) in the
field. Each modified cardinal separately has degree at most (q-2).
The scalar moment functional (X^jmapsto 1/(j+1)) sends that cardinal
to (1+L_q(x)): reduce (inom{q-1}{j}) to ((-1)^j) and
substitute (k=q-1-j) in the sum. Thus (2) with (a=0) is a
solution. Uniform shifts also solve the conditions, since all
monomial sums through degree (q-2) vanish. The moment matrix
has rank (q-1) by Vandermonde interpolation, so the uniform
shifts exhaust its kernel.

**Example.** Over (mathbb F_{13}), the values of (1+L_{13}(x))
in order of the integer representatives are
[
 (1,1,8,9,1,7,5,4,5,7,1,9,8).
]
The site (1/2=7) is alone in its fibre. Any order-twelve tableau
whose pooled weight at that site vanishes must have nonzero pooled
weights at all twelve other sites. In particular a construction
over this field with at most eleven scalar sites, none at (1/2),
cannot meet even the ordinary scalar conditions. This does not
exclude a tableau whose scalar support includes (1/2) or prove
that any of the scalar quadratures satisfy the other rooted-tree
conditions. The unrestricted scalar-support floors for order
twelve over (mathbb F_{13}) and order sixteen over
(mathbb F_{17}) are respectively 9 and 13.

Replay: `python3 -B check.py | diff -u expected.txt -`
