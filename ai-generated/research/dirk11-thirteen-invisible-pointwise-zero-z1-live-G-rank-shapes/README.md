# Live-G fourth: exclude repeated driver root and constant Ψ

**Results.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 chart with the fourth
proper reverse weight first live in V and live in G, the
monic driver parameter cannot be p=−2 or p=−3/4. These
are respectively the repeated root of P/X (equivalently a
zero P at fourth, or loss of the marked top coefficient
of XB−C described below), and constant Ψ in the genuine
N²V identity. Both attach to full chronological exclusions,
with no restriction on the slope of B or the ghost shapes.
No unrestricted stage bound changes.

## 1. Sharp exceptional shapes from actual universal coefficients

Use the [universal live-G ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#1-actual-rank-safe-proportionality-independent-of-head-geometry)
with normalized fourth 1, actual affine B with slope ℓ,
and true Ψ,Ξ. The monic P=X(X²+pX+u) has
u=p²/(p+6), with p,p+6,2p+3 live, and
λ=1/4−ℓ live. The quadratic P/X has discriminant
(p²−4u)=p²(p+2)/(p+6). Thus it has a repeated
root exactly when p=−2. In the same field,
P(1)=(2p+3)(p+2)/(p+6), so this is also the
unique actual fourth driver-clock contact.

Let R₂ be the degree-two coefficient of XB−C.
The actual C=ΨB+Ξ gives
\[
 R_2=\frac{12(p+2)\ell+p}{10(2p+3)},\qquad
 R_2-\frac15=\frac{3(p+2)(4\ell-1)}{10(2p+3)} .
\]
Hence this potential lost top coefficient is exactly
the p=−2 case; no gauge can pass through λ=0.
Independently the slope of Ψ is
(4p+3)/(5(2p+3)), so it is constant exactly
when p=−3/4. This is a genuine shape distinction
in the actual N²V=Ψ NV+Ξ V read, not an alternative
normalization of the actual weights.

## 2. Exact D24 specialization and true chronological arithmetic

Use the true generic cubic relation for the old proper
clock hull S=X³+s₂X²+s₁X+s₀:
\[
 2p^3-3p^2s_2+(p^2+6p)s_1-(p^2+9p+18)s_0=0.
\]
After specifying either p it is a linear condition
on S's coefficients. The case p=−2 simply gives
4+3s₂+2s₁+s₀=0. At unscaled fourth clock z and
normalized final proper number a, use the exact
complement polynomial H_z from the
[ordinary Jacobi projection](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#2-exact-ordinary-d24-in-the-full-c10-slice).
The old S is its quotient by (X−a) and live leader.
Perform the polynomial division before assuming
H_z(a)=0. The latter equation plus the indicated
old linear condition have resultant degree 56,
factoring z¹⁶ J₄(z)⁴ times an irreducible D24
for **each** p. Remove only z,J₄(z) whose actual
nonvanishing is known. The exact pseudo-division
chain checks all removed contents coprime to D24
and the guarded linear recovery of a.

With this actual D24 field use the same genuine
three [live-G fourth chronology tests](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#3-actual-grade-six-pureghost-reads-through-fourth):
four pure samples fix the cubics A,O,T in the
grade-six pure/ghost separation; a first ghost
fixes the actual two coefficients in the marked
errors; two ghosts, or ghost then a, give the
two reduced quadratics; a before first ghost
gives the actual adjacent-fifth quadratic and
degree-four/five first-ghost equations. These
derivations are independent of the C(1)=0
application in that paper. The script here
uses the actual specified p,u and unrestricted
recovered affine B. It checks all actual
polynomial leaders and inverse guards and
terminal norm units in the full monic clock
and auxiliary towers at **103** and **227**,
with no modular trimming or selected
ordinary-role ordering. All three chronologies
are contradictory for both exact specializations.

## 3. Reproduction and scope

Run **python3 check.py --coeff=-2** and
**python3 check.py --coeff=-3/4** with
SymPy and python-flint. Add **--prime 227**
for independent good places throughout
both complete monic towers. The arithmetic
uses nonzero multiplication determinants after
degree-stable specialization, which certifies
the characteristic-zero units; there is no
assumption that a tableau coefficient is
integral at either prime.

`RKCert/ReviewedNative/DIRK11LiveGRankShapes.lean`
checks the cleared discriminant, marked top
coefficient and repeated-root Jacobi coefficient
identities over commutative rings. The
actual rooted and arithmetic proof remains
the separate argument here. This does not
exclude other fixed shape values, generic
nonconstant B and nonconstant Ψ, or any
other DIRK11 chart.
