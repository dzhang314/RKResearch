# Thirteen real forward rows with seven evaluations and zero safe seventh defect

This is an exact **forward bank**, not a complete order-twelve
method. It gives a 13-forward/6-raw allocation with a different
actual grade budget. In particular the decoder stays degree six,
has two independent true onset-seven contrast reads, and has
**identically zero** source on all safe size-seven trees. Its
first safe discrepancy is in size eight. No stage bound changes.

## 1. Exact e and literal row identities

Start with the rational [F12 six-evaluation forward head](../erk12-f12-six-eval-seventh-release).
Its decoder \(D_{12}\) is degree six and is true on every
original rooted input through size six. Its six evaluation clocks
are \(0,2/5,1/5,8/15,3/10,h=1/2\); \(0,h\) are actual
primitive contacts. Let \(K_6\) be their monic nodal polynomial.
The exact primitive is
\[
 \int_0^e K_6
  =\frac{e^2}{630000}
     (90000e^5-203000e^4+183540e^3-83895e^2+19768e-2016).
\]
The quintic has exactly one real root, simple, in
\((0.65277,0.65278)\); the checker isolates it over the rationals
and proves that it is not a root of \(K_6\) by an exact gcd.
Use that exact real root \(e\). Append the literal thirteenth
row \(A_{13}=I_eD_{12}\) and define, with zero padding,
\[
 q_{13}=e_{13}^{\mathsf T}-\operatorname{ev}_eD_{12},
 \qquad D_{13}=D_{12}+\frac{K_6}{K_6(e)}q_{13}.
\]
The new incoming row is true on all original size-six
inputs, so it evaluates every original rooted derivative
through size seven. \(q_{13}\) is therefore zero through
size six and the new degree-six decoder is still dense
through six. All seven evaluation identities are literal
on arbitrary inputs. The primitive identities at \(0,e\)
are also literal since \(I_e K_6=0\). The former truthful
\(h\) acquires exactly
\[
          I_hD_{13}-A_h = [I_hK_6/K_6(e)]q_{13},
\]
with strictly nonzero multiplier. Thus \(h\) remains
quiet to the lower two size-six contrasts but is not
a truthful primitive on arbitrary input. The four
older bad sites retain their genuine lower responses
and pick up the specified \(q_{13}\) column. These are
all literal physical row equations, not putative folds.

## 2. The changed grade budget is actual

A safe tree has all immediate children of size at most
five. The older safe size-seven sources fill
\(K_6\mathcal P_0\). On every such actual input their
true size-seven read at \(e\) is exact; the new correction
is exactly its whole old degree-six source. Hence the
new decoder is true on all safe size-seven inputs.
This is **not** dense through seven: a size-seven unary
tree with a size-six child can still see either true
older contrast. Their genuine old bad-site response
and actual size-six rank give augmented eligible
rank two at size seven (eligible allows children of
size six). There is no nonzero safe column at this
first eligible grade.

The earlier F12 safe-seventh \(q_{12}\) null read is
independent of the actual coefficient of \(K_6\) in
the older safe source. On such profiles \(q_{13}\)
is that coefficient times \(K_6(e)\ne0\).
Thus the two true newest sixth-annihilating covectors
have rank two on safe size seven. The first thirteen
cumulative physical ranks through sizes five, six,
seven are \(8,11,13\).

For the safe size-eight inputs, the new stage again
gives the exact derivative value at \(e\), since every
child has size at most five. Their old sources fill
\(K_6\mathcal P_1\); projecting by their evaluation at
\(e\) modulo \(K_6\) gives exactly \(K_7\mathcal P_0\),
where \(K_7=(X-e)K_6\). This is physically rank one.
An actual leaf attached to a safe root adds one scalar
power, up to the correction
\(XD_{13}\Phi-D_{13}C_F\Phi\). The latter has degree at
most seven and vanishes at every one of the seven
literal evaluation sites, so belongs to the already
paid safe size-eight span. Thus the genuine safe
cumulative span through subsequent size \(n\ge8\)
is \(K_7\mathcal P_{n-8}\), a one-grade delay from the
six-evaluation head.

Two original recursions separately verify all 37
through-six dense inputs, 85 physical through-seven
profiles, 28 safe-seventh null discrepancies, 47 safe
size-eight sources and the two independent seventh
reads. The actual cumulative **eligible** polynomial
ranks through sizes seven and eight are \(2,5\).
There is no appended raw block or ordinary order claim.

## Replay

Use Python 3, SymPy and python-flint, with RK_RESEARCH_DIR
for out-of-tree runs. Exact root isolation and polynomial
identities define the real rows and establish the claimed
equalities. Outward nonzero minors certify the equalities'
actual ranks.

    sha256sum -c MANIFEST.sha256
    python3 -B build.py | cmp - build.log
    python3 -B profiles.py | cmp - profiles.log
