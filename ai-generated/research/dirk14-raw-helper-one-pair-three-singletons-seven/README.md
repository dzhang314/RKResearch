# An actual seven-row two-numerator prefix with three singletons before the helper

This is a new positive **literal seven-row reverse prefix**
in the [one-pair two-numerator
frame](../dirk14-raw-helper-one-pair-two-numerators-six/README.md).
It moves the helper past a third true singleton and
still puts it before the actual trap return. The
[previous two-singleton continuation
cap](../dirk14-raw-helper-one-pair-two-numerators-seventh-cap/README.md)
does not apply to this chronology. No completed signed
scalar rule, eighth row or ordinary order is asserted.

## Exact real scalar shape, not a fitted transfer

In clock units \(X=\eta Y,\ \eta=1/4\), use the physical
reverse chronology
\[
         0,\ 1,\ r,\ u,\ v,\ w,\ 1,\qquad
 r=1/3,\quad u,v=(11\mp\sqrt{61})/30,\quad w=3/4.
\]
These are separated: \(7<\sqrt{61}<8\) gives three
disjoint strict brackets for \(u,r,v\), all different
from \(0,w,1\). Both real embeddings of the exact
quadratic field work, so the two conjugate singletons
can appear in either order.

Let \(F=Y(Y-1)(3Y-1)(15Y^2-11Y+1)/45\) be the actual
monic hull of the live numerical donors, and set
\[
 p_0=Y(30Y^3-36Y^2+12Y-1),\quad
 S=(2-Y)/10,\quad Q=(5Y^2-6Y+2)/150 .
\]
The exact zero-constant primitives satisfy
\[
 Jp_0=Sp_0+9F,\qquad
 J^2p_0=\tfrac1{15}Jp_0+\tfrac1{30}Y(Y-1)p_0,\qquad
 Q=\tfrac1{15}S+\tfrac1{30}Y(Y-1).
\]
Thus the genuine proper values of \(Jp_0/p_0\) and
\(J^2p_0/p_0\) are affine and quadratic respectively.
All four \(p_0\) values are strictly nonzero.
For the degree-four deletion \(M=F/(Y-1)\),
the actual \(JM/p_0\) on \(r,u,v\) is affine, checked
by exact interpolation at the literal algebraic clocks.
The actual \(JF/p_0\) ratios on all four proper sites
are quadratic, also checked independently.

Take \(\phi=1+Y\), normalize \(p=\kappa p_0\)
so \(h_r=r^3/[36(r-1)]\), and set the genuine
weighted proper heights
\[
             h_y=p(y)\phi(y)/(y-w).
\]
At the trap the effective pooled value is \(h_1\),
and its second physical row has individual height
\(2h_1\); the first height remains zero.
The first adjusted third ratio is \(3(r-1)(r-2)\),
and the original \(P_2+g\) second-proper solve gives
\[
       \ell_u=6(1-r)(1-u)-u^3(2r-u)/(12 h_u).
\]
Fit the affine numerator \(L_n\) through their actual
products with \(\phi\). The normalized ratios differ,
so \(\phi,L_n\) are independent. In actual raw variables
\(J_3=D_3/\eta^4-3G/2\) has value \(H L_n/\phi\)
at all seven coordinates.

## Actual scalar and marked chronological solves

The degree-four scalar numerator for \(M\) is exactly
\[
              6M(1)\phi-(Y-w)\,(JM/p)_{\rm aff}.
\]
Before the trap returns \(bM\) selects only the
first trap, so its actual normalized action is
\(6M(1)H\) at each singleton and at the genuine helper.
The formula follows from this original scalar
comparison and the verified affine deletion.
The degree-five scalar numerator for \(F\) is
\(-(Y-w)(JF/p)_{\rm quad}\), earned by the original
zero hull input and the proper quadratic ratio.
The warped \(Y^4,Y^5\) numerator polynomials are
recovered from these two identities and the actual
\(L_n\). At the returning trap the literal
\(P_4+g\) square distinguishes the two physical \(g\)
inputs; the whole degree-five hull law is paid by the
same \(F\) comparison using the doubled effective
height. For the helper the true \(P_3+g\) solve on the
five earlier live donors gives its raw scalar outputs;
it never divides by its zero weight.

The paid two-numerator mark is transparent on the
actual donor inputs. The true \(J_3-\ell_w H\), where
\(\ell_w=L_n(w)/\phi(w)\), is zero at the helper
and proportional to the original shadow \(bp\)
elsewhere up to the actual local \(G\) trap correction.
After subtracting the real scalar and trap terms, its
two primitive ratios are \(Jp/p=S\) and
\(J((Y-w)p)/p=(Y-w)S-Q\), as verified above.
The original shifted \(H\) input has weighted scalar
representative **\(\phi p\)**, of degree five,
up to its true trap correction, and is zero on the
helper. Hence \(J(\phi p)/p\) is quadratic by the
same two primitive identities. The unshifted original
\(H\) numerator is fixed from \(r,u,v\); its actual
helper self and outgoing raw tap into the return pay
the independent \(H\) comparison at their own
physical rows. Both entries are strictly nonzero.
Neither adjusts the already paid shadow or shifted
helper-zero input.

The stdlib replay uses exact rational pairs for
\(\mathbb Q(\sqrt{61})\), with checked nonzero norms
in all divisions, and sample signed physical weights
\(1,-2,3,-4,5,0,-2\). It verifies the literal raw
lower triangle, the equal **nonzero** trap weights
and opposite raw \(G\), the genuine \(G\)-to-\(H\)
and adjusted \(D_3\) bindings, all 42 original
\(D_0,\ldots,D_5\) outputs, and all 28 direct and
shifted actual \(H,J_3\) comparisons. The weights
here are a local test datum, not the weights of a
claimed quadrature. No further chronological or
rooted conditions are counted.

Requires Python 3 only; no source imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
