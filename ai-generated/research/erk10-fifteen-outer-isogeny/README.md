# The cubic-discriminant quotient of the split outer ERK10 curve

This is an exact projection for the regular non-origin 15-stage
chart, and an exclusion of two sections coupled to one previously
specified boundary cancellation. It is **not** either a rational
tableau or an unrestricted width-15 lower bound.

## Three host choices, one quotient coordinate

Over a characteristic-zero field, take the monic cubic
\(U_*(X)=X^3+u_2X^2+u_1X+u_0\) and direction
\(W(X)=w_2X^2+w_1X+w_0\) from the
[non-origin outer pencil](../erk10-fifteen-nonorigin-inverse/README.md).
Put \(U_\lambda=U_*+\lambda W\). Require \(w_2\ne0\), distinct
roots of \(W\), \(\gcd(U_*,W)=1\), and smooth quartics below.
At an ordinary host \(R\) with \(W(R)\ne0\), put
\(\lambda=-U_*(R)/W(R)\). Synthetic division gives
\[
 W(R)U_\lambda(X)=(X-R)\bigl(W(R)X^2+F_1(R)X+F_0(R)\bigr),
\]
where
\[
 \begin{split}
 F_1(R)&=u_2W(R)-w_2U_*(R)+R W(R),\\
 F_0(R)&=u_1W(R)-w_1U_*(R)+R F_1(R).
 \end{split}
\]
Both have degree at most two, with quadratic coefficients
\(w_1,w_0\) respectively. Thus
\[
 \mathscr T(R)=F_1(R)^2-4F_0(R)W(R),\qquad
 \mathscr D(\lambda)=\operatorname{disc}(U_\lambda)
\]
have degree four and leading coefficients
\(d=w_1^2-4w_2w_0\) and \(w_2^2d\) respectively.
On the double covers \(E_R:y_R^2=\mathscr T(R)\) and
\(E_\lambda:y_\lambda^2=\mathscr D(\lambda)\),
\[
   (R,y_R)\longmapsto
   \left(-\frac{U_*(R)}{W(R)},
         U_\lambda'(R)\frac{y_R}{W(R)}\right).
\]
Indeed, if \(g,h\) are the other roots, choose the ordering so
\(y_R/W(R)=g-h\). The second coordinate is the oriented
Vandermonde \((R-g)(R-h)(g-h)\). Its square is the cubic
discriminant. For a geometric generic point on \(E_\lambda\)
the three preimages correspond exactly to the three even cyclic
choices of the host \(R\), each with unique orientation of
the remaining two roots. Thus the map has degree three.

The rational formula extends to a morphism between the smooth
projective models (a rational map from a nonsingular curve to
a projective curve extends across its discrete valuation rings).
Its infinity behavior is explicit. With \(q^2=d\), at the two
\(R\)-infinities respectively,
\[
 \lambda\sim-\frac R{w_2},\qquad
 U_\lambda'(R)\sim R^2,\qquad
 \frac{y_\lambda}{\lambda^2}\longrightarrow\pm w_2q
      \quad\text{from } y_R/R^2\longrightarrow\pm q.
\]
At either simple root \(r\) of \(W\), the two points of \(E_R\)
have \(y_R(r)=\pm w_2U_*(r)\), nonzero by coprimality.
Both have a simple pole of \(\lambda\), and their respective
limits are
\[
 \frac{y_\lambda}{\lambda^2}
   \longrightarrow -\frac{W'(r)y_R(r)}{U_*(r)}
   \in\{w_2q,-w_2q\}.
\]
Exactly one point over each root goes to each infinity.
There are no other poles; this also gives three distinct
preimages of each infinity including the one at \(R=\infty\).

Choose corresponding plus infinities as origins. The based
degree-three morphism is an elliptic curve homomorphism
(the standard rigidity property for morphisms of elliptic
curves). The opposite infinity maps to the opposite
infinity, so their \(m\)-fold group points have exactly the
same projected \(\lambda_m\). For rational computation it is
convenient to use the reciprocal quartics normalized to
leading-square one: replace \(y_R\) by \(y_R/q\) and
\(y_\lambda\) by \(y_\lambda/(w_2q)\). The corresponding
twisted map is defined over the base field without introducing
\(q\). Split \(W\), equivalently a nonzero square \(d\), is
still required to convert these rational \(R\)-section group
points to an actual rational ordered outer triple. Smoothness
and coprimality are ordinary guards, not consequences of the
formal division. For example, both quartics are squarefree and
\(U_*,W\) coprime at \(c=1/2,f=2/5\).

## Coupling to inherited boundary cancellation

The [boundary-cancelled host](../erk10-fifteen-outer-sections/README.md)
\(R_\star(c,f)\) is obtained from the vanished constant
coefficient of \(G^\circ\) at
\(\tau_\star=c^2/(2(c\rho_0-2))\). Define
\(\lambda_\star=-U_*(R_\star)/W(R_\star)\) only where its
ordinary pivots exist. Given an ordinary distinct-root section,
that special host equals one of its three *possible* hosts if
and only if \(\lambda_m=\lambda_\star\): plugging \(R_\star\)
into \(U_{\lambda_m}\) gives exactly this equation. Thus an
intersection failure excludes the other two chronological
host choices, not just one.

At \(c=1/2\), the exact cleared intersection numerators for
\(m=2\) (first chord from the reciprocal infinity) and \(m=3\)
have degrees 22 and 46. Independent elliptic computations on
both reciprocal models give the same rational \(\lambda_m\).
The two integer factorizations and their projective modular
receipts are:

| Section | Factor degrees | Primes making corresponding factor projectively rootless |
|---|---|---|
| \(2\) | \(6,16\) | \(13,19\) |
| \(3\) | \(16,30\) | \(11,29\) |

For a rational root write \(f=a/b\) with coprime integers.
At a listed prime the homogeneous pair is nonzero; finite
ratios are checked by exhaustive evaluation, and \(b=0\) in
the residue is rejected by the leading coefficient. This
proves each factor rootless over \(\mathbb Q\), hence the two
claimed exclusions for any paid \(f\) where the sections and
\(R_\star\) are finite. It does not address higher multiples,
other rational points of the elliptic curve, different
choices of the degree-drop host, or singular boundary fibers.

## Reproduce and native scope

From this directory, using this packet adjacent to the cited
research directories:

    python3 -B quotient-section.py ../erk10-fifteen-split-fixed-q-spectrum ../erk10-fifteen-nonorigin-inverse 1/2 3
    python3 -B emit-lean.py /tmp/ERK10OuterIsogenyScalars.lean
    lean --threads=1 /tmp/ERK10OuterIsogenyScalars.lean
    sha256sum -c sources.sha256

The exact symbolic replay requires SymPy. The two full
integer factorization equalities and four projective finite
residue tests pass Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1
with only standard axioms (see the audit). The curve identity,
group-law interpretation, and scalar/tableau bridge remain
mathematical, not native Lean theorems on HasOrder.
