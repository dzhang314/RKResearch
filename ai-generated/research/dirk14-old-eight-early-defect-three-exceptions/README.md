# All three exceptional old ratios still forbid a true size-four primitive defect

Use the topology of the [old-eight early-defect theorem](../dirk14-old-eight-distinct-early-defect-cap/README.md):
eight actual old rows from the [two-free-copy bank](../dirk13-two-free-copy-eight-bank/README.md),
nonzero scale \(a\), three old copy weights, and any twelve live,
distinct late labels disjoint from those three copies. All late
coefficients and chronology remain arbitrary. At any of the
three excluded safe-rank ratios
\[
              r=-5/3\quad\hbox{or}\quad
              170r^2-165r+36=0,
\]
ordinary order fourteen still forces all original primitive
inputs through size four to have scalar late primitives
(equivalently, all late profiles through size five are scalar).
Together with the linked theorem, this forced purity holds at
every regular ratio of the literal old bank.

This is **not** a proof of full impossibility at the three
exceptional ratios: their pure-through-five continuation is a
separate obligation. In particular the full grade-seven rank
used to close the generic ratios is not presumed here.

## Keep the original cubic/contact argument

Write \(X=1-c,\ I(f)=\int_0^1 f,\ B=(X-1)(X-\alpha)(X-\beta)\).
The earlier packet's scalar proof and actual old/new weighted lift
do not use the generic safe-rank guard. Thus if a true size-four
primitive has discrepancy \(\Xi\ne0\), there is exactly one
late zero-defect label \(\xi\), and \(\Xi=T\) on the other eleven
labels for a polynomial \(T\in P_4\) with
\[
 \gcd(T,B(X)(X-\xi))=1,\qquad
 I(T P_9)=\sum_{y\in\{1,\alpha,\beta,\xi\}}w_y T(y)\,P_9(y).
\]
The notation in the last equality means testing every polynomial
in \(P_9\). This is the actual square/cubic readback of the same
input, not a synthetic weighted defect. The scalar descendants
through size three are pure. In particular the eight actual
zero-residual inputs \(1,c,\ldots,c^5,h,ch\) still cancel the
old-tap correction in the true \(D_1,D_2\) lifts. Hence
\(D_1\perp Z_{12}\), \(D_2\perp Z_{11}\) here too.
If \(Z_{11}\) has full late rank, the two pointwise zero defects
force the last nonzero-clock diagonal to be both \(X/2\) and \(X/3\),
as in the earlier proof.

## The quadratic exceptional ratios: one later always-pure grade suffices

At a root of \(170r^2-165r+36\), add one safe grade. The five
true stage profiles
\[
         c^2 A(c^2),\quad c^6,\quad c^3 A(c^2),
           \quad c^7,\quad c^4 A(c^2)
\]
all have maximum input-child size at most three.
In normalized old scale, their decoder residual determinant on
coefficients \(c^3,\ldots,c^7\) reduces to
\[
                   \frac{400690r-285035}{53305344}
                   \pmod {170r^2-165r+36}.
\]
The replay verifies all quotient denominators and the unit
numerator. They span \(BP_4\) inside the **actual** \(Z_8\);
the added profiles are original size eight and are not counted
in \(Z_7\). Bushes at the next three sizes give \(BP_7\subset
Z_{11}\). The true size-five unary residual \(\Xi\) and up to
six actual clock leaves give \(\Xi P_6\subset Z_{11}\) by the
three-copy decoded correction of degree at most ten. Coprimality
and the exact eleven-site cofactor argument now give full rank
just as before. Both exceptional roots therefore force purity.

## The ratio \(-5/3\): an extra old evaluation and an exact Jacobi gate

At \(r=-5/3\), the old row \(c=-a\) has true \(h=0\), and its
actual decoder evaluation is that coordinate on **every** old
vector, not just low bushes. The exact rational replay checks
both identities on the literal old matrix and decoder. This
is an extra evaluation, not a new weighted old copy. Write
\(\gamma=1+a\) and \(B_4=B(X)(X-\gamma)\).
The always-pure three-input residuals
\(c^2 A(c^2),c^6,c^3 A(c^2)\) span \(B_4P_2\) in \(Z_7\):
they all vanish at the extra evaluation, and their normalized
minor in coefficients \(c^3,c^4,c^5\) is \(5/1501632\).
Subsequent pure bushes add the remaining leading terms, giving
\(B_4P_6\subset Z_{11}\). Also \(\Xi P_6\subset Z_{11}\),
because the padded decoder correction now vanishes at all
four exact evaluation sites and has degree at most ten.
This assertion holds even if one late label happens to equal
the extra old evaluation \(\gamma\).

Suppose first that \(\gamma\ne\xi,\ T(\gamma)\ne0\).
If no late label equals \(\gamma\), an annihilator of
\(B_4P_6\) has the form \(Q_4(X_i)/(B_4(X_i)L'(X_i))\)
with \(Q_4\in P_4\), for the twelve-site hull \(L\).
If it also kills \(\Xi P_6\), its product with \(T\) has
the cofactor \(S_3\in P_3\) on the eleven sites of
\(K=L/(X-\xi)\). Hence \(Q_4T=B_4(X-\xi)S_3\) on
these eleven sites, and identically by degree at most eight.
The coprime degree-five factor divides \(Q_4\), so the
annihilator is zero.

If instead \(\gamma\) is one of the eleven active \(K\) sites,
remove its zero row from the \(B_4\) test only. On the other
eleven sites use the hull \(L/(X-\gamma)\); the factor
\(X-\gamma\) in \(B_4\) cancels the derivative quotient.
The annihilator there is \(Q_3(X_i)/(B(X_i)L'(X_i))\).
Comparing with the same \(S_3\) on the ten other \(K\) sites
now gives \(Q_3 T=B(X-\xi)S_3\) identically (degree at most
seven). Thus \(Q_3=S_3=0\), and the active entry at \(\gamma\)
is zero by \(T(\gamma)\ne0\). This again is full rank.
There is no division by \(X_i-\gamma\) at an overlapping site.

Consequently an early defect that avoids full rank must have
\(\xi=\gamma\) or \(T(\gamma)=0\). In either case \(\gamma\) is
an extra root of
\[
             \Pi=(X-\alpha)(X-\beta)(X-\xi)T .
\]
In fact \(\Pi\in\operatorname{span}(J_6,J_7)\), for monic
shifted Jacobi \(J_n=P_n^{(1,0)}(2X-1)\) made monic:
test the last signed scalar identity above with
\(B(X)(X-\xi)P_5\), of degree at most nine, to get
\(I((1-X)\Pi P_5)=0\). The degree of \(\Pi\) is at most
seven and it is nonzero, so those are exactly the two
available orthogonal polynomial degrees.

But with
\(\alpha=1-a,\ \beta=1+5a/3,\ \gamma=1+a\), there is no
nonzero member of this pencil vanishing at all three for
\(a\ne0\). Necessary conditions are
\[
 \begin{split}
 F(a)&=J_6(\alpha)J_7(\beta)-J_7(\alpha)J_6(\beta)=0,\\
 G(a)&=J_6(\alpha)J_7(\gamma)-J_7(\alpha)J_6(\gamma)=0 .
 \end{split}
\]
Their exact monic polynomial gcd over \(\mathbb Q[a]\)
is \(a\), as checked from the two degree-thirteen polynomials.
No Jacobi value is divided by, and no restriction on the
sign of the old scale or the locations of the late sites
is needed. Thus this last early-defect alternative is
impossible as well.

## Replay

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The symbolic receipt reads the literal old eight-row JSON
and checks the normalized rank, exact extra evaluation,
and the Jacobi pair gcd. The linked earlier proof supplies
the common original scalar/weighted-lift argument; no
native Lean claim or general lower bound is made.
