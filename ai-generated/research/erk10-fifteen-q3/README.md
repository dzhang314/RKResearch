# Exact fifteen-stage ERK of order ten over the 3-adic numbers

This packet gives a strictly explicit \(15\)-stage tableau of
**exact order ten over \(\mathbb Q_3\)**. The coefficient field
of this particular tableau has degree \(12\) over \(\mathbb Q\).
The result is an upper bound, not an order-ten minimum. It
does not supply a rational tableau or a tableau over
\(\mathbb Z_3\).

The chart comes from the asymmetric [moving origin-root construction](../erk10-fifteen-moving-outer/README.md)
and does not use the [fixed-\(q\) degree-ten 29-adic scalar specialization](../erk10-fifteen-fixedq-29adic/README.md).
The selected outer and inner rational ordinates are
\[
 c=\frac43,\qquad f=\frac9{13},\qquad
 d=-1,\qquad e=-\frac{21}{859}.
\]
The two anchors are not both units with their \(1\)-gaps in
\(\mathbb Z[1/210]\), so the earlier anchored-unit obstruction
does not apply. Neither tail reflection is required.

## Exact literal and its chosen Q3 image

[The literal JSON](literal-q3.json) stores every coefficient of
the row matrix \(A\), weight vector \(\mathbf b\) and clock
vector \(\mathbf c\) in ascending coordinates of the three
monic quotient generators \(R,g,a\). Its degree dimensions are
\(3,2,2\); the padded entries in every coefficient coordinate
are exact rationals represented by strings, not decimal approximations.

The first monic relation is the unique outer cubic from the
actual moment matrix. After \(3\)-adic primitive normalization,
its finite projective roots at \(0,2\) and its root at infinity
are all simple modulo \(3\). Choose \(R\) from the finite root
at \(0\), \(g\) from the finite root at \(2\), and \(h\) from the
reciprocal root at infinity. All lift by simple-root Hensel.
The second relation is exactly the monic quotient by \(Y-R\),
so this chosen \(g\) is a root of that literal relation. It
satisfies \((v_3,\text{unit mod }3)=(0,2)\); the other two
signatures are \(R:(1,2)\) and \(h:(-1,2)\).

The last relation is the actual head quadratic for \(a,b\).
At the above \(R,g\), its discriminant is a \(3\)-adic unit
with residue \(1\); the direct literal coefficient ball check
has precision \(70\). Choose the square root with residue
\(1\), giving \(a\bmod3=2\) and \(b\bmod3=1\). Evaluation at
these roots defines a unital homomorphism from the entire
literal coefficient algebra into \(\mathbb Q_3\).
The [embedding replay](embedding-q3.py) uses the literal
monic relations, not the construction search, for this
argument. Ball precision \(m\) means that the exact value lies
within the center plus \(3^m\mathbb Z_3\). The additions,
products and inverse rules in the replay propagate this
inclusion directly.

The construction replay independently builds the raw
coefficients, verifies all physical chronology and retained
guards, and checks the complete eight-column reverse
word system and nonlinear pairings exactly in the same
rational quotient algebra. The following rooted verification
does not require the constructive argument as a premise.

## Independent all-tree verification and exactness

An independent verifier integralizes the monic tower by
scaling each of its three generators. The common matrix and
weight scale \(D\) then has \(1892\) decimal digits.
The scaled integer multiplication table is built from the
monic relations, not from their \(3\)-adic approximations.
The verifier checks the actual strict lower triangle, every
row-sum clock, and all ordinary rooted order equalities:
\[
 \gamma(t)\,\mathbf b_{\rm num}^{\mathsf T}
              \mathbf{\Phi}_t(A_{\rm num})
        =D^{|t|}\cdot1,\qquad |t|\le10 .
\]
The arithmetic is carried out in the integral coefficient
basis, checking every coordinate of the right-hand side.
The rooted counts are \(1,1,2,4,9,20,48,115,286,719\),
giving **all 1,205** ordinary rooted equations.
The integer input and exact GMP replay are independent of
the literal construction and use no floating point. The C++ replay streams
order-ten profiles rather than retaining them, since none is used as a
child of another tested order-ten tree.

The eleventh-order bush discrepancy is exactly the
dedicated literal entry. The checker proves it is a unit
in the rational algebra by finding a nonzero determinant
modulo \(103\) of multiplication by its cleared numerator.
Independently the chosen \(\mathbb Q_3\) homomorphism gives
the actual bush discrepancy valuation \(-4\), and its unit
after scaling by \(3^4\) has residue \(2\bmod3\) at certified
precision \(66\). Thus the order-eleven failure cannot
disappear under the chosen homomorphism. The order equations
and explicitness transfer polynomially, so the method is
exactly order ten over \(\mathbb Q_3\). It also transfers to
any nonzero commutative \(\mathbb Q_3\)-algebra.

## Why the literal field degree is twelve

The cubic for \(R\) is irreducible modulo \(7\) and has
nonsquare discriminant \(D_U\) over \(\mathbb Q\). Adjoining
\(g\) to \(\mathbb Q(R)\) therefore gives the degree-six
splitting field of that cubic. The head discriminant
\(H\) belongs to \(\mathbb Q(R)\). In a quadratic extension
by \(\sqrt{D_U}\), an element of the base field can be a
square only if it or its quotient by \(D_U\) was already a
square in the base. The corresponding two norms
\(\operatorname{Norm}(H)\) and
\(\operatorname{Norm}(H)/D_U^3\) are both nonsquares,
as independently witnessed modulo \(17\).
Thus the head quadratic doubles the field degree to \(12\),
rather than merely having an algebra of rank \(12\).
The actual row sums at stages \(5,7,14\) recover, respectively,
\(1-R,1-g,1-a\), so all three generators are present in the
tableau's own coefficient field. This particular tableau is
not rational.

## Reproduce

From this directory:

    g++ -O3 -std=c++17 verify-q3.cpp -lgmpxx -lgmp -o /tmp/rk-q3-verify
    python3 -B emit-integer-q3.py literal-q3.json | /tmp/rk-q3-verify | diff -u gmp-exact.txt -
    python3 -B embedding-q3.py literal-q3.json | diff -u embedding-exact.txt -
    python3 -B degree-q3.py literal-q3.json | diff -u degree-exact.txt -
    sha256sum -c sources.sha256

There is also a standalone, slower Python integer checker:

    python3 -B verify-q3.py literal-q3.json

To regenerate the literal from the chart, rather than
trust its bytes, use:

    python3 -B exact-q3.py ../erk10-fifteen-moving-outer \
      ../erk10-fifteen-split-fixed-q-spectrum --emit /tmp/literal-q3.json

The builder uses SymPy only for the rational outer moment
coefficients and then exact rational tower arithmetic.
The direct degree check also uses SymPy. None of the
exact rooted or \(3\)-adic embedding checks uses approximate
floating-point computations. This packet is a mathematical
and exact arithmetic certificate, not yet a native Lean
\(\mathbb Q_3\) order endpoint.
