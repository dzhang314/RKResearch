# Strict fifteen-stage ERK of exact order ten over the dyadic field

This is an exact \(15\)-stage explicit Runge–Kutta tableau over
\(\mathbb Q_2\), with exact order ten. It is not a lower bound, a
rational tableau, or a tableau over \(\mathbb Z_2\).
It uses the [moving origin-root chart](../erk10-fifteen-moving-outer/README.md)
with
\[
 c=-2,\qquad f=-\frac19,\qquad
 d=-\frac12,\qquad e=-\frac1{1130}.
\]
It is a different literal than the one already certified
[over \(\mathbb Q_3\)](../erk10-fifteen-q3/README.md).

The exact literal gives \(A,\mathbf b,\mathbf c\) in ascending rational
coordinates of the monic tower on \(R,g,a\), of dimensions \(3,2,2\).
The exact symbolic constructor computes all cardinal and score
relations, all eight reverse column actions, and the actual retained
opening and physical tableau. The independent streaming integer
verifier checks strict explicitness, every actual row-sum clock, and
\[
 \gamma(t)\,\mathbf b_{\rm num}^{\mathsf T}
               \mathbf{\Phi}_t(A_{\rm num})
        =D^{|t|}\cdot1\qquad (|t|\le10)
\]
in every coordinate of the coefficient algebra. Its ordinary rooted
counts are \(1,1,2,4,9,20,48,115,286,719\), totaling all 1,205
conditions. Multiplication by the cleared eleventh-order bush defect
has nonzero determinant modulo \(101\), certifying its invertibility
in the rational coefficient algebra. Order ten and the unit failure
also transfer to any nonzero commutative \(\mathbb Q_2\)-algebra.

## Actual dyadic embedding

The first literal monic relation is proportional to
\[
 U(Y)=115648-792930Y+1561391Y^2-925590Y^3 .
\]
There is a simple reciprocal root at infinity modulo \(2\), since
\(Y^3U(1/Y)\) has a simple \(0\) modulo \(2\); choose its lift and
invert to obtain \(h\). The two other roots are the Hensel lifts at
\(0,1\) of the primitive translated \(U(2T)/4\), whose reduction is
\(T^2+T\). They give \(R,g\), respectively. Their dyadic signatures
(valuation, unit modulo \(8\)) are
\[
 R:(5,7),\qquad g:(1,3),\qquad h:(-1,1).
\]
The second monic relation is exactly the quotient by \(Y-R\), so
this \(g\) is a root of that literal relation.

At the above \(R,g\), the literal head discriminant \(H\) has
valuation zero and residue \(1\bmod8\), certified by rational ball
arithmetic at precision \(91\). To construct its square root with
residue \(1\bmod4\), write it as \(1+4u\) and lift
\(u+2u^2=(H-1)/8\) at its uniquely prescribed modulo-\(2\) residue.
The derivative is odd. This defines the chosen head root \(a\) and
hence a unital homomorphism from the entire coefficient tower into
\(\mathbb Q_2\). The direct literal order-eleven bush image has
signature \((-6,5)\) at precision \(89\). No approximation is used as
a zero test: precision \(m\) means a certified ball
\(\text{center}+2^m\mathbb Z_2\).

## Exact coefficient field

The outer cubic is irreducible modulo \(17\) and has nonsquare
discriminant \(D_U\) over \(\mathbb Q\). The second generator therefore
produces a degree-six splitting field. The head discriminant belongs
to \(\mathbb Q(R)\); the norms of \(H\) and \(H/D_U\) down to
\(\mathbb Q\) are nonsquares certified modulo \(13\) and \(11\),
respectively. Thus adjoining the head root doubles the degree.
The tableau’s row sums in physical rows \(5,7,14\) give \(1-R,1-g,1-a\).
The coefficient field of this actual tableau has degree twelve.

## Replay and scope

From this directory:

    g++ -O3 -std=c++17 verify-q2-stream.cpp -lgmpxx -lgmp -o /tmp/rk-q2-verify
    python3 -B ../erk10-fifteen-q3/emit-integer-q3.py literal-q2.json | /tmp/rk-q2-verify | diff -u gmp-exact.txt -
    python3 -B embedding-q2.py ../erk10-fifteen-moving-outer literal-q2.json | diff -u embedding-exact.txt -
    python3 -B ../erk10-fifteen-q3/degree-q3.py literal-q2.json | diff -u degree-exact.txt -
    python3 -B exact-q2.py ../erk10-fifteen-moving-outer ../erk10-fifteen-split-fixed-q-spectrum --emit /tmp/literal-q2.json
    cmp literal-q2.json /tmp/literal-q2.json
    (cd ../../.. && sha256sum -c ai-generated/research/erk10-fifteen-q2/sources.sha256)

This is a mathematical and exact arithmetic certificate, not a native Lean
dyadic endpoint. The compiled graded infrastructure used in the separate
degree-twelve \(\mathbb Q_3\) packet is not assumed to certify the new literal.

The [same literal also has an exact 3-adic placement](JOINT-PLACES.md).
