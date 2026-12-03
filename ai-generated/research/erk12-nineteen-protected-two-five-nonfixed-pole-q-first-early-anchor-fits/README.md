# Four more singular scalar fits fail in the regular q-first inlet

**Result.** In the original real strict width-nineteen ordinary
rooted ERK12 protected two/five full spread, retain the
**q-first** nonfixed active marker pole at old \(t=c_3\)
with later peer at 12 through 15. In the original notation
of the [two actual clean singular exits](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-late-singular/README.md)
we already have \(D(r)D(x)\ne0\). The four additional values
\[
                       D(0),\quad D(1),\quad D(2),\quad D(z)
\]
are all nonzero. Here \(0,1,2,z\) mean the literal origin,
normalized old pole, first clean clock, and second clean
clock, respectively. No later pole row is used and both
true neutrality and nonneutrality remain within scope.

Use the [regular finite ingress](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-regular-finite/README.md)
for the actual integer quintics \(F_1,F_2\), the exact
padded original \(M_{20}(z,r)=0\), and the actual
clean10 equations \(A_2(z,r,x)=Z_q(z,r,x,t)=0\).
The literal guards are \(z,r\notin\{0,1,2\}\), \(z\ne r\),
\(t\ne0\), and \(P=3z^2-15z+20>0\), with
\(D(Y)=(r+\Lambda(Y))/5\) where
\(\Lambda(Y)=5S_5(Y)+3+z\).
Here \(D(Y)\) has nonzero slope and the first/second
clean poles are not assumed in any numerical order.

For each of the four proposed anchors \(a=0,1,2,z\),
\(D(a)=0\) fixes the **actual** \(r=-\Lambda(a)\).
The exact rational substitutions are, respectively,
\[
 \begin{array}{c|c}
  a&r\\ \hline
 0&-z(z-2)(3z-5)/P\\
 1&-(z-2)(3z^2-10z+10)/P\\
 2&2-z\\
 z&z(z-2)(2z-5)/P .
 \end{array}
\]
After substituting them in the original polynomial
\(M_{20}\), use \(P>0\) to clear denominators.
The replay computes the resulting primitive
polynomial over the integers, with the exact
factorization up to nonzero constants:
\[
 \begin{array}{c|l}
 a&\text{cleared factors}\\ \hline
 0& z^{10}(z-2)^{10}(3z-5)^5 G_{60,0}\\
 1& z^5(z-2)^{10}(3z^2-13z+15)^5 G_{60,1}\\
 2& (z-2)^{10}G_{3,2}G_{32,2}\\
 z& z^{10}(z-2)^{10}G_{65,z}.
 \end{array}
\]
The degree subscripts are exact. \(z=0,2\) are
literal impossible clocks; when \(a=0\), \(z=5/3\)
would force \(r=0\). The displayed quadratic for
\(a=1\) has discriminant \(-11\), so has no real
root. No further factors are dropped. In
particular both degree-three and degree-thirty-two
possibilities for \(a=2\) are tested.

For each remaining factor \(G\), the replay uses an
exact degree-preserving prime, listed with the
irreducible residue factor degrees:
\[
 \begin{array}{c|r|l}
 G&\text{prime}&\text{factor degrees}\\ \hline
 G_{60,0}&17&2,4,4,5,11,34\\
 G_{60,1}&29&2,4,17,37\\
 G_{3,2}&17&3\\
 G_{32,2}&17&1,2,9,20\\
 G_{65,z}&31&4,10,51 .
 \end{array}
\]
In every case the degree is preserved and the
reduction squarefree. Work over the finite field
of each irreducible factor. The actual real root
\(z\) is algebraic and integral at that prime by
its unit leading coefficient; the original
\(r=-\Lambda(a)\) denominator is a unit at every
selected place, so gives the integral actual \(r\).
The two original \(t\) quintics \(F_1,F_2\) keep
both leaders, with degree-one gcd, giving the
integral actual \(t\) and its unique residue.
Both original \(x\)-polynomials retain precisely
degrees two and three. Their gcd is 1 at every
such residue, so the original padded determinant
has nonzero reduction. It cannot vanish at the
original data, as it necessarily would if the
two polynomials shared the finite actual \(x\).
Thus no reduction of an uncontrolled \(x\), and
no inversion of \(D(a)\), is used. The argument
uses leading-unit valuation only on genuinely
algebraic coordinates and their exact original
equations.

Run `python -B replay.py` with SymPy and python-flint
and the public finite-ingress sibling script.
It reproduces the exact characteristic-zero anchor
factorization and every degree and gcd above.
No native Lean proof or unrestricted lower-bound
change is claimed.
