# Nine ordinary pools without an exterior unit: the affine Radau exit

Take the small no-late affine chart of the
[Gaussian and Lobatto proof](../erk16-width25-eighth-nine-two-first-seed-zero-pools-affine-small/README.md):
original strictly explicit width 25, ordinary order sixteen,
\(f_8=9\), two numerical first-seed labels, original \(E_7\)
uniform on each full physical first-seed fibre, and its exact
same-clock simultaneous crop \(B,\beta,h\).
All numerical signed \(h\)-pools vanish, the actual fourth
fit has \(P\ne0\), no retained weight after the last \(h\)-site
is live, and \(|\operatorname{supp}h|+\dim H\le15\), where
\(H\) is the literal blind space defined there.
Suppose it has nine nonzero ordinary numerical pools, and
**no exterior physical site at reflected clock zero**.
Then the chart is impossible over every characteristic-zero
field and every field of characteristic \(103\).

The unique wholly seed-only pool may have reflected clock
zero in this statement; it is not required to be proper.
This is the missing **no exterior unit** branch and not
an assertion that a Lobatto endpoint must be exterior.
No claim is made for \(P=0\) or zero fourth fit.

## 1. The actual Radau pencil and two true reverse stops

The earlier physical count gives twelve \(h\)-sites, three
blind axes, and eight exterior positions. Nine nonzero
ordinary pools means every one of these exterior positions
is a live representative of a different nonzero pool,
and exactly one nonzero pool \(\xi\) comes wholly from
\(I=\operatorname{supp}h\). The latter forces \(Q(\xi)=P(\xi)=0\)
by the actual pointwise fit and zero signed \(h\)-pool.
The true physical origin must be exterior and in contrast:
otherwise its pure value gives \(q(0)=0\), and the original
forward cubic mask of the small affine proof excludes it.
In particular there is a genuine nonzero ordinary pool at
reflected label \(1\).

Let \(\Psi\) be the monic hull of all nine ordinary
pool labels. The unchanged ordinary scalar moments
through exponent fifteen yield
\(\int_0^1 Y^j\Psi(Y)\,dY=0\) for \(0\le j\le6\).
Write \(\Psi=(Y-1)Z_8\). The true \(Z_8\) has degree eight
and is orthogonal to degrees through six for the weight
\(1-Y\). The solutions to that moment system in degrees
through eight form a two-dimensional space. Indeed, if
\(p\) of degree at most six is in its kernel, \((1-Y)p\)
has degree at most seven and ordinary zero moments
through degree six, so is proportional to shifted
\(L_7\). Its value at one vanishes and \(L_7(1)=1\);
hence \(p=0\). This is the paid ordinary Cauchy argument.

For \(j=7,8\) use the integer polynomials
\[
 J_j(Y)=\frac{1}{j!(Y-1)}
              \left(\frac{d}{dY}\right)^{\!j}
                      \bigl(Y^j(Y-1)^{j+1}\bigr).
\]
The division by \(Y-1\) is polynomial. Both are in
that weighted moment kernel by formal integration by
parts, and their leading coefficients \(6435,24310\)
are nonzero in characteristic zero and 103.
In particular the factor \(17\) in the latter leading
coefficient is **not** assumed paid by \(16!\);
this argument is only in the named fields.
Thus \(Z_8\) is an actual nonzero linear combination
of \(J_7,J_8\) with a nonzero highest-degree term.

There is no exterior reflected-zero site, so the
unweighted \(V_0=\beta Q-hP\) has exactly the same
support as its weighted contrast, with at least five
nonzero reflected labels. Its actual last and
last-different labels \(v,r\) are distinct, nonzero
and both different from the physical origin label
one. The true unweighted reverse stops use
\(1,Y,Y^2\) at \(v\) and \(Y-v,Y(Y-v)\) at \(r\),
at degree caps \(6,3\) including the affine
partner. Thus \(x=r/v\) satisfies
\(10x^2-15x+6=0\), and the actual \(Q\) is
proportional to
\[
                  Q_v=(5x+6)v L_3^v+(30x-28)L_4^v,
                        \qquad L_j^v(Y)=v^j L_j(Y/v),
\]
as derived exactly in the
[unweighted stop normalization](../erk16-four-first-seed-unweighted-stop-hull-norms/README.md#1-exact-reduction-to-the-quadratic-parameter-ring).
Both \(v,r\) are roots of \(Z_8\), as is the wholly
seed-only \(\xi\). None of these is the origin label
one: for \(\xi\) this follows from its no-exterior
contribution and the true exterior origin at one.

The first two roots give the exact equation
\[
        A_x(v)=0,\qquad
        A_x(V)=
        \frac{J_8(xV)J_7(V)-J_7(xV)J_8(V)}{V}.
\]
This division is exact as a polynomial and \(v\ne0\).
The common root \(\xi\) also satisfies
\[
                  Q_v(\xi)=0,\qquad
         J_7(v)J_8(\xi)-J_8(v)J_7(\xi)=0 .
\]
These statements follow by cross multiplication of
two actual evaluations of the same Radau pencil.
They use **no** division by \(J_7(v)\), and do not
exclude \(\xi=0\) or assume this parameter integral
in the original field.

## 2. Exact finite geometry and the characteristic-zero transfer

The adjacent replay builds the two integer Jacobi
polynomials from the derivative formula and checks
their coefficients. At 103 the quadratic for \(x\)
is irreducible; its two geometric roots are both
taken in the quadratic field. At 107 it is split,
and both roots in the prime field are taken.
For each actual \(x\), \(A_x\) has exact degree
fourteen, nonzero constant, and simple roots in
the checked splitting extension. The replay factors
it and, for each irreducible factor over the base
field, enumerates all roots in the finite field
of the corresponding extension degree. It explicitly
maps the quadratic generator by its defining
polynomial when selecting the extension.
Every checked \(v\) gives polynomial gcd one for
\[
                    Q_v(Y),\qquad
                    J_7(v)J_8(Y)-J_8(v)J_7(Y).
\]
This is a direct finite geometric computation: no
nonzero coefficient in a finite gcd is chosen as
a denominator in the original tableau argument.
The replica checks 28 \(x,v\) pairs at each of 103
and 107, with a verified split of each factor.
Thus it rules out the compatible common root in
characteristic 103 over any extension.

For characteristic zero, \(x\) is integral at a
place over 107 by its quadratic with leading
coefficient 10. The leading coefficient of
\(A_x\) is a unit at that place: its geometric
reductions have degree fourteen at both quadratic
values, also visible from the exact leading
coefficient \(24310\cdot6435\cdot x^7(x-1)\).
Thus any algebraic \(v\) satisfying \(A_x(v)=0\)
is integral there. The leading coefficient of
\(Q_v\) is \(70(30x-28)\), a unit at both
residue values as checked in the replay.
Consequently the common root \(\xi\) of \(Q_v\)
is integral too. The finite extension generated
by \(x,v,\xi\) exists even if the initial
coefficient field is larger or transcendental.
Reducing the two actual common-root equations
at a place of this extension over 107 gives
the prohibited geometric root in the checked
finite table. No division by a potentially
vanishing pencil coefficient occurs under
reduction, and the finite gcd check does not
drop a candidate at \(\xi=0\).
This completes the unordered extension for
the only missing nine-pool layout.

Run python3 -B replay.py with python-flint;
the short exact output is adjacent.
