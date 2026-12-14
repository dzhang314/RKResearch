# The clean principal Volterra block controls the quadratic rank count

**Written proof, not a Lean certificate.** Let a lower-triangular
Runge–Kutta tableau have ordinary rooted order \(p\) over a field in
which \(p!\) is a unit. Use \(E_j\) for the span of actual rooted
stage columns through grade \(j\) (tree order \(j+1\)), and \(F_j\)
for the vectors with a zero-polynomial witness at those grades.
Write
\[
 C\coloneqq\operatorname{diag}(A\mathbf1),\qquad M\coloneqq CA-AC-A^2.
\]
For \(2\le r<p\), let \(S_r\) be the actual rows on which **every**
vector of \(F_r\) vanishes. Thus \(S_2\) consists of the rows where
\(A\mathbf c-\mathbf c^{\odot2}/2=0\).
Let \(z=\operatorname{nullity} M[S_r,S_r]\), with nullity zero for an
empty block. If \(P=p-2z\ge1\), then
\[
 s\ \ge\ z+\max_{a\bmod r}
       \sum_{\substack{0\le j<P\\j\equiv a\bmod r}}\min(j+1,P-j).       \tag{1}
\]
For \(r=2\), the sum is the usual nonsingular-stage lower bound
\(Q(P)=\lceil\lfloor(P+1)^2/4\rfloor/2\rceil\).
In particular an order-\(p\) family with \(s=O(p^{3/2})\) has
\[
 \operatorname{nullity} M[S_r,S_r]\ \ge\ (1/2-o(1))p
 \qquad\text{whenever }r=o(\sqrt p),\quad r\ge2 .                 \tag{2}
\]
This is a necessary structural condition, not a new unconditional
\(p^{3/2}\) coefficient. Neither positivity nor distinct clocks are
assumed.

## A single paid map covers both kinds of row

Choose a basis \(u_1,\ldots,u_d\) of \(F_r\), extend scalars to
\(K(t)\), and put
\[
 H=M+\operatorname{diag}\Bigl(\sum_{i=1}^d t^i u_i\Bigr).
\]
Both terms send \(E_{j-r}\) into \(F_j\). For \(M\) this is the
two-grade scalar Volterra identity \(XJ-JX-J^2=0\). For the second
term it is the genuine rooted product with a zero-profile column of
grade at most \(r\). Fixing a linear combination of pure columns is
permitted even if individual numerical columns have more than one
formal witness. The product uses the chosen zero-profile witness.

Write \(D\) for the complement of \(S_r\). On every row in \(D\)
the added diagonal is a nonzero polynomial of positive degree in
\(t\). Its inverse tends to zero at \(t=\infty\); hence the same is
true of \(H[D,D]^{-1}\), by factoring out the added diagonal.
The Schur complement after eliminating \(D\) is
\[
 M[S_r,S_r]-M[S_r,D]H[D,D]^{-1}M[D,S_r].
\]
It has rank at least that of \(M[S_r,S_r]\): any nonzero minor of the
latter is the limit of the corresponding minor. Equivalently one
may specialize the regular entries in the local ring at \(1/t=0\).
Therefore \(\dim\ker H\le z\). This also applies to a finite base
field. The proof can use the smaller measured generic nullity of
\(H\) directly.

## Count the rank increments

The plain moment tests prove
\[
 \dim E_j/F_j\ge a_j\coloneqq\min(j+1,p-j)
 \qquad(0\le j<p).
\]
Use rows \(b^{\mathsf T}C^i\) and columns \(C^\ell\mathbf1\) for
\(0\le i,\ell<a_j\). The rows kill \(F_j\), and the square Hilbert
matrix on those columns is invertible: denominators through
\(2a_j-1\le p\) and all node differences are units.
The paid map gives
\[
 \dim E_j\ge\dim E_{j-r}+a_j-z \qquad(r\le j<p).
\]
On the grade interval \(j=z,\ldots,p-1-z\), we have
\(a_j=z+\min(j-z+1,P-(j-z))\).
In each nonempty residue class modulo \(r\) start at the first grade
of this interval, using its full scalar count \(a_j\). Sum the
inequality at the remaining grades in that class. This is (1);
no claim about a canonical scalar model beyond the paid budget is
used. The largest residue class pays at least the average
\(\lfloor(P+1)^2/4\rfloor/r\ge P^2/(4r)\). Thus
\(z\ge p/2-\sqrt{rs}\), also trivially if \(p\le2z\), proving (2).

For \(r=2\) the two sums are the even and odd parts of the symmetric
triangle \(1,2,\ldots,\lceil P/2\rceil,\ldots,2,1\). Their difference
is zero or one, so the larger is the claimed \(Q(P)\). The argument
recovers the nonsingular DIRK and strict SDIRK bound without any
change of diagonal or reflected tableau: every actual principal
block of \(M\) is then invertible by its diagonal \(-a_{ii}^2\).

## Why the combined rank certificate is strictly stronger

With \(r=2\) a separate estimate using \(M\) loses
\(\dim\ker M\) per step, while multiplication by the quadratic
defect alone loses \(|S_2|\). The combined theorem loses at most
\(\dim\ker M[S_2,S_2]\le |S_2|\).
Specializing the pencil at zero shows that its **generic** nullity
is also at most \(\dim\ker M\); the two upper bounds on the generic
nullity need not be comparable. Thus one may use the lesser of
them, or measure the generic nullity directly.

For an [exact example](check_rooted_clean_kernel.py), take any nonsingular order-\(p\) source whose
first diagonal is \(a\ne0\). Append \(m\) zero-weight explicit rows
that each read only stage one with coefficient \(a\), and \(m\)
zero-weight implicit rows that read stage one with coefficient
\(8a/3\) and have own diagonal \(4a/3\). No old row is changed.
The first set has clock \(a\) and quadratic defect \(a^2/2\).
The second has clock \(4a\) and vanishing quadratic defect.
Each added explicit column of \(M\) is zero, and all remaining
diagonals of \(M\) are nonzero; its nullity is \(m\).
The quadratic multiplier's nullity is at least \(m\).
But every quadratic-clean row has nonzero diagonal, so
\(M[S_2,S_2]\) is invertible and the combined loss is zero.
This is a genuine order-preserving construction, not a claim that
the padded methods minimize stages. It shows why one cannot
replace the clean principal test by either separate nullity
without losing information.

The proof uses ordinary rooted products and is not asserted for
linear word order alone. The field statement transfers to residue
fields of nonzero coefficient rings, with the clean set and
nullity computed after reduction; zero patterns and ranks need
not survive an arbitrary specialization.
