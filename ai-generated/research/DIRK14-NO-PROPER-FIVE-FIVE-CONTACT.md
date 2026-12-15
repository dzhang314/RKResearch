# No proper grade-(5,5) contact at word order fourteen

**Claim.** In a DIRK tableau of word order at least fourteen,
there is no one-site contact between an anchored forward
grade-five column and an anchored reflected grade-five column
at a zero primitive diagonal with clock \(\mu\ne0,1\).
The proof uses no width, clock multiplicity, or output-weight restriction.
It works over any field in which \(14!\ne0\).
A contact means the forward column starts and the opposite
one ends at that site, with both entries nonzero. Anchored
means the two scalar models vanish at zero in their own variables.

Let \(Q(x),H(y)\) be their polynomial models in the
[forward and reflected word pairing](DIRK-LINEAR-WORD-BOUND.md),
and let \(S\ne0\) be the product of their entries at the contact. Any paid pairing with a primitive on either side
is zero by triangularity and the zero diagonal; pure clock
marks on the forward side give \(\mu^n S\).
At shift three, if \(Q\) uses at most three exponents, the
three primitive rows separate all the shifted moments
(the Vandermonde after clearing denominators). The clock-only
row would give \(0=\mu^3S\). Thus \(Q\) uses at least four
exponents; the same holds after reflection.

### The Jacobi constraint

Write \(Jf(x)=\int_0^x f(u)\,du\). The supported descendants have
models
\[
 \mathcal V=\operatorname{span}
       \{Q,xQ,JQ,x^2Q,J(xQ),J^2Q\}\subset x\mathcal P_6 .
\]
The three twice-advanced models are independent by a
three-column primitive denominator Vandermonde; \(Q,xQ\)
have smaller distinct least degrees. Thus \(\dim\mathcal V\ge5\).

In the moment pairing against \(y\mathcal P_5\), the opposite
grade-six advances of the opposite matched column \(\mathbf N\), namely
\((Y-(1-\mu)I)\mathbf N\) and \(A^{\mathsf T}\mathbf N\), give two independent
annihilators: each is supported strictly before the forward support.
Their scalar models \((y-(1-\mu))H(y)\) and \(JH(y)\) differ in
least degree because \(1-\mu\ne0\).
The pairings are paid (grades seven and six). Hence the
paired rank of \(\mathcal V\) is at most four. The full pairing
from \(x\mathcal P_6\) against \(y\mathcal P_5\) has one-dimensional
kernel, spanned by
\[
 K=x(429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1).
\]
Indeed the square Gram matrix for \(x(1-x)\,dx\) on
\(\mathcal P_5\) is nonsingular (the usual shifted Hilbert
determinant, with prime factors at most 13), and \(K/x\)
is its next orthogonal polynomial. Direct integration
checks the six zero moments. Consequently
\(\dim\mathcal V=5\) and \(K\in\mathcal V\).
It follows that \(Q\) has degree five and nonzero linear term.

### The coefficient recurrence

Normalize \(Q=\sum_{i=1}^5 q_i x^i\), \(q_1=1\). By its two
lowest degrees the unique relation among the six models is
\[
 JQ-xQ/2=A_0x^2Q+B_0J(xQ)+C_0J^2Q.
\]
The corner pairing gives \(-\mu/2=A_0\mu^2\), so
\(A_0=-1/(2\mu)\). Coefficients of \(x^{i+2}\) give
\[
 -i(i+1)q_{i+1}
  =2q_i[A_0(i+1)(i+2)+B_0(i+1)+C_0],\qquad 1\le i\le5
\]
with \(q_6=0\). Every coefficient is nonzero up to \(q_5\),
since an internal zero would propagate. The quadratic on
the right vanishes at five, and its leading coefficient is
fixed by \(A_0\). Put \(r_i=\mu^{i-1}q_i\); then
\[
 r_{i+1}/r_i=\frac{f(i)}{i(i+1)},\qquad
 f(i)=(i-5)(i+t)
\]
for one \(t\), with \(r_6=r_7=0\) and \(t+1,\ldots,t+4\ne0\).

Now rescale \(x=\mu z\) and divide both \(K,Q\) by \(\mu\).
In the basis \(Q_s,zQ_s,z^2Q_s,J(zQ_s),J^2Q_s\), the first
two coefficients of the rescaled \(K\) are \(1\) and
\(\beta=-27\mu-r_2=-27\mu+2(t+1)\): the first two degrees of
\(K_s\) have coefficients \(1,-27\mu\), those of \(Q_s\)
have coefficients \(1,r_2\), and the last three basis models
start in degree three. Pulling the expansion back to \(x\)
gives \(K=Q+(\beta/\mu)xQ+(A/\mu^2)x^2Q
+(B/\mu^2)J(xQ)+(C/\mu^2)J^2Q\). Independently pair this with
\(H(1-x)\). The left side is zero by the Jacobi condition;
the two primitive terms are zero by the corner; the first
three terms give \((1+\beta+A)S\) by the geometric clock
reads. Thus \(A=-1-\beta\). Therefore the numbers
\[
 E_i=\frac{(i+1)(i+2)}{r_i}
      (K_{i+2}\mu^{i+1}-r_{i+2}-\beta r_{i+1}),
 \qquad i=1,\ldots,5
\]
are values of a quadratic with leading coefficient \(-1-\beta\).
Here \(K_j=[x^j]K\).

### A polynomial identity with two free extra roots

Use \(K_{i+1}/K_i=(i-7)(i+8)/(i(i+1))\). With
\(U_i=\mu^{i-1}(11)_{i-1}/(1+t)_{i-1}\), where
\((a)_j=a(a+1)\cdots(a+j-1)\), the exact expression is
\[
 E_i=\frac{2700\mu^2 U_i}{i(i+1)}
       -\frac{f(i)f(i+1)}{i(i+1)}
       -\frac{\beta(i+2)f(i)}i .
\]
The last two terms have polynomial part with leading
coefficient \(-1-\beta\) and remainders
\(-270\mu t/i+30t(t-1)/(i+1)\), by evaluation at \(i=0,-1\).
Thus, subtracting this polynomial part and dividing by 30,
the remaining values are affine. Equivalently there is a cubic
\[
 P(i)=i(i+1)(d+ei)+9\mu t(i+1)-t(t-1)i
\]
satisfying \(P(i)=90\mu^2U_i\) for \(i=1,\ldots,5\).
Its recurrence is
\[
               (i+t)P(i+1)=\mu(i+10)P(i),\qquad i=1,\ldots,4 .
\]
It also holds at \(i=0,-1\): use
\(P(1)=90\mu^2,\ P(0)=9\mu t,\ P(-1)=t(t-1)\).
This is a polynomial identity, since its difference has
degree at most four and six distinct roots. Its leading
coefficient forces \(\mu=1\) because \(P(1)\ne0\), the
desired contradiction.

This replaces the primitive-only middle test for proper contacts.
Zero- and unit-clock contacts remain possible under this argument.
This is an independently audited written proof, not a Lean certificate.

## A consequence at width twenty

**Result.** A real width-twenty DIRK tableau of order fourteen with
exactly five zero diagonals must have a *nonliteral* zero-diagonal
stage at clock 0 or 1. In particular five zero diagonals are
impossible when both endpoint clocks are singleton among all
twenty physical stages. No assumption on weights, the forward
cubic, live multiplicity, or the location of the two early gains
is needed. This is a necessary condition, not a larger
unrestricted stage bound.

Use the [two exact borders and low-grade kernels](DIRK-EVEN-TIGHT-BORDERS.md): the literal endpoints have clocks 0,1
and zero diagonal; \(b_{20}\ne0\); \(F_3^\pm,F_6^\pm,F_7^\pm\)
have dimensions \(1,5,7\). The three possible early placements
A, B, C have \((f_4,f_5)=(3,4),(2,4),(2,3)\), respectively,
by strict early growth. For \(j\le6\),
\(\dim E_j^\pm=j+1+f_j^\pm\). Write \(L=CA-AC-A^2\).
Use the anchored right/left grade-\(j\) kernel pivot sets
\(P_j^\pm\) from that note: they are nested subsets of the
interior zero diagonals. The anchor removes exactly one
dimension from the kernel because \(L\mathbf1=0\) and
\(L^{\mathsf T}\mathbf b=0\), with nonzero anchor reads.
The remote endpoint axes are excluded from \(E_6^\pm\).
The budget \(LE_j^+\subset F_{j+2}^+\) and its transpose give
\[
                     |P_3^\pm|\ge4-f_5^\pm,\qquad
                     |P_5^\pm|\ge f_5^\pm-2.
\]
Assume for contradiction that all three interior zero
diagonals \(r_1<r_2<r_3\) have proper clocks, different from
0 and 1.

Two prior contact tests are used. The top paid shift moment
in the argument above forbids a proper match
if the number of occupied low exponents is at most
\(13-j-k\); in particular it forbids \((3,5),(3,6),(3,7),(4,5)\).
The Jacobi argument above excludes proper \((5,5)\).
For disjoint supports use the [disjoint constraint and localized pure test](DIRK14-TEN-CLOCK-BB.md): a nonpure
grade-three column and an opposite grade-five column
cannot have disjoint supports, whether the latter's model
is nonzero (the disjoint clock/primitive reads) or zero
(the localized five-input test). These tests only use
the actual spans and support, not the clock inventory of
that file's later sections.

In a C direction the grade-three pivot model is nonzero.
Indeed, take the first stage in the relevant orientation whose clock mark
of the starting vector is nonzero. The starting vector is \(\mathbf1\)
forward or \(\mathbf b\) reflected. The second primitive identity makes
the diagonal entry there one-half the nonzero clock in that orientation.
The third primitive discrepancy is nonzero there, with
normalized value \(x^3/6\), so its pure line is not in the
commutator kernel. Thus every \(P_5\) pivot in the opposing
orientation is strictly on the other side of this C direction's
grade-three pivot; a disjoint order or a match would violate
the preceding tests. In particular, for a reverse grade-three
pivot \(b\) every forward \(P_5^+\) position precedes \(b\), and
for a forward grade-three pivot \(a\) every reverse \(P_5^-\)
position follows \(a\).

### The true interior pivot calculation

Remove the literal endpoints from the commutator system.
In the right anchored system the first coordinate is fixed
zero, the last coordinate is free because \(L e_{20}=0\),
and the last equation follows from \(b^{\mathsf T}L=0\) and
\(b_{20}\ne0\). In the left anchored system the last coordinate
is fixed zero, the first is free because the first row of
\(L\) is zero, and the first equation follows from
\(L\mathbf1=0\).

In the interior matrix let \(Z=\{r_1,r_2,r_3\}\) and let \(D\)
be the other indices. Triangular substitution eliminates
the \(D\)-coordinates, with the common Schur complement
\[
                 K=L_{ZZ}-L_{ZD}L_{DD}^{-1}L_{DZ}.
\]
Here \(L_{DD}\) is invertible lower triangular because
\(L_{ii}=-a_{ii}^2\). The product term can connect a column
\(r_j\) to a row \(r_i\) only through indices
\(r_j<d'\le d<r_i\), so \(K\) is strictly lower triangular.
A substituted right coordinate only reads earlier zero
positions, and a substituted left coordinate only later
ones. Thus the right first and left last true interior
pivots are exactly those of \(\ker K,\ker K^{\mathsf T}\).

In particular \(r_3\) is always a true right pivot. At rank
two the two consecutive subdiagonal entries are nonzero;
the only right pivot is \(r_3\), the only left pivot \(r_1\).
At rank one write \(K=uv^{\mathsf T}\). Every column label of
nonzero \(v\) precedes every row label of nonzero \(u\).
The omitted right pivot is the latest nonzero \(v\)-label
(by the equation \(v^{\mathsf T}w=0\)); the omitted left pivot
is the earliest nonzero \(u\)-label. Hence the omitted right
pivot strictly precedes the omitted left pivot.

For visibility, if \(LE_5^+=F_7^+\), every anchored true
opposite pivot can be realized in \(E_6^-\) by the swapped
seam \((F_7^+)^\perp=E_6^-\oplus\mathbb R e_1\): subtract
its remote \(e_1\)-axis, without changing its last support.
Mirror in the other orientation. If \(L^{\mathsf T}E_4^-=F_6^-\),
every true right kernel column already lies in
\(E_7^+=(F_6^-)^\perp\); again mirror if needed.

### The placement count

* **Both \(f_5=4\).** Both grade-five pivot sets have at least
  two of the three interior sites. They meet, a forbidden
  proper \((5,5)\) contact. This includes A/B, B/A, B/B;
  there is also the older independent A/A count.
* **One C and one A or B.** Orient so C is reverse and choose
  its grade-three pivot \(b\). The forward fifth set has at
  least two positions before \(b\), so \(b=r_3\) and the
  forward fifth set contains \(r_1,r_2\). The true right set
  also contains \(r_3\), so \(K=0\). Any additional reverse
  grade-four pivot would meet a forward grade-five pivot at
  a proper \((4,5)\) contact. Thus the reverse fourth set is
  the singleton \(b\). Its unanchored kernel dimension is
  two, while \(E_4^-\) has dimension seven, so
  \(L^{\mathsf T}E_4^-=F_6^-\). The true right pivot \(r_3\)
  is now in grade seven and meets reverse grade three
  there: forbidden proper \((3,7)\).
* **C/C.** Choose forward and reverse grade-three pivots
  \(a,b\). The prior disjoint/matched tests give \(a<b\),
  with all forward fifth pivots before \(b\) and all reverse
  fifth pivots after \(a\). The fifth sets are disjoint by
  the proper \((5,5)\) result, so one is a singleton; orient
  so it is the forward one. Since \(E_5^+\) has dimension
  nine and its unanchored kernel dimension is two,
  \(LE_5^+=F_7^+\). Thus \(a\) cannot be a true left pivot:
  its grade-six visibility would give a proper \((3,6)\)
  contact. Rank zero of \(K\) is therefore impossible.
  Rank two would have only right \(r_3\), only left \(r_1\),
  contradicting \(a<b\). At rank one the omitted left pivot
  is \(a\), and the omitted right one is strictly earlier.
  Together with \(a<b\) this forces \(a=r_2,\ b=r_3\). The
  reverse fifth set is therefore the singleton \(r_3\),
  since every reverse fifth pivot follows \(a\).
  Now \(L^{\mathsf T}E_5^-=F_7^-\); the true right pivot \(r_3\)
  is visible in forward grade six and meets reverse grade
  three at \(b=r_3\), again forbidden.

The same proof uses only the word pairing, early ranks and
written contact exclusions; its real statement avoids needing
a separate transfer check for the inherited localized test.
It does not require the endpoint-clock pivot itself to be live.
This extension is independently audited in writing, not Lean-certified.
