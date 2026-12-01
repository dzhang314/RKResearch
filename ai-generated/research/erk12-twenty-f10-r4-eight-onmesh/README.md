# An exact three-gate obstruction for the on-mesh F10/R4 eight-site splice

This tests a different 20-stage count from the seven-site F11
and the previous F10/R5 or F10/R6 splices: ten forward rows,
four reverse rows in signed pairs, and **eight** scalar sites,
with four negative-copy folds and two literal forward endpoint
folds. The scalar rule may be signed, asymmetric, or exterior.
In this packet the one extra forward pilot is on the scalar
mesh and its released coefficient pays one particular genuine
unary read. The exact three cheapest causal compatibility
conditions already fail. No claim about general width 20 or
the off-mesh pilot is made.

## Actual head, genuine hidden parent, and folds

Use the standard \(F_9,D_4,b_F\) of the
[21-stage construction](../erk12-twenty-one-real/README.md).
For an extra clock \(a\notin\{0,1,1/2\}\) append the strict
row \(I_a D_4\). It is a genuine derivative evaluation through
size six. Use the degree-at-most-five decoder
\[
 D_F=D_4+J(E_{10}-E_aD_4),\quad J\in U_6,\quad
 J(a)=1,\quad I_aJ=0 ,
\]
where \(U_6\) is the actual two-dimensional size-six discrepancy
space of \(F_9\), spanned by \(h_0=X(X-1)(2X-1)\) and
\(h_1=h_0(2X-1)^2\). The two conditions on \(J\) are independent:
the ratio of the two primitive values at \(a\) differs from the
ratio of the two point evaluations by \(4a(1-a)/3\ne0\).
The original endpoint evaluations and primitives are unchanged,
because both basis polynomials vanish there and have zero mean.
The extra row makes \(D_F\) actual through size five.

The new size-six discrepancies and nonunary size-seven
discrepancies span the image of the actual old space
\(X(X-1)(X-1/2)\mathcal P_3\) under \(f\mapsto f-Jf(a)\).
It is the three-dimensional subspace vanishing also at \(a\).
The separate size-six span is one-dimensional.
There is a necessary fourth direction: choose an actual linear
combination of size-six trees whose \(D_4\) discrepancy is \(J\).
The new discrepancy is then identically zero, but its genuine
unary parent has discrepancy \(g\) with
\[
     g(0)=g(1)=g(a)=0,\qquad g(1/2)=I_{1/2}J\ne0 .
\]
For the last inequality the primitive of \(J\) is \(X^2(1-X)^2\)
times an affine function of \(X(1-X)\); it cannot vanish at both
\(a\) and \(1/2\) with \(J(a)=1\). The actual midpoint integrates
\(D_4\) because \(I_{1/2}(D_4-D_3)=0\).
It follows that the genuine necessary forward space is
\[
                   U=X(X-1)(X-a)\mathcal P_3.             \tag{1}
\]
In particular simply using the three nonunary modes as the entire
source space would omit a genuine original unary derivative.

Use the four strict reverse rows of clocks \(0,\alpha,e,r\)
from the clean one-rough quadratic bank, with these clocks
distinct, nonzero except origin, and \(r\ne3e/2\). The nonorigin
taps numbered from 1 are
\[
 L_{32}=e^2/(2\alpha),\qquad
 L_{42}=r^2(3/2-r/e)/\alpha,\qquad
 L_{43}=r^2(r-e)/e^2 .
\]
The origin taps are fixed by row sums. The quadratic decoder
\(D_R\) literally reads at \(0,e,r\); it is truthful through
length two since the single quadratic residual
\(d=Lc-c^2/2\) is supported at the \(\alpha\) row.
The actual discrepancies of length-three words and their
leading-clock length-four prefixes span \(B_4=Y\mathcal P_3\).
Indeed the pure clock third and fourth powers have monic excesses
of degrees three and four. The nominal-zero words \(Ld, YLd\)
decode to two quadratics vanishing at zero, independent at
\(e,r\) by the distinct clocks and the two nonzero samples
of \(D_R Ld\), proportional to \(e^2/2\) and \(r^2(3/2-r/e)\).
These are genuine word combinations.

All four old clocks are on the scalar mesh. Each has strict
copies with identical incoming row and nonzero matched opposite
masses. Scalar rows integrate \(D_R\) and use arbitrary causal
scalar innovations with the conventional reciprocal signed
corrections. Dividing negative and matched scalar columns by
their masses gives exact equality, hence their four literal
transposed primal folds. The two scalar endpoint columns
are nontransmitting (receiving is allowed); the actual
transposed rows there are \(I_0D_F=0\) and \(I_1D_F=b_F\),
which are physical forward rows. The resulting count is
\(10+8+8-4-2=20\), at most, before any additional coincidence.
None of the proof below requires a sixth or other extra fold.

## The exact causal moment system

Use reverse clock \(Y=1-X\). There are eight distinct live
scalar sites including both endpoints, paying scalar degree
eleven. Let \(u=1-a\) be the on-mesh pilot. At tree size six and
nonunary size seven, all later sources on the actual path have
shorter reverse words; a two-child error cannot occur since
\(1+6+6=13\). Three context operations and their leading clock
prefixes around the named sources yield the four \(B_4\) tests.
For size-six source directions these lower tests remain ordinary
at the indicated caps; for the hidden unary size-seven parent
the original size-six source is zero, as proved above. A clock
prefix adds a real root leaf before subsequent contexts, skipping
the otherwise intervening unary source. Thus the exact weighted
transpose, cancellation of the two original signed copies and
nominal Fubini yield the necessary equations for all
\(f\in U,\ p\in Y\mathcal P_3\):
\[
 \sum_i\lambda_i f(1-y_i)\sum_{j<i}\Gamma_{ij}p(y_j)
       =\int_0^1 f(1-z) I_zp\,dz .
\]
The scalar reverse values in these particular tests are nominal
because the old length-two decoder is true before the final
primitive. Scalar quadrature replaces the polynomial RHS
because the product degree is at most eleven. We do not impose
independence on higher coupled unary tests.

For these **necessary equations only**, one can assume the
pilot \(u\) comes first among the six nonendpoint reverse sites:
it vanishes at every output in (1), so deleting its incoming
taps changes no equation, and moving its column earlier can
only add potential taps, which may be set to zero. This is
not an equivalence or transport claim for a full tableau.
Label the resulting chronological sites \(u,v,w,z_3,z_4,z_5\).
Put \(\phi(z)=z(1-z)(z-u)\).
A left polynomial dual relation is \(\phi(z)Y Q(z,Y)\) with
degree at most three in each variable of \(Q\), vanishing on
the actual strictly later-incidence pairs. The first two
columns of \(Q\) have at least four later active receivers,
so \(Q=(Y-u)(Y-v)(A(z)+YB(z))\). The last two active
receiver rows, with at least two remaining donors, force
\(A,B\) both divisible by \((z-z_4)(z-z_5)\). The row at
\(z_3\) gives \(A(z_3)+wB(z_3)=0\).
This leaves a three-dimensional left dual, hence rank 13
in the 16 true equations. Three dual polynomials, after
removing their common two factors in each variable, are
\(z-z_3,\ Y(z-z_3),\ Y-w\).

Let \(G=G_5,F=G_4\) be the monic orthogonal polynomials for
\(Y(1-Y)dY\), and \(N\) the monic nodal six-factor on the
nonendpoint sites. The scalar moments force
\(N=(Y-c)G+\epsilon F\). The case \(\epsilon=0\) has an
additional zero cardinal mass, since the seven Lobatto
nodes already pay degree eleven. Otherwise all six
\(G\)-values are nonzero by coprimality. Writing
\(\tilde\lambda_i=\lambda_i y_i(1-y_i)\), one has
\(\tilde\lambda_iG(y_i)=k/N'(y_i)\), \(k\ne0\), by the
five weighted moments and Vandermonde on six sites.
Applying the three dual polynomials, via the exact scalar
rule and that barycentric identity, gives the necessary
equations
\[
 \begin{split}
  I_v p/G(v)&=I_w p/G(w),\\
  I_v(Yp)/G(v)&=I_w(Yp)/G(w),\\
  [\,I_x P/G(x)\,]_{v,w,z_3}&=0,\qquad
  p=Y(Y-u)(Y-v),\quad P=p(Y)(Y-w).
 \end{split}                                                    \tag{2}
\]
Here the final bracket is the second divided difference.
For example the first dual has RHS factor
\(z(1-z)\prod_{j\in\{0,3,4,5\}}(z-y_j)\), so only the
\(v,w\) cardinal terms survive, with opposite normalized
coefficients. The last has exactly the three stated nodes.

## Exact elimination, including the exceptional quartic

Both first equations are linear in \(u\). If \(A_1u+B_1=0\)
is the first cleared equation, expansion gives
\[
           12B_1+6v A_1=-3w^2(v-w)^2G(v).
\]
Thus \(A_1\ne0\) at every candidate. Eliminate \(u\) from the
second equation and from the determinant expressing \(u,v,w\)
as common roots of \((Y-c)G+\epsilon F\). Strip only products
of the literal nonzero guards: the nonzero distinct clocks,
their nonzero \(G\)-values, and the nonzero numerator and
denominator giving \(u\). This yields bivariate polynomials
\(K(v,w),R(v,w)\) of \(w\)-degrees 8 and 29. Their resultant
in \(w\) has degree 515 in \(v\), and, after the guarded
\(v,G(v)\) factors, leaves exactly the irreducible auxiliary
quartic \(Q_4(v)=33v^4-66v^3+45v^2-12v+1\) and one
irreducible factor of degree 60. This quartic is **not**
the monic Jacobi \(F=G_4\) used in the mesh.
FLINT factorization is exact over \(\mathbb Q\); the replay
reconstructs it from the three displayed equations.

* On the exact field of the quartic, the monic gcd in \(w\)
  is \((w-v)^2\) by rational field arithmetic. This is a
  forbidden clock collision, not a failed real orientation.
* On the irreducible degree-60 field, the exact resultant
  is zero, and one good finite place gives the preserved
  \(w\)-degrees and a gcd of degree one. Hence the exact
  gcd has degree exactly one. In particular \(w\) is a
  unique rational function in that field. At \(19,\ v=16\)
  the residue is \(w=7,u=4\). Here \(A_1\), the mesh ratio
  denominators and all required clock and \(G\)-guards
  are units. The remaining three mesh nodes are roots of
  \(N(Y)/((Y-u)(Y-v)(Y-w))\), a cubic. The polynomial
  for the last gate in (2), with divided-difference
  denominators cleared and the factors \(Y-v,Y-w\) removed,
  is coprime to that cubic at this finite place. The
  separate place \(23,\ v=20,w=16,u=17\) gives the same
  guarded nonzero test.

For precision on the modular implication, over the degree-60
field the two input-polynomial Sylvester matrix has rank \(n-1\),
where \(n\) is the sum of the two degrees: its determinant is
zero and its reduction at the good place has this rank.
Its normalized left null row is
\((1,w,w^2,\ldots,w^{n-1})\). A minor solving for the
last \(n-1\) entries with first entry 1 is invertible at
the selected place, since the modular null row is also a
point evaluation. Cramer's rule therefore expresses the
exact \(w\) in the localized coefficient ring of the
simple specified residue and reduces it to the witnessed
modular value. The guarded formula for \(u\) and the exact
mesh polynomial similarly reduce. On the quotient by the
remaining cubic (divide by its unit leading coefficient),
multiplication by the last gate has a determinant nonzero
modulo 19, by its modular gcd. That determinant is nonzero
over the characteristic-zero field. Thus *no* remaining
node can pay the gate at any real embedding or remaining
branch. No inference is made from a single modular collision.

This closes the **on-mesh** \(a\), \(I_aJ=0\) release for all
regular physical folds and the stated genuine cubic word
span. Zero scalar masses, lost lower reverse rank,
\(r=3e/2\), or a different \(J\) are separate. An off-mesh
pilot gives three-atom RHS sums instead of the first two
two-atom ratios and is not excluded here.

Run `python3 -B verify.py && sha256sum -c MANIFEST.sha256`
with SymPy and python-flint. The replay checks the true
old forward span and released primitive rank, derives
the exact factor degrees, tests the exact quartic gcd,
and verifies both nonsingular finite-place cubic obstructions.
