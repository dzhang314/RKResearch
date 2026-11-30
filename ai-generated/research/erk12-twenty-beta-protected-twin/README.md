# A protected rough-twin entrance with two independent primitive errors

There is an exact algebraic **19-stage strict real array** with
two independent nonlocalized size-six primitive errors. A real row
\(p\) pays **572 actual flat rooted conditions through eleven** for
the first Beta functional, and a nonzero terminal-live real row
\(\Theta\) kills **337 actual flat rooted profiles through ten**.
Flats here have no immediate child larger than five.
The physical flat ranks through sizes six to ten are
\[
                    13,\;14,\;15,\;17,\;18.
\]
The literal array does **not** pay the nonflat unary over the
size-six bush. Moreover, [the separate structural proof](CLOSURE.md)
excludes every guarded continuation with the genuine joint
\(p_{11},\Theta_{10}\) in this specific protected-twin geometry.
This is not an ordinary upper bound; the
[verified real upper is still 21](../erk12-twenty-one-real/README.md).

## The actual low bank

Use \(F_\bullet=\mathbf1\) and
\(F_{[t_1,\dots,t_s]}=\prod_j (|t_j| A F_{t_j})\), with nominal
\(c^{|t|-1}\), and write \(I f(X)=\int_0^X f\).
The six zero-output rough sites are physical
\(2,3,4,5,6,8\); there are thirteen distinct active scalar sites.

The following rows are given before a common scale \(e=2/7\).
The first four are
\[
 (),\quad (1/5),\quad (0,2/5),\quad
 (605/1372,-250/343,1375/1372).
\]
The third-order read at clock one, on those four donors, is
\(L=(13/60,0,25/132,98/165)\). Over the first five donors
\[
          B=(17/120,0,125/264,343/1320,1/8)
\]
pays ordinary order four. Physical rows 5, 6, 7 are
\(L,\,2B-L,\,B\), padded with zeroes where appropriate.
Rows 5 and 6 have the same clock and agree on the **actual**
primitives with child size at most three. Row 7 is their strict
incoming average, including its zero tap at column 6.
For any rooted derivative of size at most eight there is at most
one child of size at least four. Multiplying the remaining common
primitive factors therefore gives the **literal** identity
\[
                F_t(7)=(F_t(5)+F_t(6))/2 .
\]
Two size-four children first occur at size nine. Choosing the
same child at both positions whose primitive differs gives the
exact variance
\[
 F_{[u,u]}(7)-\tfrac12(F_{[u,u]}(5)+F_{[u,u]}(6))
        =-\tfrac14(4(AF_u)_5-4(AF_u)_6)^2\ne0 .
\]
The helper at position 8 is the strict degree-two interpolation
integral on old clocks \(0,2/5,5/7\) to \(4/5\), then scaled
by \(e\). The corresponding old columns already give the true
child profiles through size three. No output mass is assigned
to this helper or to the rough twins.

## An exact three-clock causal release

Let
\[
 R=X^6-\tfrac52X^5+\tfrac{25}{11}X^4
       -\tfrac{10}{11}X^3+\tfrac5{33}X^2-\tfrac1{132}X .
\]
This is the monic six-node left-Radau nodal for
\(\ell_1 f=\int_0^1(1-X)f(X)\,dX\):
the root zero and five strict positive, distinct simple roots
are certified by rational brackets, and \(\ell_1 X^jR=0\)
for \(0\le j\le4\).
We use an actual primitive correction
\[
 A_i F_t=\frac{c_i^{|t|}}{|t|}
         +\frac{R(c_i)}{F(c_i)}L_t(c_i)
        \quad\text{on each active row, } |t|\le5,
\]
where \(F\) is monic quadratic and \(L_t\) affine. All \(L_t\)
are zero through child size four, and the \(L_t\) for size five
span the full affine space. Thus these are two independent
physical correction profiles, not localized coordinate changes.

The actual old size-five donor rank is seven; adjoining the
five formal nominal coefficients raises it to ten. On a relation
whose old vector is zero, its nominal polynomial \(f\) vanishes
at the actual old active clocks \(0,e\). The rank calculation
then shows these nominal polynomials are exactly
\(X(X-e)\mathbb R[X]_{\le2}\).
Fix \(x=3/7,\ y=4/7\) as the next two active clocks.
For such an old-zero vector, its actual primitive output must
be zero at both \(e\) and \(x\). Its affine correction is therefore
the negative linear interpolant at \(e,x\) of \(F I f/R\).
For the two vectors
\(f_j=X(X-e)(X-x)X^j\), \(j=0,1\),
the next row must also be zero at \(y\). This gives the two
homogeneous equations
\[
 \frac{F(y)}{R(y)}I f_j(y)=
 \frac{x-y}{x-e}\frac{F(e)}{R(e)}I f_j(e)
 +\frac{y-e}{x-e}\frac{F(x)}{R(x)}I f_j(x).
\]
There is exactly one projective solution in \(F(e),F(x),F(y)\).
Converting it to monic quadratic yields
\[
           F=X^2-\tfrac{369381}{451283}X
                    +\tfrac{422242}{3158981}.
\]
At the subsequent active row, use
\(f=X(X-e)(X-x)(X-y)\). The required numerator
\(F I f-R L\), where \(L\) interpolates \(F I f/R\)
at \(e,x\), has the four known factors \(X(X-e)(X-x)(X-y)\).
Its remaining cubic, up to a nonzero constant, is
\[
 56162820X^3-122641659X^2+66921088X-5589528.
\]
Use the middle real root \(z\in(719/1000,720/1000)\).
The three disjoint signs identify it without a numerical fit.

These facts explain the construction; [prefix.py](prefix.py)
does not merely assume that the reduced gates suffice. It
solves the **actual** chronological systems over the cubic
field and re-evaluates every primitive for each of the actual
17 rooted child shapes through five. It checks the rank
increase to ten on the first eleven physical donors. The
remaining scalar rows can then use those eleven donors only:
each nominal coefficient vector and each of the two genuine
affine correction vectors belongs to their actual column
span and is solved exactly. All rows are strict.

## Exact real masses and a physical replay

Let \(\mu\) be the six-site left-Radau measure for \(R\).
Its degree-ten exactness follows from division by \(R\) and
the five vanishing moments. Its weights are positive because
each is the exact \(\ell_1\) of the square of its degree-five
cardinal polynomial. Define the finite functional
\(\psi(f)=\mu(f/F^2)\); the construction uses only evaluation
at the six reference sites, not integration through any
poles of \(F\). The reference function is calculated entirely
by polynomial inversion and reduction modulo \(R\).

The first five active clocks are \(0,e,x,y,z\). Add the four
clocks \(s+1/1000\) for \(s=e,x,y,z\), then \(-1,-2\); let
\(B_{11}\) be the nodal on these eleven sites. The last two
clocks are the roots of the monic quadratic \(J\) orthogonal
to \(1,X\) under \(\psi(B_{11}\,\cdot)\).
Every nonzero reference site sees all four paired factors
positive and no zero; the root at zero does not contribute.
This gives nonsingular moments, and the independently checked
rational brackets separate both last roots. Let \(N=B_{11}J\).
The cardinal weights \(\lambda_i\) of \(\psi\) at these
thirteen physical active clocks are exact through degree
fourteen: the two added degrees follow from
\(\psi(N)=\psi(XN)=0\). Set
\[
             p_i=F(c_i)^2\lambda_i,\qquad
             \Theta_i=F(c_i)/N'(c_i)
\]
on active rows and zero otherwise. Every active \(p_i,\Theta_i\)
is nonzero in the oriented real evaluation. The exact polynomial
remainder/trace arithmetic also checks every required divisor.

For flats through eleven there are only the nominal term,
terms \(C^j R(C)L_t(C)/F(C)\), and the size-eleven
products of two corrected terms. The exact \(\psi\) formula
pays all nominal terms by \(\mu\) and kills every term
containing \(R\). Through ten the flat numerator over \(F\)
has degree at most eleven, so the barycentric \(\Theta\) kills it.
The proof does **not** infer nonlinear equalities from a
rounded evaluation. Independently [flat.py](flat.py) evaluates
the literal strict rows in the cubic/quadratic quotient, grafts
a leaf at every vertex to enumerate all shapes, and tests each
flat by its actual primitive product. Within each size it
caches only products already proved identical at the active
sites. The checker also verifies the physical flat ranks and
the unit nonflat size-seven defect.

~~~sh
python3 -B flat.py
sha256sum -c MANIFEST.sha256
~~~

Python 3 and SymPy are required (tested with SymPy 1.14.0).
No executable binaries or rounded tableau inputs are used.
