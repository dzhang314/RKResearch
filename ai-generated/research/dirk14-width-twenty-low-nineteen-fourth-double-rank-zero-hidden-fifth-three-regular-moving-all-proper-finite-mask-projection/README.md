# Two genuine first-clean masks give a finite moving all-proper projection

**Scope and result.** In the original real ordinary width-twenty DIRK14
[regular chart](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md),
take the exact tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support and hidden cubic, with
\(m\) nonzero on every actual \(R\) clock. Restrict to three
**proper** ordinarily weighted non-Gauss exterior cleans and
\(\lambda\ne0\). The two genuine masks at the first proper clean
force the parameter to belong to a finite set, even in the
scalar polynomial system alone. They also force an explicit
orbit-size cap at every candidate. No candidate is enumerated
or excluded here, and the moving weighted-origin allocation
is not covered.

## 1. Two true primitives

Let \(a\) be the clock of the first physically proper clean
and \(t,u\) those of the two later true cleans. All three
clocks are distinct and nonzero. Use the normalized shifted
Legendre polynomials \(L_i\) and
\[
 H=(L_6+L_7)/X,\qquad W_\lambda=H-\lambda L_7,\qquad
 B=(X-a)(X-t)(X-u).
\]
The nominal \(XW_\lambda\) vanishes at the three clean labels;
as these are nonzero, \(B\mid W_\lambda\). The regular profile
after nonzero scaling of its true \(v\in F_4\) is
\[
 m(C)v=G(c)\ \hbox{on }R,\qquad G=XW_\lambda/B .
\tag{1}
\]
Since \(\lambda\ne0\), \(W_\lambda\) has degree seven,
so \(G\) has degree five and \(XG\) degree six.

For \(j=0,1\), the genuine mask
\(U_j=(X^jG)(c)-m(C)C^jv\) has grade at most \(5+j\)
and scalar model \(X^jG\); the subtracted field is pure of
grade at most \(5+j\) since \(m\) is affine. It vanishes on
all \(R\) by (1), including raw 7. The literal first value is
also zero: it lies in \(R\) here, and \(XG(0)=G(0)=0\)
also follows from the factor \(X\) and the proper hull.
The [tied-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md)
puts the first proper clean at real raw 8, with its actual
diagonal and pure-axis tap \(A_{8,8}=A_{8,s}=0\).
The only other exterior possible inputs are \(t,u\), both
physically later. Thus the actual \(AU_j\) read at raw 8
is zero. Its scalar primitive error is in \(F_{6+j}\),
which vanishes at this true exterior clean. We obtain
\[
                    \int_0^a G(X)\,dX
            =       \int_0^a XG(X)\,dX=0 .
\tag{2}
\]
This proof does not assign a sign, interval, or numerical
ordering to the three observed proper clocks.

Fix \(a,t\) in the scalar model and let
\(Q(X)=W_\lambda(X)/((X-a)(X-t))\), degree five, leader
\(q_5=-\lambda\,[X^7]L_7\ne0\) and next coefficient \(q_4\).
Define the polynomial
\[
 P_{a,t}(Y)=\int_0^a
       \left(X^2-\frac{2a}{3}X\right)\frac{Q(X)-Q(Y)}{X-Y}\,dX .
\]
The difference quotient is polynomial. With \(Q(u)=0\),
(2) gives \(P_{a,t}(u)=0\). The coefficient of \(Y^4\)
is zero, since \(\int_0^a(X^2-(2a/3)X)=0\).
The coefficient of \(Y^3\) comes from \(q_5X+q_4\)
in the difference quotient, so the \(q_4\) contribution
also drops out, and the coefficient is exactly
\[
                   q_5(a^4/4-2a^4/9)=q_5 a^4/36\ne0.
\]
Thus \(P_{a,t}\) is a cubic over \(\mathbb Q(\lambda,a,t)\).
In particular the root \(u\) has at most three conjugates
under automorphisms of the nominal splitting field fixing
\(\lambda,a,t\). This uses **both** paid primitives.

## 2. The generic seven-root action is 3-transitive

Let \(d\) be an indeterminate and work with \(W_d=H-d L_7\).
The polynomials \(H,L_7\) are coprime: a common root would
also be a root of \(L_6= XH-L_7\), whereas consecutive
Legendre polynomials have no common root by descending the
three-term recurrence to \(L_0=1\).
A nontrivial factorization of the linear-in-\(d\) expression
in \(\mathbb Q[X,d]\) would require a nonunit factor
independent of \(d\), which would divide both \(H,L_7\).
Thus \(W_d\) is irreducible in that bivariate polynomial ring
and over \(\mathbb Q(d)[X]\) by Gauss's lemma. It is separable
of degree seven. Its global Galois action over \(\mathbb Q(d)\)
is therefore transitive.

Let \(K\) be the splitting field of \(H\). The
[fixed-H field calculation](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-fixed-H-weighted-origin-mask/README.md#2-a-local-5-cycle-acts-on-the-six-roots-of-h)
proves that \(H\) has six simple roots and their Galois action
over \(\mathbb Q\) is 2-transitive. At \(d=0\), each such
root lifts uniquely to a power series in \(K[[d]]\) solving
\(W_d=0\), by Hensel lifting at a simple root. These six
bounded roots are distinct, and their monic linear product
divides \(W_d\) over \(K((d))\). The remaining linear factor
gives a seventh Laurent-series root. The sum of the seven
roots is minus the degree-six coefficient divided by the
leader of \(W_d\), and hence is
\[
           \frac{[X^6]H}{d[X^7]L_7}+O(1)
\]
with nonzero pole coefficient. The bounded six-root sum
cannot cancel it, so only the seventh root has a pole.

Every automorphism of \(K/\mathbb Q\) acts on \(K((d))\)
coefficientwise, fixes \(d\), permutes the six series as on
their constant terms, and fixes the unique pole root.
It restricts to the embedded splitting field over
\(\mathbb Q(d)\), faithfully because fixing all six series
fixes their constant terms. Thus the stabilizer of the pole
root in the generic group contains a 2-transitive subgroup
on the other six. Combined with transitivity of the whole
seven-root group, this gives 3-transitivity: move the first
coordinate, then use the corresponding stabilizer to move
the ordered remaining pair.

## 3. Algebraicity and finiteness of the scalar system

If an actual real \(\lambda\) in (2) were transcendental,
the identification \(d\mapsto\lambda\) would give the same
Galois action on \(W_\lambda\) over \(\mathbb Q(\lambda)\).
In a 3-transitive seven-root action, fixing the ordered
pair \(a,t\) leaves a transitive orbit of five choices for
\(u\). Applying this stabilizer **only to the scalar**
equality \(P_{a,t}(u)=0\) would force five distinct roots
of that cubic. This contradiction shows \(\lambda\)
is algebraic. No conjugation of tableau coefficients is
used, and conjugate roots need not correspond to physical
tableaux.

In fact the argument does not assume tableau existence once
(2) is imposed. Consider the real polynomial system on
\((\lambda,a,t,u)\) with \(\lambda a t u\ne0\) and distinct
\(a,t,u\), all three roots of \(W_\lambda\), and the two
integrals (2) imposed as equations. Long division of
\(W_\lambda\) by the monic \(B\) gives a quotient with
coefficients polynomial in \(\lambda,a,t,u\), exact on
those root guards. Thus both integrals, computed termwise
to \(a\), are rational-coefficient polynomials in those
variables. This scalar system is semialgebraic, and the
preceding cubic argument applies to **each** of its points.
Its projection to \(\lambda\) is semialgebraic by
Tarski--Seidenberg and contains only algebraic real
numbers. A semialgebraic subset of the real line is a finite
union of points and intervals; hence the projection is
finite. This does not give an explicit list, rule any
candidate out, or show the projected set is empty.

## Verification

The three pinned written inputs pay the original mask ingress
and the six-root action used for specialization. No
role evaluation or numerical replay was run.
