# Source-only global simple-good route

This is the necessary-equation argument a future CRT screen
would use. It does not use results of the proposed four-value
pilot and does not authorize an interpolation, factor-field
computation, or tableau exclusion.

## 1. Degree and reconstruction of role coordinates

With \(q_i=R_i/B_{\sharp,i}\) as in the structural
norm, the four separate clock degrees are bounded by
\(40,20,23,23\) in \(r,u,a,b\); these follow from
the sharp raw resultant degree and the extra clock factors
of \(B_\sharp\). Each \(q_i\) is polynomial over the
same fixed-denominator ring \(S\). The unordered pair can
be exchanged in \(q_i\) and in each weight
\(g_i=1,r,u,a+b,ab\). Hence
\[
      S_g(T)=\sum_i g_i\prod_{j\ne i} q_j
\]
is a symmetric polynomial over \(S\) in the seven hull
roots. Substitution of the monic hull elementary
symmetric coefficients shows it belongs to \(S[T]\).

At parameter infinity one root is at most linear and
the other six stay bounded. The exceptional root occurs
as \(r\) in 60 roles, as \(u\) in 60, and in an
unselected pair in 120. Omitting any one role factor
cannot increase the bound \(60(40+20)+120(23)=6360\),
and even \(ab\) has at most one unbounded factor.
Thus \(\deg S_1\le6360\) and each other degree is at most
6361. No assertion of attainment is needed. The same
proved cubic grid and exact dual transforms can reconstruct
\((T^{19}-T)\bar S_g\), of degree at most 6380,
using the 2280 nonprime cubic representatives and their
conjugates plus the 19 prescribed zeros of the product.
On exactly that grid each \(q_i\) is a unit by the
already verified clock and pair-resultant checks, so the
evaluation \(\mathcal N_\sharp\sum g_i/q_i\) is valid.
No division is made on a prime-field or repeated hull
fiber. Exact monic division, independent re-evaluation
and explicit degree and fixed-field checks would remain
mandatory for each of the five actual interpolants.

Let \(G\) be the multiplicity-one, square-free
**clock-good** part of \(\bar{\mathcal N}_\sharp\),
of degree 4788 in the verified census. Put
\(A=\mathbb F_{19}[T]/G\). Chinese remaindering describes
this ring as the product of the irreducible factor fields,
but there is no need to find those factors. At any
geometric root \(t\) of \(G\), all simple hull roots lift
formally near \(t\). The denominator \(B_\sharp\) is
a unit at every role in this lift. The product of the
420 role quotients has order one, so exactly one
role \(i_*\) has zero quotient at \(t\).
Consequently
\[
     S_1(t)=\prod_{j\ne i_*}q_j(t)\ne0,\qquad
     S_g(t)/S_1(t)=g_{i_*}(t).
\]
Thus the common denominator \(S_1\) must be a unit in
\(A\); check by gcd with \(G\), and stop with the exact
offending factor if that fails. The four ratios recover
\(r,u,\sigma=a+b,\pi=ab\) over \(A\).

Verify in \(A[X]\) that the chosen quartic divides
the monic hull exactly:
\[
  W^{\rm mon}_T=(X-r)(X-u)(X^2-\sigma X+\pi)Q(X)
\]
with \(Q\) monic cubic and no remainder. Also check all
individual units needed by the good clocks: \(r,u,r-u,\pi\),
the pair discriminant \(\sigma^2-4\pi\), and
\(r^2-\sigma r+\pi,\ u^2-\sigma u+\pi\).
These follow pointwise from the proven distinct nonzero
clock roots. Gcd with \(G\) tests each unit without
assuming the ring is a field.

## 2. Descent through only a quadratic role algebra

For \(a,b\) use the free rank-two algebra
\(B=A[Y]/(Y^2-\sigma Y+\pi)\), with \(a=Y,b=\sigma-Y\).
The verified discriminant makes it separable on each
component. Its involution exchanges \(a,b\); every
invariant belongs to \(A\), since in the basis \(1,Y\)
invariance gives \(2\) times the \(Y\)-coefficient zero.
A proposed inverse in \(B\) is justified by checking
that its quadratic norm to \(A\) is a unit; multiplying
by its conjugate and dividing by the norm then suffices.

Build the original homogeneous \(M,F\) by their
polynomial formulas, symmetric in \(a,b\), and check
their \(Y\)-coefficients vanish. To build \(K\), use the
same exact complementary-cubic multiplication
determinant and monic division as the fifth proof.
If using the old \(\mathscr D\)-cleared Hermite normals,
\(\mathscr D=(abu(a-b)(a-u)(b-u))^3\), their
common scalar multiplies each affine fifth factor once.
The cleared determinant is therefore \(\mathscr D^3\)
times the determinant with the ordinary normals.
This scalar is a unit in \(B\) by the checked distinct
nonzero clocks. Divide by it and verify that \(K\)
has zero \(Y\)-coefficients: the ordinary formula is
invariant under swapping the pair. Equivalently use
ordinary unit-denominator Hermite normals at the outset.
All primitive polynomial denominators are fixed
indices through eight. There is **no** inversion of
a diagonal-dependent guard, a leading cubic coefficient,
or a potential fifth root value. If any exact quotient,
unit or descent check fails, diagnose it rather than
drop the component.

## 3. CRT rank diagnostics and exact projective exclusion

Use homogeneous degree-three forms \(M,F,K\)
in coordinate pair \((d_0,d_1)\). Order the degree-five
target basis as \(d_0^{5-j}d_1^j\), \(0\le j\le5\).
The pair matrix \(L\) has six columns, the products
of \(M\) and \(F\) by \(d_0^2,d_0d_1,d_1^2\).
At every factor field of \(A\), it has rank exactly five.
Indeed its determinant has order one in the formal
parameter lift, and any specialization corank \(k\)
contributes at least \(k\) to the vanishing order.
Equivalently the pair has a single degree-one common
factor, finite or at infinity. This cannot rely on
witnessing one fixed invertible minor in \(A\).

Computational diagnostics are \(\det L=0\) in \(A\)
and that the gcd of \(G\) with all \(36\) lifted
\(5\times5\) minors is \(1\). Coefficient representatives
modulo \(G\) give the same gcd irrespective of the
lifts. These predicates give rank five in **every**
component without dividing by any pivot minor. A
failure is an audit blocker and not an exclusion.

Now replace each of the six pair columns in turn by each
of the three analogous columns from \(K\), making
18 determinants. At any factor field, some five of the
original columns span \(\operatorname{im}L\).
The replacement determinants vanish all together exactly
when all three \(K\)-columns belong to \(\operatorname{im}L\).
That image is the degree-five hyperplane of forms
vanishing at the pair's common projective point:
evaluation at that point is a nonzero linear functional
and the image already has codimension one. Since at
least one of \(d_0^2,d_0d_1,d_1^2\) is nonzero
at every projective point, all three \(K\)-multiples
vanish exactly when \(K\) itself does. This argument
covers a zero fifth cubic, natural degree loss, and \(d_0=0\)
(diagonal infinity) without affine coordinate choices.

The gcd of \(G\) with the 18 lifted determinants is
therefore the exact survivor part of \(G\) for the
three necessary equations. A unit gcd excludes all
simple nonzero square-free clock factors in this
scoped chart; a nonunit gcd lists only necessary
residues and gives no lift or tableau. No
actual-nonzero guard is assumed to stay nonzero
after reduction. The repeated-good layer and the
zero-clock/coalescent factors are **not** in \(A\)
and remain open for this route, whether or not a
division happens to be possible there. If one later
uses this to bound the remaining algebraic parameter
degrees, the monic actual minimal polynomial divides
the monic 19-integral norm and reduces to factors
supported on the retained residue set: any factor of
its reduction is realized at some place by lying over
from \(\mathbb Z_{(19)}[\theta]\) to its integral closure.
Retain multiplicities in that computation. No such
global update is made by the small value pilot.
