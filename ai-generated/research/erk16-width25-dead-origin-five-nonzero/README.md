# Five nonzero contrast clocks: an original dead-origin repair

In the original strict width-25 ordinary order-sixteen chart,
assume \(f_8=10,\ f_7\le8,\ f_5=5,\ f_6=6\), positive fifth
fit rank and blind rank three. If the actual quartic generator
has exactly **five numerical contrast labels and none of them
is zero** in forward orientation, then the chart is impossible
over every field of characteristic zero, and also over every
field of characteristic \(103\). The physical origin may have
\(d_o=b_o=0\); this proof earns its forward stops without
assuming the origin in contrast. Repeated physical contrast
rows are allowed. No conclusion in other positive
characteristics or for unrestricted width 25 is made.

## 1. Original inputs despite the extra physical origin

Use the true grade-four pair \(Q_\ast,P_\ast\) and compensated
forward column \(\theta=q(c)-w-g\), \(q(X)=Q_\ast(1-X)\), from
the first part of Section 4 of the
[original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md).
Only its construction and its exact grade-seven vanishing at
live zero-seed rows are needed, not its former origin claim.
The support of \(\theta\) is contained in the true contrast,
the actual terminal, and the possible extra original origin.
Indeed all physical seed and nonorigin blind values have been
removed. If a live zero-seed nonunit row is not in contrast,
then \(q\) vanishes there, and the pure part vanishes there as
well. At each actual contrast \(\theta_i=q(c_i)\ne0\).

Let \(u\) and \(z\) be the clocks of the physically first and
last contrast, respectively. They are nonzero and not one.
The true forward masks \(X,X^2\) kill all possible extra
support at the physical origin, whose clock is zero, before
the first contrast. The terminal cannot be a predecessor.
The grade-seven correction vanishes on the receiving
contrast, so these two stopped primitives are zero. In the
reverse direction the actual quartic/tertiary pair and full
\(E_8\) band give the two unmasked primitive ports at the last
physical contrast, as in the
[original fourth-mask proof](../erk16-paid-reflected-rank-two-fourth-mask/README.md).
They yield the four outer equations
\[
 I_{0,u}(Xq)=I_{0,u}(X^2q)=0,\qquad
 I_{z,1}((1-X)q)=I_{z,1}((1-X)^2q)=0.
\]
No inner stop is needed. In particular a repeated value of
\(u\) or \(z\) elsewhere in the physical sequence causes no
loss of one of these four earned stops.

Let \(Z\) be the monic quintic hull of the five **numerical**
contrast labels, so every physical contrast vanishes under
\(Z(c)\). The actual reflected moment law applied to
\(Z(X)X^j,\ 0\le j\le5\), gives
\[
                     I_{0,1}((1-X)qZ X^j)=0 .
\]
The maximum multiplier degree is ten. The original separate
costs \(4+10+2=16,\ 3+10+3=16\) prove the six equations,
with no seventeenth-order moment. Unlike the packet with a
numerical zero contrast, this weight is **\(1-X\)**, and
the hull already has degree five.

## 2. Distinct outer clocks: exact fixed-degree projection

When \(u\ne z\), let \(v=1-z\) and
\(Z_3=Z/((X-u)(X-z))\). The same normalized local
\(4\)-by-\(5\) matrix \(M\) as in the
[split projective filter](../erk16-weak-five-quartic-split-projective/README.md)
comes from the two changes of variable \(X=uY\) and
\(X=1-vY\); the divided powers of \(u,v\) are nonzero.
The actual coefficients of \(q\) and \(Z_3\) are nonzero
vectors. With \(\beta_j=1/((j+1)(j+2))\), the global
conditions are now the \(6\)-by-\(4\) Hankel system
\[
 D_j(q)=\sum_{i=0}^4 q_i
   \left(\beta_{i+j+2}-(u+z)\beta_{i+j+1}+uz\beta_{i+j}\right),
 \qquad H(q)_{a,b}=D_{a+b}(q).
\]
Thus \(Mq=0,\ H(q)Z_3=0\). The largest beta index is
fourteen, whose two denominator factors are fifteen and
sixteen. These are not the previous \(6\)-by-\(3\) minors.

Form the signed cofactor vector \(C\) of \(M\), divided by
\(uv\) exactly as a polynomial. If \(M\) has rank four, \(q\)
is proportional to \(C\). At lower rank \(C=0\), so the
fifteen four-row minors of \(H(C)\) still all vanish. The
replay checks the exact cofactor division and the integer
scaling units. It uses the three progressively weighted sums
of these minors, with weights \((k+1)^j\) for \(j=2,3,5\)
in lexicographic row-set order. Each sum has degree 28
in each variable. In each elimination variable take the
two fixed-degree-28 Sylvester determinants against the first
sum. If there is a common finite root the nominal determinant
vanishes even if the specialized leading terms vanish. The
arithmetic reconstructs the entire integer determinants by
the degree bound \(2\cdot28^2=1568\), samples at 0 through
1568, and two extra exact sample checks. When both degrees
drop the fixed determinant is zero; when only one drops,
the appropriate other leading power multiplies the ordinary
resultant. The even nominal degree makes the first-drop
sign positive. No generic-degree division is specialized.

All four determinants have degree 1120 and are exactly
divisible over the integers by
\[
 B(X)=(X-1)^{64}D(X)^{16},\qquad
 D(X)=(8X-5)(432X^6-1440X^5-160X^4+4840X^3
                         -6300X^2+3250X-625).
\]
Their quotient degrees are 944. In each axis the two
quotients reduce at 103 with degrees preserved and gcd one.
By Gauss's lemma, any nonconstant common factor over
\(\mathbb Q\) would have a primitive integer representative
whose leading coefficient is a unit at 103 (it divides the
respective leading coefficients), and would therefore survive
in the modular gcd. Hence there is no common factor over
\(\mathbb Q\). In characteristic zero or characteristic 103,
the exact determinant identities put both \(u\) and \(v\)
on \(D\), since both avoid one. The two axes are computed
separately; the asymmetric weight is not reflected to obtain
the second calculation.

## 3. Why the good place proves the characteristic-zero exit

Over \(\mathbb F_{103}\) the seven roots of \(D\) are the
distinct values \(19,32,36,59,64,65,68\), all outside
\(\{0,1\}\). The replay tests the original equations
\(Mq=0,\ H(q)Z_3=0\) at **all 49** pairs of these roots.
In the 42 one-dimensional \(q\)-kernels the Hankel matrix has
rank four. In the seven two-dimensional \(q\)-kernels its
fifteen minors on the affine projective line have gcd one,
and the remaining point at infinity has a nonzero minor.
Thus no geometric solution exists, over any extension of
\(\mathbb F_{103}\). This proves the distinct-outer case
directly in characteristic 103. The enumeration **includes**
the residue pairs \(u=36,v=68\) and \(u=68,v=36\) with
\(u=1-v\); their reference minors are 54 and 89. They cannot
be dropped when using 103 as a good place.

In characteristic zero the exact projection makes \(u,v\)
algebraic. A solution of the two polynomial matrix equations
over any field extension would, after fixing one nonzero
coordinate of each projective vector to one, also have a
solution over an algebraic closure of \(\mathbb Q(u,v)\) by
the weak Nullstellensatz. All finitely many coordinates then
belong to a number field. At a place over 103 the parameters
are integral, since the leading coefficient of \(D\) is a
unit. Their residues are among the seven split values.
Independently rescale each projective vector over the local
discrete valuation so that it is integral with at least one
unit coordinate. The equations \(Mq=0,\ H(q)Z_3=0\) are
separately homogeneous and have paid denominators. Hence they
reduce to a geometric solution at the prohibited good place.
The two vectors need not retain their leading coordinates, the
outer parameters can collide, and cofactor or Hankel degree
can drop. The proof uses the **original** projective equations
at the good place, covering all of those losses. It does not
infer an exclusion at arbitrary positive primes.

## 4. Shared actual outer clock

If \(u=z\), use the same normalized four outer rows, now with
\(v=1-u\). Their signed cofactors have a common factor
\(u(u-1)\); after its exact division the top cofactor is
\(1/259200\), so they give the one actual \(q\)-line. Write
\(Z=(X-u)Z_4\) with actual monic quartic \(Z_4\); no double
root of \(Z\) is asserted. The six global equations are now
a \(6\)-by-\(5\) Hankel system on \(Z_4\), with moments
\(I_{0,1}((1-X)(X-u)C(X;u)X^j)\). The first two five-row
minors have an exact nonzero rational resultant, with paid
denominator and residue 40 at 103. This excludes both
coefficient domains in this shared actual case as well.

In particular this independently repairs the remaining
dead-origin five-numerical fork of the
[origin-guard erratum](../erk16-width25-origin-guard-erratum/README.md)
when \(f_7=7,\ h=3\) and there are fifteen physical seed
rows, over characteristic zero and 103. The zero-numerical-
contrast-label subcase uses the separate zero-clock result.
The argument above is unaffected by the physical repeat
count in any admissible chart.

Run with Python and python-flint:

    python3 replay.py
