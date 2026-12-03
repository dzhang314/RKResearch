# Characteristic-zero exit for the seven-contrast nine-pool chart

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen and \(f_7=7,\ f_8=10\) in rooted grades (tree size
minus one). Suppose its reflected quadratic seed has exactly
seven numerical labels and the actual quartic generator has
seven numerical contrasts. The [direct characteristic-103
proof](../erk16-width25-seven-seeds-seven-contrast-nine-pools-103/README.md)
earns all of the following in original coordinates: blind
rank three, a true contrast origin, six distinct internal
forward contrast clocks, a genuine grade-four mask, and
eight or nine nonzero signed \(yb\)-pools. Eight pools already
fail in characteristic zero by that proof's fixed-grid branch.
**Nine pools also fail over any characteristic-zero field**, by
the following separate specialization audit. No claim about a
rank-four blind carrier or a new stage floor is made.

## 1. Scalar system and divided rows before specialization

For nine pools, let \(F\) be the degree-eight monic hull after
removing the true contrast origin at \(X=0\). It is in the beta
pencil
\[
       F=XB+\mu B+\eta A,\qquad A=J_6,\quad B=J_7
\]
of the monic Jacobi polynomials for weight \(X(1-X)\).
Write \(u,z\) for the first and last nonzero original contrast
clocks, and \(\ell,r\) for the next after \(u\) and previous
before \(z\). The six distinguished roots
\(u,z,\ell,r,m_1,m_2\) are all originally distinct and
outside \(\{0,1\}\), where \(m_i\) are the two seed-only roots.
The two remaining roots of \(F\) are not distinguished here.
The actual quartic-or-lower \(q\ne0\) contains the two missing
factors \(X-m_i\). It satisfies the true first two primitives
against \(X,X^2\) at \(u\), the last two against \(1-X,(1-X)^2\)
at \(z\), and the actual left and right inner masks
\(X(X-u)\) at \(\ell\) and \((1-X)(z-X)\) at \(r\).
These original equations and their exact grade costs are
the stated inputs of the pinned direct scalar proof.

For clarity, at a forward outer mark \(a\), the two unmasked
equations are equivalent before specializing to
\[
 q(Y)=\sum_{j=2}^4 q_j S_j(Y;a),\qquad
 \begin{cases}
 S_2=Y^2-6aY/5+3a^2/10,\\
 S_3=Y^3-6a^2Y/5+2a^3/5,\\
 S_4=Y^4-8a^3Y/7+3a^4/7 .
 \end{cases}
\]
They solve for the constant and linear coefficients.
The normalized inner read at \(b\), when it is present in
that orientation, is \(\sum_j q_j U_j(a,b)=0\), where
\[
 \begin{split}
 U_2&=b/5-3a/20,\\
 U_3&=b^2/6+2ab/15-a^2/5,\\
 U_4&=b^3/7+5ab^2/42+2a^2b/21-3a^3/14 .
 \end{split}
\]
Indeed the actual inner primitive of \(S_j\) is
\(b^2(b-a)^2U_j\), so the division uses only the actual
nonzero separated clocks before specialization.
Use the same equations for \(q(1-Y)\) with
\(a=v=1-z,\ b=1-r\) in the reverse orientation.
All constants are integral at \(103\).
The original replay's cofactor vector divided by \(uv\)
is exactly the cofactor for these four normalized outer
rows up to a constant unit. In each orientation the old
unmasked rows after the division by the two endpoint powers
are the solved rows multiplied by the constant/linear
matrix with determinant \(a/72\); the reversed polynomial
basis change is also invertible. The original inner
cofactor polynomials similarly are the normalized \(U\)-reads.
Thus this normalization earns both sets of equations when
marks become endpoints or collide after reduction.

All necessary scalar equations and inequations are rational
polynomial conditions. Encode the nonzero projective fit,
distinct root roles and other original guards by inverses.
If a solution exists in a characteristic-zero field, choose
one over \(\overline{\mathbb Q}\) by the weak Nullstellensatz.
Take a valuation over \(103\) on a number field containing
the solution and the eight roots. Multiply the quartic by
a scalar so that its coefficients become integral with
a unit among them. We will not suppose that \(F\) is integral.

## 2. Integral beta pencil, allowing every collision

If \(\mu,\eta\) are both integral, all roots of the monic
\(F\) are integral. The divided two marked factors and both
missing factors therefore persist with multiplicity after
reduction. The finite proof may use the rows divided above,
even if a reduced marked node is an endpoint.

In the special fibre apply the evaluation at \(u\) and the
divided evaluation difference from \(u\) to \(z\) on
\((A,B,XB)\). At \(u=z\) the latter is the derivative
because the marked pair divides \(F\). These evaluations
are independent except when \(u,z\) are distinct \(B\)-roots.
Indeed for distinct nodes this is the usual comparison of
the last two coordinates using \(A,B\) coprime. For a
collision with \(B(u)\ne0\), the \(XB\) derivative gains
the first term \(B(u)\) relative to \(uB'\). If \(B(u)=0\),
then \(A(u)\ne0\) and \(B'(u)\ne0\) instead.
These exact squarefreeness and coprimality checks are in the
replay.

In the independent case the same polynomial cross product
of the direct proof represents \(F\), with its leading
coefficient \(\nu\ne0\) (the degree is eight). The same
two missing-root resultant coefficients and two normalized
inner resultants must vanish on the divided degree-six
hull \(W\). Having a missing divisor of degree two
makes the resultants' constant and linear coefficients
zero even if the two missing values coincide. A zero
cofactor also makes all four necessary equations vanish.
Projected and specialized gcds after dropping **only**
\(\nu=0\) retain the seven previous pairs plus
\((u,v)=(1,1)\). The earlier 105 missing-root rank tests
eliminate the seven pairs. At the new pair the degree-six
divided hull is separable, and all fifteen additional
geometric missing pairs have full rank on the normalized
outer kernel. We did not remove \(u=0,1\), \(v=0,1\),
or \(u=z\) by assumption.

In the dependent case the special \(F=B(X)(X-\lambda)\),
and the two distinct marked \(B\)-roots are already removed.
Allocate the remaining factor \(X-\lambda\) to one labelled
root role, counting multiplicities even if \(\lambda\) equals
a \(B\)-root, a marked root, or an endpoint. If so allocated to
a missing role, the other missing and both inner roles belong
to three distinct remaining \(B\)-factors. Otherwise both
missing and at least one inner role belong to distinct such
factors. Those chosen \(B\)-roots are all different from
the outer marks and from the endpoints. The old \(2520+2520\)
geometric rank tests on precisely these necessary equations
therefore still apply. This proves the integral exclusion at
every valuation over \(103\).

## 3. Nonintegral pencil: one escaping root

Normalize the degree-eight homogeneous form of \(F\) by a
coefficient of least valuation. If \(\mu,\eta\) are not both
integral, its reduction is a combination of \(B,A\),
of degree seven or six in \(X\); the highest remaining
coefficient gives a unit. In a factorization of the
homogeneous form one can normalize each linear factor
individually to primitive coefficients. Their product
remains primitive because its reduction is a nonzero
product. An integral root gives its ordinary finite
reduction and a root of negative valuation gives the factor
at infinity. Thus a degree-seven reduction has exactly one
escaping root, and a degree-six reduction exactly two.
This statement counts multiplicity without any
simple-root assumption on the reduced degree-seven pencil.

In the one-escape case the finite part is
\(B+\kappa A\) up to a unit. If one outer mark escapes,
the two unmasked equations there force the reduced fit to
have degree at most two. In fact for \(s=1/a\) at an escaping
forward mark \(a\) the exact solved relations are
\[
 \begin{split}
 q_3&=-3q_2s-(15/2)q_1s^2-20q_0s^3,\\
 q_4&=(21/10)q_2s^2+7q_1s^3+21q_0s^4.
 \end{split}                                                   \tag{1}
\]
The reverse side has the same relations in \(q(1-Y)\).
Both missing roots are finite, so the reduced fit is a
quadratic. At the other finite mark it is proportional
to \(S_2(X;a)\) in that mark's orientation. The reflected
case is equivalent: the beta pencil is preserved by
\(X\mapsto1-X\), since the two monic Jacobi polynomials
have their degree parities under this reflection.

At a finite marked root \(a\) of \(B+\kappa A\) one has
\(A(a)\ne0\) by coprimality. The finite polynomial after
removing \(a\) is therefore proportional to
\[
           \frac{A(a)B(X)-B(a)A(X)}{X-a}.
\]
The missing quadratic, with full multiplicity including a
possible collision, would divide this polynomial. The two
univariate coefficients of its remainder on \(S_2(X;a)\)
have degrees \(12,11\) and gcd one at \(103\). This excludes
either outer escape.

For the other escapes both outer marked roots are finite.
The finite degree-seven polynomial is again proportional
to \(A(u)B-B(u)A\), where \(A(u)\ne0\).
After dividing by \(X-u\), divide by \(X-z\) with remainder
\(\rho\); thus \(\rho=0\) is necessary even at a double
marked root. Use the degree-five quotient against the
actual normalized fit and remaining inner port(s).
Call the constant and linear missing-root norm
coefficients \(R_0,R_1\), and the left and right inner
norms \(L,R\). The same fixed-degree/resultant arguments
as above apply, with the divided hull now of degree five.
If one missing root escapes, the reduction of the
homogeneous quartic has an infinity factor, so \(q_4=0\).
If one inner root escapes, its normalized \(U\)-row divided
by the cube of that escaping variable likewise yields \(q_4=0\):
\(U_4\) has leading coefficient \(1/7\), and both lower
degree terms drop. Call the top normalized cofactor \(C_4\).
At local rank loss all cofactors vanish, which is harmless
for these necessary equations.

The replay takes the gcd of the fixed \(v\)-resultants of
\(\rho\) against the following respective rows:
\[
\begin{array}{lc}
\text{escape at unused root} &(R_0,R_1,L,R),\\
\text{escape at missing root} &(C_4,R_0,L,R),\\
\text{escape at left inner root} &(C_4,R_0,R_1,R),\\
\text{escape at right inner root} &(C_4,R_0,R_1,L).
\end{array}
\]
The monic gcds are \(A(u)^8,1,1,1\) at \(103\).
The first is impossible since \(A(u)\ne0\), and the other
three are unconditional. A finite common \(v\) forces
these fixed Sylvester determinants to vanish even at
leading loss. This exhausts the one-escape boundary.

## 4. Two escaping roots

Now the finite part is \(A\). Its six roots are distinct
and outside \(\{0,1\}\) at \(103\). For an allocation of
the two escaping roots to any two of the eight original
labelled roles, each finite role therefore has a distinct
\(A\)-root. Keep the two normalized outer rows at each
finite outer mark, the normalized inner row at each
finite inner mark whose outer is finite, and all finite
missing evaluations. If an inner mark stays finite while
its outer escapes, divide the original masked primitive
by \(a b^2\) in that orientation. It reduces to the
unmasked normalized row \(\sum_j q_j b^j/(j+2)=0\);
the term with \(1/a\) drops. This is legitimate using the
actual nonzero \(b\) before specializing.
Cap the residual degree at two if an outer escapes by
(1), at three if an inner escapes with finite outer,
and at \(4\) minus the number of escaping missing roots,
by homogeneous divisibility. Taking all applicable caps
gives exactly the systems in the replay. Over the
degree-six geometric splitting field of \(A\), all
14,400 allocations and root assignments with at most one
outer escape have full column rank.

It remains to exclude two escaping outer marks.
Both missing roots are now finite and have different
\(A\)-residues. By (1) the reduced fit is exactly
quadratic, so choose \(q_2=1\), with \(q_0,q_1\) integral.
Set \(s=1/u\) and \(e=1/(1-z)\), both of positive valuation,
and write \(r_j\) for the coefficients of \(q(1-Y)\).
By (1), \(q_3=-3s+O(s^2)\), \(q_4=O(s^2)\),
so \(r_3=3s+O(s^2)\) and \(r_2=1+O(s)\).
The reverse counterpart of (1) first gives
\(v(e)=v(s)\) and \(e/s\equiv-1\).
Using its \(r_3\)-row again gives
\(e+s=O(s^2)\). Here \(O(s^j)\) means valuation at
least \(jv(s)\). Thus \(k=(e+s)/s^2\) is integral.

Substitute \(e=-s+ks^2\) into the reverse \(r_3\) and
\(r_4\) equations in (1) and use the exact forward
expression for \(q_3,q_4\). The rational polynomial
expansions checked in the replay give the respective
left-minus-right differences
\[
     \frac35(5k+6)s^2+O(s^3),\qquad
     \frac7{10}(6k+7)s^3+O(s^4).
\]
Their vanishing would force \(k\) to reduce simultaneously
to \(-6/5\) and \(-7/6\), which differ by \(1/30\).
Thus the two-outer escape is impossible as well.

The integral and both nonintegral boundaries are
exhausted: the original nine-pool chart fails over
every characteristic-zero field. To replay all the
additional exact checks, keep the pinned characteristic-103
packet as the adjacent sibling and run:

    python3 replay.py
