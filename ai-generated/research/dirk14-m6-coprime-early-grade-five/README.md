# The grade-five space restricts the earlier coprime DIRK14 placements

**Lemma.** In the real 20-stage order-14 \(M_6\) case of the
[late coprime theorem][late], the number \(n\) of distinct signed off-core
abscissae before the proper clean stage satisfies \(n\ge5\).
Thus together with that theorem \(n\in\{5,6\}\). At \(n=5\):

* If the unit has nonzero image in the earlier exceptional quotient,
  the earlier signed abscissae cannot include **both** \(0,r\).
* If the unit has zero image there, the earlier signed abscissae
  include **neither or both** \(0,r\), not exactly one. With both,
  at least two of the other three signed abscissae are in \((0,r)\).

Here \(r\) is the abscissa of the actual proper clean stage. Retain
all the conditions of the late theorem, including \(z=2\), visible cubic,
genuine anchored quartic and coprimality of its multiplier \(B\) with
the profile \(P\). This is a restriction on the original physical
prefix, not on a tableau obtained by deleting stages. It establishes
nothing about \(n=6\) beyond the existing bound. No equality for the
grade-five defect space is assumed.

## Why the grade-five span on the prefix is proper

Use the actual physical initial segment through the clean stage at
\(r\) and quotient its coordinate space by the restrictions of \(U_f\).
By [the earlier trace computation][late], there are \(n+3\)
coordinates in this quotient: the two cleans at \(0,r\), the
\(n\) distinct signed rows, and the one-dimensional earlier quotient
at the exceptional abscissa \(\tau\). Numerical overlap does not
identify two physical coordinates. Write \(\xi,\eta\) for the images
of \(\mathbf1,\mathbf h\) at the exceptional coordinate, as there.
The grade-four lift is \(\mathbf f=B(C)\mathbf h\). Set
\[
 \zeta\coloneqq B(\tau)\eta,\qquad
 N(X)\coloneqq\prod_{j=1}^{n}(X-x_j),
 \tag{1}
\]
where \(x_j\) are the earlier signed abscissae. Then
\(\zeta\ne0\) and \(P(\tau)\xi-\zeta\ne0\).
At the two clean coordinates \(\mathbf f\) vanishes; at a signed
coordinate it has the value \(P(x_j)\).

For the cropped matrix write \(\boldsymbol\gamma^\mathsf T\)
for its last row. The normalized scalar integration rule at \(r\)
is exact on inputs of grade at most six because \(F_7\) vanishes
there. If an input through grade five has scalar model \(R\),
its two evaluations under \(\boldsymbol\gamma^\mathsf T A\) and
\(\boldsymbol\gamma^\mathsf T(rI-C)\), with both matrices restricted
to the crop, are equal:
\[
              \int_0^r JR(X)\,dX=\int_0^r(r-X)R(X)\,dX .
\]
Thus the difference row annihilates the grade-five span of the
crop. Its last entry is \(\gamma_r^2\), since the last clock is \(r\)
and the cropped matrix is lower triangular. The clean diagonal
\(\gamma_r=JK_r(r)\ne0\) by the [fixed-cardinal certificate][saturated].
The row is nonzero and kills every restriction of \(U_f\subset F_4\).
So the grade-five span is proper **also in the quotient**.

## The first count and the two possible endpoint repeats

If \(n\le4\), take the span of the six quotient generators
\(\mathbf1,C\mathbf1,\ldots,C^4\mathbf1,\mathbf f\).
Suppose they are independent. Their span plus its \(C\)-image lies
in the proper grade-five span, hence has dimension at most six.
So it is \(C\)-invariant. Polynomial spectral projections of \(C\)
would then recover every coordinate: a singleton clock is covered
by the unit (or by \(\mathbf f\) at \(\tau\) if \(\xi=0\)), and at
either repeated endpoint \(0\) or \(r\) the unit and \(\mathbf f\)
separate the two coordinates because \(P(0)P(r)\ne0\).
This contradicts properness. Therefore there is a relation
\(R(C)\mathbf1-L\mathbf f=0\) in the quotient with \(\deg R\le4\)
and \(L\) constant, not both zero. Here \(R\ne0\) by \(\zeta\ne0\);
the two clean coordinates give \(R(0)=R(r)=0\).
Correct the relation by a vector of \(U_f\) to vanish on the
actual prefix. Multiply it by \(R(C)/[C(C-rI)]\), meaning evaluation
of the **polynomial quotient** \(R(X)/[X(X-r)]\) of degree at most
two, not inversion of a matrix. Applying \(A\) and evaluating
at \(r\) requires
\[
              \int_0^r X(X-r)\bigl(R(X)/[X(X-r)]\bigr)^2\,dX=0 .
\]
This is impossible by strict negativity. Consequently \(n\ge5\).

For \(n=5\), the eight quotient generators through \(C^5\mathbf1\),
\(\mathbf f,C\mathbf f\) are dependent by properness. Thus
\(R(C)\mathbf1=L(C)\mathbf f\) on the quotient for a nontrivial
pair of polynomials with \(\deg R\le5,\ \deg L\le1\).
At the five distinct signed abscissae \(LP-R\) vanishes, so it
is a multiple of \(N\). The multiple is nonzero: otherwise
\(R=LP\) and the two clean equations would force both roots of
\(L\) at \(0,r\). Normalize to \(R=LP-N\). At the three
anchor abscissae the affine polynomial \(L\) satisfies
\[
 (L(0),L(r),L(\tau))=
 \left(\frac{N(0)}{P(0)},\,\frac{N(r)}{P(r)},\,
       \frac{\xi N(\tau)}{\xi P(\tau)-\zeta}\right).
 \tag{2}
\]
Here \(N(\tau)\ne0\). Exactly two of these three values cannot
vanish, since the abscissae \(0,r,\tau\) are distinct. This proves
the assertions about overlap at either endpoint. When all three
values vanish we have \(R=-N\). Lift this prefix relation by \(U_f\);
multiply by any polynomial of degree at most one and use the
grade-seven primitive rule at \(r\). The polynomial
\(S=R/[X(X-r)]\) is orthogonal to degrees zero and one for
the positive weight \(X(r-X)\) on \((0,r)\). It has at least two
distinct sign-changing zeros there: otherwise multiplying by the
constant or linear polynomial with exactly its interior sign
changes as zeros makes the integral nonzero. These zeros are
among the other three earlier signed abscissae.

**The two endpoint restrictions for the coupling.** The actual
\(z=2\) band gives \(\mathbf b\odot\mathbf h\in U_r+\mathbb R\mathbf q\).
Comparing \(\mathbf b\odot\mathbf f=\mathbf d\odot T(\mathbf c)\)
on the distinct off-core signed labels, with \(\mathbf d=\alpha\mathbf q\)
there for \(\alpha\ne0\), shows that \(T\) is a scalar multiple of
\(B\). If \(T\not\equiv0\) and \(T(0)=0\), a signed row at zero is
individually impossible since \(B(0)=0\) while \(P(0)\ne0\).
The argument at \(r\) uses \(T(r)\) and \(P(r)\) separately.
No such inference is drawn from \(T\equiv0\).

This is a written local consequence of the existing exact inputs.
No new arithmetic, Lean result, or unconditional bound is claimed.
The real DIRK14 interval remains 20–21.

[late]: ../dirk14-m6-coprime-late-shared-determinant/README.md
[saturated]: ../dirk14-m6-saturated-shared-cardinal-proof/proof.md
