# Six earlier signed rows force a four-dimensional fifth defect space

**Scoped result.** In the already specified real width-20, order-14
coprime \(z=2\) visible anchored \(M_6\) case with exactly six earlier
signed abscissae, no signed repeats of \(0,r\), and \(B(0)B(r)\ne0\),
the polynomial \(R_0\) of the [paired primitive proof][paired] has
degree **exactly six**. The actual fifth defect space therefore has
dimension four and equals \(U_f+\mathbf f\mathcal P_1(C)\).
In the hard three-weight alternative only, both pure coordinate axes
precede the second actual nonzero-\(\mathbf f\) row at a distinct
abscissa. In particular the proper clean stage is physical row 11
in that alternative.

This excludes the low-leading-coefficient fork and locates the clean
row. It does not exclude the remaining \(n=6\) cell, say that any
tableau realizes it, or change the unrestricted real 20–21 interval.

## Eliminate the shared quadratic on the low-leading-coefficient fork

Retain the definitions \(N,H,G,R_0,R_1\) and the two true
grade-six prefix relations in [the paired primitive proof][paired].
Its fourth equation has a correction by \(H\):
\[
 R_1=XR_0-\frac{[X^6]R_0}{[X^7]H}H,\qquad
 JR_0(r)=JR_1(r)=0 .
 \tag{1}
\]
Suppose \([X^6]R_0=0\). Then, and only then for this
fork, \(R_1=XR_0\). The endpoint zeros and the two
moments imply that \(R_0\) is \(X(X-r)\) times a cubic of
degree at most three orthogonal to affine polynomials for the
weight \(X(r-X)\) on \([0,r]\). We have \(R_0\ne0\):
at \(\tau\) the true anchor condition and \(N=P L_0-BR_0\)
give \(N(\tau)=R_0(\tau)(P(\tau)\xi/\eta-B(\tau))\ne0\).
Write
\[
 \begin{aligned}
 S_2(X)&\coloneqq X^2-rX+r^2/5,\\
 S_3(X)&\coloneqq X^3-\tfrac32 rX^2+\tfrac9{14}r^2X-\tfrac1{14}r^3,\\
 R_0(X)&=X(X-r)(aS_2(X)+bS_3(X)).
 \end{aligned}\tag{2}
\]
To see these span the two-dimensional space, substitute
\(t=2X/r-1\). The weight is proportional to \(1-t^2\);
the respective monic polynomials in \(t\) are \(t^2-1/5\)
and \(t^3-3t/7\). In particular \((a,b)\ne(0,0)\).

Let \(y\) run through the five proper \(D\)-roots other than \(r\)
and \(\lambda_y\) be the reciprocal derivative of their monic hull.
The paired primitive proof pays **all four** equations using
\(j,k\in\{0,1\}\) for one nonzero quadratic-or-lower polynomial
\(w\). It gives a nonzero kernel to
\[
 \left[\sum_y \lambda_y y^{\,k+\ell}\frac{JR_j(y)}{G(y)}
       \right]_{\substack{(j,k)=(0,0),(0,1),(1,0),(1,1)\\
                           \ell=0,1,2}} .
 \tag{3}
\]
Both three-row minors selected by the first two rows and one
of the last two rows must vanish. These are homogeneous cubics
in \(a,b\); their common-projective-zero test is now fixed data.

At the existing compatible place \(r\equiv228\bmod1361\),
the two cubics are
\[
 \begin{split}
 400a^3+67a^2b-235ab^2-20b^3,\qquad
 229a^3-498a^2b-540ab^2-61b^3 .
 \end{split}\tag{4}
\]
At \(b=1\) their Sylvester resultant is \(651\bmod1361\).
At \(b=0\) their leading coefficients are nonzero.
All integration and cardinal denominators are units at this
place. Irreducibility of \(D\) lets us choose such a place for
any proper \(r\); the row sums are independent of the order of
the remaining roots. Thus there is **no common projective
zero in characteristic zero**, without reducing \(a,b\)
or the actual tableau. This contradicts (3).
We conclude \([X^6]R_0\ne0\). In particular \(\int_0^r X R_0(X)\,dX\ne0\) in any survivor.

## Earn the actual fifth dimension from the prefix

The anchored band gives \(F_5\subseteq U_f+\mathbf h\mathcal P_2(C)\).
If \(\dim F_5=5\), this inclusion is equality. In the
physical prefix through the clean stage, quotient by the
restriction of \(U_f\) to that prefix, as in [the early grade-five
proof][early]. The raw coordinate space before quotienting has
one dimension per physical row. The quotient has dimension nine
from the six signed rows, the two cleans, and the one earlier
exceptional direction; this is not obtained by subtracting the
global dimension of \(U_f\) from the prefix length. Its true
grade-five span is proper because the clean diagonal is nonzero and the
actual first adjoint row annihilates that span. The six scalar
powers through degree five and the three directions from
\(\mathbf h\mathcal P_2(C)\) would be dependent. Hence
\(R(C)\mathbf1=L(C)\mathbf h\) on the quotient for a nontrivial
pair with \(\deg R\le5,\deg L\le2\).
At the six physically earlier signed abscissae, \(PL-BR\)
vanishes. It has degree at most six and therefore equals
a constant times \(N\). That constant is nonzero: a zero
difference would give \(R=PZ,L=BZ\), with \(\deg Z\le1\)
and \(Z(0)=Z(r)=0\). After normalization the relation
satisfies both clean anchor equations and the earlier
exceptional one. By uniqueness in the paired primitive proof,
\(R=R_0\), contrary to \(\deg R_0=6\). Thus \(\dim F_5\le4\).
It contains \(U_f,\mathbf f,C\mathbf f\). The latter two
are independent modulo \(U_f\) by evaluation at two distinct
signed rows where \(P\ne0\). There are at least two such
rows among the six, since \(P\) is quartic. This proves
\[
                         F_5=U_f+\mathbf f\mathcal P_1(C).
 \tag{5}
\]

## Physical consequence for the hard alternative

In the hard case every coordinate of \(U_f\) is supported
on an ordinarily unweighted, signed-zero pure axis: off-core
this is the coprime trace calculation, and at \(\tau\) it is the
[hard three-weight support theorem][hard]. Thus **two actual
coordinate axes** span \(U_f\). The anchored generator
\(\mathbf h\) is orthogonal to \(U_f\); since \(C\) preserves
\(U_f\) and \(B(C)\) is symmetric, \(\mathbf f=B(C)\mathbf h\)
is orthogonal to \(U_f\) too. In particular \(\mathbf f\) is
zero on both pure axes. There are at least two distinct earlier
nonzero-\(\mathbf f\) abscissae among the six signed rows alone.
Use the first two physical nonzero-\(\mathbf f\) rows at distinct
abscissae (including any earlier row at \(\tau\)) and denote
the later of those rows by \(i_2\). Neither is a pure axis, so
every member of \(U_f\) vanishes on both.

For any pure axis \(\mathbf e_i\) strictly after \(i_2\),
the genuine \(A\mathbf e_i\in F_5\) has zero entries at these
two earlier rows. Since the invariant part is zero there
and both have nonzero \(\mathbf f\), its affine head in (5)
is identically zero. It is therefore in \(U_f\), supported
on pure axes at indices at least \(i\). The space spanned by
all pure axes strictly after \(i_2\) is thus \(A\)-invariant
and has zero output weights. Removing these coordinates
preserves every retained stage weight and elementary
weight by the lower triangular recursion. If any such
axis existed, removal and padding would give a forbidden
[19-stage real tableau][width19]. Hence both axes precede
\(i_2\), and are before \(r\).
The hard chronology has just its first exceptional
weighted row before \(r\); the other two are after.
The ten preceding physical rows are the six signed rows,
the clean origin, that earlier exceptional row, and both
pure axes. This proves the row-11 assertion without
sorting numerical abscissae. The argument about deleting
axes is not asserted for the standard weighted cases.

## Replay

Use the pinned mathematical inputs at SOURCE-REVISION.
Run python3 check_cubics.py with the pinned saturated
packet's check.py as its sole argument. It reconstructs
(4) by integral evaluation of (2)–(3), and checks the
fixed resultant with a six-row determinant. No candidate
tableaux or unknown values are enumerated. This is a
written proof with exact arithmetic, not a Lean theorem.

[paired]: ../dirk14-m6-coprime-six-paired-moments/README.md
[early]: ../dirk14-m6-coprime-early-grade-five/README.md
[hard]: ../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-order/README.md
[width19]: ../dirk14-width-nineteen-original-complete-audit/README.md
