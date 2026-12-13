# Four ordinary weighted exterior clocks are impossible in the visible moving-\(q\) one-line core

**Exact scope.** Keep the [original one-line visible-off-core
cell](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md): real ordinary lower
triangular width twenty, order fourteen, original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal invariant \(U=\mathbb R u\) at the single forward
clock \(\tau\ne1\), and true \(M_2=\mathbb Rq\) with
\(q\notin U\). On \(H=\{i:c_i\ne\tau,\ q_i\ne0\}\) the
original cubic \(g=Ac^{\odot2}-c^{\odot3}/3\) is visible.
A clean in this proof is an **actual** ordinarily weighted
exterior raw \(i\) off \(\tau\), so \(c_i\ne\tau,\ q_i=0,\ b_i\ne0\).
We exclude exactly four such cleans. Together with the
earlier count this requires at least five, but does not
exclude this overall one-line visible cell.

## 1. Exact four-clean ingress and all non-ghost reductions

The preceding proof gives \(M_5=U\oplus q\mathcal P_3(C)\),
\(M_6=U\oplus q\mathcal P_4(C)\), a genuine cubic trace polynomial
\(P\ne0\) with \(g_i=P(c_i)\) on \(H\), and
\(b\odot g=qL(C)\) for \(\deg L\le1\). Write
\[
                         D(X)=(X-\tau)P(X).
\]
At the distinct weighted exterior clocks \(\mathcal C\), its
ordinary contrast is
\[
 \int_0^1 D(X)S(X)\,dX
      =\sum_{z\in\mathcal C} b_z D(z)S(z),\qquad \deg S\le9 .
\tag{1}
\]
This is the already paid original \(4+9\) ordinary and
\(1+1+9\) signed budget, not a pooled clock assignment.
Every off-\(\tau\), \(q\)-zero exterior coordinate axis is
in \(E_7\). At actual cleans \(F_6,F_7\) vanish, and a
clean with clock zero is literally first. All such exterior
axes with ordinary weight zero, except the literal first
if present, are genuine \(F_6\) axes.

For every scalar \(Q\in\mathcal P_2\) we can use the true column
\[
                  (D Q)(c)-(C-\tau I)Q(C)g .
\tag{2}
\]
Its grade is at most six: the scalar degree is at most six,
and the correction is pure of grade at most \(3+1+2=6\).
It is zero on \(H\) and on every raw at \(\tau\). At any
clean \(z\) its value is \(D(z)Q(z)\), because \(b_zg_z=q_zL(z)=0\).
Clear all the other off-\(\tau\) unweighted exterior entries
that are not literally first with their original pure
\(F_6\) axes. A possible **unweighted exterior literal
first row** (ghost) still requires \(D(0)Q(0)=0\).
If literal first is in \(H\), or at \(\tau\), (2) already
vanishes there. A weighted exterior literal first row is a
clean, and must be treated in the selected clean support.
For any selected \(Q\) whose remaining support is strictly
later than a clean \(r\), the actual \(A\)-read at \(r\)
is zero and gives \(J[D Q](r)=0\) because the true
grade-seven pure error vanishes there.

Let \(B\) be the monic hull of the four clean clocks.
Test (1) with \(B\mathcal P_5\). Since \(\deg BD\le8\),
Legendre orthogonality and the recurrence give
\[
                   BD\in\operatorname{span}(L_6,L_7,X L_7).
\tag{3}
\]
We use shifted Legendre polynomials \(L_j(X)=P_j(2X-1)\)
with \(L_j(1)=1\). Set \(H_*(X)=(L_6+L_7)/X\);
this \(H_*\) is the polynomial called \(H\) in the
[old clean-polynomial proof](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md),
not the actual off-core support \(H\) in the scope.

The exact clean reciprocity used here is only the scalar
axis calculation. If \(z\) is a clean its true \(E_7\)
scalar model is \(b_zK_6(X,z)+\gamma_z L_7(X)\);
pairings with \(\mathcal P_6\) give this model. At
another clean it evaluates to zero by the true pure
vanishing. If the literal first is not clean, its
value there is also zero, so
\(\gamma_z=b_z K_6(0,z)\) since \(L_7(0)=-1\).
Symmetry then gives
\(K_6(0,v)L_7(z)=K_6(0,z)L_7(v)\) at any two different
cleans \(v,z\). Christoffel–Darboux gives
\(K_6(X,0)=(7/2)H_*(X)\), nonzero at a Gauss root
of \(L_7\) by adjacent Legendre coprimality. Hence
Gauss and non-Gauss cannot mix. If the literal first
is clean, use its own model
\(b_0K_6(X,0)+\gamma_0 L_7(X)\) at every other
clean to get the same no-mixing and ratio conclusion.
Thus either all four labels are Gauss, or all are
non-Gauss with the same ratio
\(L_6(z)/L_7(z)=\lambda z-1\); the origin, if clean,
also satisfies this last equality. This calculation
uses the original axes, clean values, and literal
origin, not the old amplitude saturation or rank tuple.

### Non-Gauss exits

For non-Gauss cleans, (3) evaluated at two actual
distinct proper clean clocks forces
\[
                     BD=\kappa M,\qquad
        M=L_6+(1-\lambda X)L_7=X(H_*-\lambda L_7),
                  \qquad \kappa\ne0 .
\tag{4}
\]
Indeed the two ratios determine the two \(L_7,X L_7\)
coefficients relative to the \(L_6\) coefficient; if
the latter were zero then \(BD=0\).
There are at least three proper (nonzero) clean clocks.

* **\(\lambda=0\).** With four proper cleans choose the
  earliest \(r\) and omit one of the three later cleans
  \(u\), leaving two later \(a,t\). Use \(Q=(X-r)(X-u)\)
  in (2). Any exterior ghost is zero since \(D(0)=0\)
  by (4) and \(B(0)\ne0\). If the literal weighted
  origin occurs instead, the clean order is \(0,r,a,t\);
  use \(Q=X(X-r)\). In both cases the scalar actual
  primitive at \(r\) is proportional to that of
  \(XH_*/[(X-a)(X-t)]\) with the three actual distinct
  proper \(H_*\) roots. This is the exact previously
  excluded 60-role polynomial condition.
* **\(\lambda\ne0\), all four proper.** At earliest
  \(r\) choose \(Q=(X-r)\mathcal P_1\) in (2).
  The three later proper cleans \(J\) give the actual
  primitive family \((M/S_J)\mathcal P_1\), where
  \(S_J\) is their hull. Any exterior ghost is again
  zero by \(D(0)=0\). Here
  \(rL_7(r)H_*(r)\ne0\) since \(r\ne0\) and
  \(H_*(r)=\lambda L_7(r)\). These are exactly the
  hypotheses of the old three-later polynomial exit.
* **\(\lambda\ne0\), weighted literal origin.**
  The original physical order is \(0,r,a,t\).
  Use \(Q=X(X-r)\), so the actual input is on later
  \(a,t\) and the forward primitive at \(r\) is that
  of \(M/[(X-a)(X-t)]\). For the independent reverse
  read use \(P^*=(X-t)D\), of degree at most five,
  and the actual contrast
  \[
             b\odot P^*(c)-q\odot(C-tI)(C-\tau I)L(c).
  \tag{5}
  \]
  Its signed mark has degree at most three over \(q\),
  so belongs to the **true** \(M_5\). The original
  equality \(b\odot g=qL(C)\) shows that (5) is
  supported only at \(0,r,a\); it is zero on \(H\),
  on every \(\tau\) raw, on all unweighted exteriors,
  and at the clean \(t\). The genuine reflected
  primitive error is in \(M_6\): the scalar degree-five
  primitive uses \(5+1+7=13\), and the advance of the
  mark is in \(NM_5\subset M_6\). It has zero \(t\)
  coordinate, since the actual \(e_t\in E_7\).
  This original reversed input is zero through \(t\)
  by physical chronology, so \(b_t\ne0\) gives
  \(\int_t^1 P^*(X)\,dX=0\).
  With
  \(Q_r(X)=[L_7(r)H_*(X)-H_*(r)L_7(X)]/(X-r)\),
  (4) gives \(M=X(X-r)Q_r/L_7(r)\).
  The forward and reverse primitives just obtained
  are exactly the old equations (3) and (4), up to
  nonzero scalars. The proper clocks are distinct
  and \(H_*(r)=\lambda L_7(r)\ne0\).

These are the polynomial exits of
[§§2–3 of the fixed source](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates).
Their original numerical certificates are reused only after
the matching actual support and degree conditions above.
No earlier tableau rank or placement theorem is used.

### Gauss reduction to a literal ghost

If all four cleans are Gauss, (3) forces
\(BD=L_7\ell\) with \(\ell\ne0\) affine, since
\(L_6\) is nonzero at a Gauss root. If \(D(0)=0\),
then \(\ell\propto X\) by \(B(0)L_7(0)\ne0\).
Take earliest \(r\), omit one later clean with
\(Q=(X-r)(X-u)\), and apply (2) to its two
later \(a,t\). This earns the exact 105-role
primitive with the literal ghost, if any, killed
by \(D(0)=0\). Thus the one remaining split has
\(D(0)\ne0\). The literal first cannot be in \(H\),
where the profile agrees with its zero cubic, or at
\(\tau\), where \(D\) has its explicit factor. Nor
can it be a weighted exterior Gauss clean at zero.
It is therefore an actual **unweighted exterior
literal ghost** off \(\tau\).

## 2. Analytic exclusion of the four-Gauss literal ghost

Let the four Gauss clean clocks be \(r,a,b,t\) in
actual physical order. For the forward primitive take
\(Q=X(X-r)\) in (2). It kills the literal ghost and
\(r\); the actual remaining support is on the later
\(a,b,t\). Thus
\[
            \int_0^r X\frac{L_7(X)\ell(X)}
                                {(X-a)(X-b)(X-t)}\,dX=0 .
\tag{6}
\]
For the other direction use (5) again with
\(P^*=(X-t)D\). The scalar and signed degrees are
unchanged, and the actual remaining ordinary support
is now on \(r,a,b\), all strictly earlier in forward
order than \(t\). In particular the literal ghost
has zero contribution by its ordinary zero weight;
no forward polynomial zero at its clock is needed.
The same true \(M_6\) coordinate test at \(t\) gives
\[
            \int_t^1 \frac{L_7(X)\ell(X)}
                                {(X-r)(X-a)(X-b)}\,dX=0 .
\tag{7}
\]

Use centered \(Y=2X-1\), writing \(y_z=2z-1\).
In the splitting field of the centered \(P_7\) take
a place over \(7\), normalized by \(v(7)=1\).
Here
\[
      16P_7(Y)=429Y^7-693Y^5+315Y^3-35Y .
\]
Its leader is a unit and its other coefficients are
multiples of \(7\). All seven roots are integral
(a negative valuation would leave the leading term
uniquely lowest), and all reduce to zero because
the monic reduction is \(Y^7\). This uses no
distinct-reduction assertion. Define the two monic
centered complementary quartics
\[
 F(Y)=\frac{16P_7(Y)}{429(Y-y_a)(Y-y_b)(Y-y_t)},\qquad
 R(Y)=\frac{16P_7(Y)}{429(Y-y_r)(Y-y_a)(Y-y_b)} .
\]
Their coefficients are integral and both reduce
to \(Y^4\). After the centered change of variable
the factors \(X\,dX\) and \(dX\) in (6) and (7)
give common nonzero scalings \(429/8\) and \(429/4\),
respectively, leaving the forward factor \(1+Y\).
For the centered affine
\(\ell((1+Y)/2)=\alpha+\beta Y\), the two equations
therefore have rows \((I_0,I_1)\) and \((J_0,J_1)\), where
\[
 I_j=\int_{-1}^{y_r}Y^j(1+Y)F(Y)\,dY,\qquad
 J_j=\int_{y_t}^1Y^j R(Y)\,dY,\qquad j=0,1 .
\]
The only term with denominator divisible by \(7\)
in \(I_1\) is its monic degree-six term, giving
\((y_r^7+1)/7\) of valuation \(-1\).
Every lower term is integral, so \(v(I_1)=-1\).
Both \(I_0,J_1\) are integral (degrees at most five
before integration), and \(J_0\equiv1/5\) is a unit
by \(R\equiv Y^4\) and \(y_t\equiv0\).
Thus \(I_0J_1-I_1J_0\) has uniquely lowest term
\(-I_1J_0\) of valuation \(-1\) and is nonzero.
This nonvanishing is in the algebraic field generated
by the fixed Gauss roots. The real \(\alpha,\beta\)
need not be algebraic or integral: the nonzero
determinant already makes their real homogeneous
system trivial. No real tableau is conjugated and
no role list is tested.

Equations (6)–(7) therefore exclude the last exact
four-clean allocation. The visible moving-\(q\)
one-line cell needs at least **five** ordinary
weighted exterior clocks off \(\tau\). In particular
\(|H|\le13\) since the core needs at least two raws.
In the further live-pool case \(q|_\tau\in U\), the
pool at \(\tau\) is zero, so the true moments through
eleven require at least thirteen distinct off-core
labels. Any hypothetical tableau in that narrower
case would consequently have exactly thirteen
singleton \(H\) raws, two actual \(\tau\) raws and
five weighted exteriors, with no ghost. This is a
necessary count, not an existence claim or exclusion
of the five-clean case. No computation was run and
no unrestricted stage bound changes.
