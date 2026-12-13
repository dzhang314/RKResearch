# The tight five-clean Gauss allocation in the visible one-line DIRK14 core is impossible

**Scope.** Retain the exact real ordinary order-fourteen, width-twenty
cell of the [visible exterior cut](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md), with original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal clock-invariant line \(U=\mathbb R u\subset M_4\) on a
single forward clock \(\tau\ne1\), and genuine \(M_2=\mathbb Rq\)
with \(q\notin U\). Write
\[
 H=\{i:c_i\ne\tau,\ q_i\ne0\},\qquad
 g=Ac^{\odot2}-c^{\odot3}/3 ,
\]
and require \(g|_H\ne0\). A clean means an **actual**
ordinary weighted exterior raw \(i\) off \(\tau\), so
\(c_i\ne\tau,\ q_i=0,\ b_i\ne0\). Here also require at least
one nonzero numerical \(q\)-pool and \(q|_\tau\in U\), where
the restriction is extended by zero off the whole \(\tau\)
fibre. We exclude the Gauss clean allocation in precisely
this tight cell. The non-Gauss allocation, the independent
\(q|_\tau\) case, and the all-zero-pool case are not excluded.

## 1. Exactly five distinct clean clocks and their polynomial hull

The \(\tau\) pool of \(q\) is zero because \(u\) is supported
there and kills the unit. The original \(q\in M_2=\operatorname{Ann}E_{11}\)
gives numerical \(q\)-moments through degree eleven. Thus there
are at least thirteen distinct nonzero pools off \(\tau\):
if there were at most twelve, the Vandermonde system on
their distinct labels through one less than their number
would kill them all. The [exact four-clean exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-four-clean-exclusion/README.md)
requires five distinct clean raws. Together with two actual
supporting raws for \(u\) (its sum is zero and \(u\ne0\)),
these exhaust width twenty. In particular there are exactly
thirteen \(H\) raws with distinct labels within \(H\), two
\(\tau\) raws, and five cleans. There is no unweighted
off-\(\tau\) raw with \(q=0\), including at the literal first
row. The original first row has clock zero by the exterior cut.
No disjointness of the numerical \(H\) and clean labels is used.

Take the original trace \(P\in\mathcal P_3\), \(P\ne0\),
and \(L\in\mathcal P_1\) from
\[
 g_i=P(c_i)\ (i\in H),\qquad b\odot g=qL(C).
\]
The two assignments are paid, respectively, by
\(q\odot g\in M_5=U\oplus q\mathcal P_3(C)\) with
\(3+8=11\), and \(b\odot g\in M_3=q\mathcal P_1(C)\)
with \(3+10=13\). Set \(D(X)=(X-\tau)P(X)\) and let \(B\)
be the monic hull of the five clean clocks. The original
contrast \(b\odot D(c)-q\odot(C-\tau I)L(c)\) is supported
on the five clean raws and there has value \(b_iD(c_i)\).
Consequently
\[
 \int_0^1 D(X)S(X)\,dX
    =\sum_{\text{clean }i}b_i D(c_i)S(c_i),\qquad
    S\in\mathcal P_9.
\]
The ordinary moment degree is at most \(4+9=13\), and the
signed degree at most \(1+1+9=11\). Test with
\(S\in B\mathcal P_4\). The resulting \(BD\ne0\), of degree
at most nine, is orthogonal to \(\mathcal P_4\). Thus
\[
 BD=d_5 L_5+d_6 L_6+R_2 L_7,\qquad R_2\in\mathcal P_2 ,
 \tag{1}
\]
where \(L_j(X)=P_j(2X-1)\) are shifted Legendre polynomials,
\(L_j(1)=1\). Indeed \(L_5,L_6,L_7,XL_7,X^2L_7\) are
independent by degree and orthogonal to \(\mathcal P_4\);
for the last two, move \(X\) or \(X^2\) to the test
polynomial. The orthogonal space inside \(\mathcal P_9\)
has dimension five.

## 2. Gauss exclusion by two original forward masks

Assume the clean clocks are Gauss, i.e. roots of \(L_7\).
At any such clock \(z\), \(L_6(z)\ne0\) by the Legendre
recurrence and \(L_0=1\). Also
\(6L_5(z)=13(2z-1)L_6(z)\), by the recurrence for \(L_6\).
Evaluating (1) at two distinct clean clocks forces
\(d_5=d_6=0\). The literal first row cannot be a Gauss
clean since its clock is zero. If it is in \(H\), its
original cubic value is zero, giving \(P(0)=0\); if it is
a core raw, \(\tau=0\). In either placement \(D(0)=0\).
As \(B(0)L_7(0)\ne0\), equation (1) becomes
\[
                    BD=X L_7\ell,\qquad
             0\ne\ell\in\mathcal P_1 .
 \tag{2}
\]

Let \(r\) denote the clock of the earliest clean in physical
order, and let \(S\) be the monic hull of the four physically
later cleans, so \(B=(X-r)S\). For \(j=0,1\) put
\(Q_j=(X-r)(2X-1)^j\) and consider the two actual inputs
\[
        h_j=(DQ_j)(c)-(C-\tau I)Q_j(C)g\ \in E_6 .
\]
The scalar degree is at most \(4+2=6\); the subtracted
pure field has grade at most \(3+1+2=6\).
Each input vanishes at every \(H\) raw by its physical
trace, at both core raws by the explicit factor, and at
the earliest clean by \(Q_j(r)=0\). These are all raws
other than the four later cleans. Thus the true
\(Ah_j\) read at the earliest clean is zero, including
any diagonal there. Its scalar model is \(J[DQ_j]\),
where \(Jf(x)=\int_0^x f\); its pure difference is in
\(F_7\) and is zero at this original weighted exterior
axis by the exterior cut. Consequently (2) gives
\[
       \int_0^r X\,\frac{L_7(X)}{S(X)}
                       \ell(X)(2X-1)^j\,dX=0,\qquad j=0,1 .
 \tag{3}
\]
The quotient here is a polynomial. The masks do not
use a numerical ordering of the clocks or remove any
original coordinate.

In the centered variable \(Y=2X-1\), take a place
of the splitting field of \(P_7\) extending the \(7\)-adic
place, normalized by \(v(7)=1\). The exact polynomial
\[
        16P_7(Y)=429Y^7-693Y^5+315Y^3-35Y
\]
has unit leader and lower coefficients divisible by seven.
All seven roots are integral: a negative root valuation
would leave the leading term uniquely lowest. They all
reduce to zero by the monic reduction \(Y^7\). Put
\[
 F(Y)=\frac{16P_7(Y)}
               {429\prod_{z:\,S(z)=0}(Y-(2z-1))},\qquad
 y_r=2r-1.
\]
The four removed roots are actual distinct later clean
labels. The quotient is the monic product of the three
remaining roots, hence integral and congruent to \(Y^3\).
There is no assumption of distinct reduction.

Write \(\ell((1+Y)/2)=\alpha+\beta Y\). With the same
nonzero factor \(429/4\) in both rows, (3) becomes a
homogeneous system on \((\alpha,\beta)\) with rows
\((I_0,I_1)\) and \((I_1,I_2)\), where
\[
                 I_j=\int_{-1}^{y_r}(1+Y)Y^jF(Y)\,dY .
\]
Here \(I_0\equiv-1/4+1/5=-1/20\) is a unit, because the
integrand reduces to \(Y^3+Y^4\), the upper limit reduces
to zero, and all primitive denominators are units.
\(I_1\) is integral by integrand degree at most five.
The integrand for \(I_2\) has exactly one degree-six term,
which is monic; its contribution \((y_r^7+1)/7\) has
valuation \(-1\), and all other contributions are integral.
It follows that \(v(I_0I_2-I_1^2)=-1\).
The nonzero determinant is an algebraic number before
the \(7\)-adic embedding. It therefore forces the real
\((\alpha,\beta)\) to be zero without putting any
integrality or algebraicity assumptions on these real
coefficients. This contradicts (2).

## 3. The non-Gauss reduction, left open

For clarity, the five axes also give an exact dichotomy
between all-Gauss and all-non-Gauss. For each clean clock
\(z\), write \(e_z\) for its actual physical axis and
\(b_z\) for the corresponding nonzero ordinary weight.
The true axis is in \(E_7\), with scalar model
\(b_z K_6(X,z)+\gamma_z L_7(X)\), where \(K_6\) is the
reproducing kernel of \(\mathcal P_6\) on \([0,1]\).
Indeed the original product of that axis with
\(\mathcal P_6\) supplies the model's first seven
moments by the \(7+6=13\) budget. The model vanishes
at every other clean clock by true \(F_7\) vanishing.
If the literal first is not clean, the model also
vanishes there, since the axis entry and all pure
fields are zero there. Thus \(\gamma_z/b_z=K_6(0,z)\),
using \(L_7(0)=-1\), and symmetry of \(K_6\) gives
\[
       K_6(0,z)L_7(w)=K_6(0,w)L_7(z)
\]
for distinct clean clocks \(z,w\).
The Christoffel--Darboux formula is
\(K_6(X,0)=(7/2)(L_6(X)+L_7(X))/X\), interpreted
polynomially at zero. It is nonzero at every Gauss
root. Therefore if one clean is Gauss then all are.
Otherwise \(K_6(0,z)/L_7(z)\) is constant across the
cleans. If instead the literal first is clean at zero,
its own scalar model at each other clean gives the
same constant-ratio constraint, and no other clean
can be Gauss by the nonzero kernel at Gauss roots.
In either non-Gauss case this yields one real \(\lambda\) with
\[
                       L_6(z)=(\lambda z-1)L_7(z)
\]
at every proper (nonzero) clean clock; the relation is
automatic if zero itself is clean.

Define \(H_*(X)=(L_6(X)+L_7(X))/X\). By the Legendre
recurrence (1) is \(A_1 L_6+B_2 L_7\) with
\[
 A_1=d_6+(13/6)d_5(2X-1),\qquad B_2=R_2-(7/6)d_5.
\]
At the at least four distinct proper clean clocks the
polynomial \(B_2+(\lambda X-1)A_1\) vanishes, after
dividing there by the nonzero \(L_7\) value. Its
degree is at most two, so it is identically zero.
As \(BD\ne0\), \(A_1\ne0\). This proves the necessary
factorization
\[
                    BD=X(H_*-\lambda L_7)A_1,
          \qquad 0\ne A_1\in\mathcal P_1 .
\]
Every proper clean clock is an actual root of
\(H_*-\lambda L_7\). The factorization is not an
exclusion of this remaining allocation. No checker,
role scan, or new unrestricted stage-count claim is used.
