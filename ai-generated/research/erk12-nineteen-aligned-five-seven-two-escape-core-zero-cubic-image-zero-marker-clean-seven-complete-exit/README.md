# Zero marker and a clean seventh stage are impossible in the six-quiet core

**Theorem.** In the real strict width-nineteen ordinary ERK12 aligned full-spread two-escape multiclock chart, assume \(Bv=0,\ \lambda=\mu=0\), and the genuine core cubic structure. If the terminal marker coefficient \(N_1=0\), then \(v_7\ne0\). This closes this one chronological branch of the [six-quiet inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md), not the case \(v_7\ne0\) or the unrestricted width-nineteen problem. Real ERK12 remains **19–20**. The calculations are exactly replayable; this is not a native Lean certificate.

The six-quiet inventory proves that the **five physical nonzero \(v\) coordinates have five distinct clocks**. Thus it excludes a truly coincident eighth/ninth clock once those two coordinates are known to have nonzero \(v\). The [fixed eighth](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-fixed-eighth-exit/README.md) and [fixed ninth](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-fixed-ninth-exit/README.md) theorems give \(V_8,V_9\ne0\), \(F(c_8),F(c_9)\ne0\), and the early normalized inventory. Under \(v_7=0\), the five nonzero \(v\) coordinates are therefore precisely 3,4,6,8,9; physical 10 has \(V=0\). Put \(r=X_8,\ y=X_9,\ t=c_5/2=c_3,\ S=c_7/t\), in the normalized notation \(X=c/t,\ V=v/v_3,\ W=N((X-1)V)\) and \(N=A_{\mathrm{RK}}/t\). Then \(r\ne y\), \(r,y\notin\{0,1,2,S\}\) (the fixed and old-repeat gates), and
\[
 \mathcal V(X)=A(X)+kJ(X),\qquad
 J(X)=(X-1)(X-2)(X-S),\quad
 A(X)=X^2(2-X)-4(X-1)(X-S)/(2-S).
\]
Here \(F(X)=XD_5(X)\), and \(c_5,c_7\) are distinct interior \(D_5\)-roots. The [equal-ratio result](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-off-fixed-equal-ratio-exit/README.md) excludes
\[
 G(r,y)=\frac{A(r)J(y)-A(y)J(r)}{y-r}=0.
\]
We consider \(G\ne0\).

## 1. Necessary equations from physical 9

Use \(D_i(z,k), E_i(r;y,k)\), \(i=0,1,2\), from the corrected actual grade-six equations for \(X^5,X^2V,W\) in the fixed eighth/ninth results. In particular, \(D_i=C_i(z,\mathcal V(z))/J(z)\), and \(E_i\) is the correctly rebated added donor column divided by \(J(r)\). The driver input is \((r-1)\mathcal V(r)\), not its advance \(W_8\). Write
\[
 N_i=\frac{D_i(y,k)\mathcal V(r)-D_i(r,k)\mathcal V(y)}{y-r},
 \qquad M_{ij}=N_iE_j-N_jE_i .
\]
The true row 9 implies all \(M_{ij}=0\). Set \(Q(X)=F(tX)/[(X-2)(X-S)]\), \(m_0=Q(1)\ne0\). Eliminating the remaining marker coefficient from the two actual marker equations gives
\[
 H=
 \frac{(y-1)Q(r)\mathcal V(y)-(r-1)Q(y)\mathcal V(r)-
 m_0(y-r)\mathcal V(r)\mathcal V(y)}
      {(y-r)(r-1)(y-1)}=0 .
\]
The polynomial divisions in \(N_i,H\) are exact: for \(H\), the diagonal vanishes by alternation and each label 1 by \(Q(1)=m_0,\ \mathcal V(1)=1\). There is no division at an actual forbidden label. \(H\) has degrees at most \((2,2,2)\) in \((r,y,k)\), and its \(k^2\) coefficient is \(-m_0 J(r)J(y)/[(r-1)(y-1)]\). \(M_{ij}\) has degrees at most \((4,3,3)\) and total \(r,y\)-degree at most six: \(N_i\) has bidegree at most \((2,2)\); the \(y\)-dependent part of \(E_i\) has \(r\)-degree at most one, because it is the driver correction of degree at most four divided by \(J(r)\).

## 2. Two eliminations and their exact saturations

All orders of vanishing below are in characteristic zero over \(\mathbb Q(c_5,c_7)\) or its algebraic closure. The residue replay is a separate check of leaders and simple local factors.

| Polynomial | Degree bound | Exact common factors used |
| --- | --- | --- |
| \(R_i=\operatorname{Res}_k(H,M_i)\), one for each of the three minors | bidegree \((14,12)\), total \(24\) | \(r^2(r-2)^2(r-S)^2y(y-2)(y-S)G\) |
| \(P_i\), the corresponding first quotient | bidegree \((6,7)\), total \(11\) | none removed |
| \(\operatorname{Res}_y(P_i,P_j)\) | \(80\) in \(r\) | \(r^3(r-2)^4(r-S)^5\) |
| second quotients | \(68\) in \(r\) | none removed |

**First quotient.** Along any component of \(G=0\), the artificial value \(k=-A(r)/J(r)=-A(y)/J(y)\) gives \(\mathcal V(r)=\mathcal V(y)=0\), hence \(H=M_i=0\). The factor \(G\) is squarefree: \(A-zJ\) is separable over the rational function field in \(z\), since \(A,J\) are coprime and \(A/J\) is a nonconstant separable rational function. Substitute \(z=A(r)/J(r)\), remove the single root \(y=r\), and note that \(G\) has no vertical factor, since it cannot vanish identically in \(y\) at any fixed \(r\). No \(r,y\) old-label factor is a factor of \(G\) (the same argument with exchanged labels).

At \(r=2,S\) the leading coefficient of \(H\) in \(k\) vanishes simply over the function field in \(y\). Its linear coefficient there is not identically zero: in the numerator of \(H\), the coefficient of \(\mathcal V(y)\) is \((y-1)Q(r)-m_0(y-r)A(r)\), not the zero linear polynomial at such an \(r\). One \(k\)-root stays finite and the other can have a simple pole. On the pole branch \(\mathcal V(r),D_i(r),E_i(r;y)\) stay finite because the old paired statuses make the pre-division numerators vanish for *all* \(V\) at that label. The remaining terms give \(N_i=O(k)\), \(M_i=O(k)\). In the resultant product, the leading coefficient cubed gives order at least \(3-1=2\). At \(y=2,S\) exchange this analysis for the mark, but \(E_i=O(k)\) is now allowed, giving \(M_i=O(k^2)\) and order at least \(3-2=1\).

At \(r=0\), one \(H\)-root has \(\mathcal V(0)=0\); at that root both \(N_i,E_i\) vanish, since a zero-\(V\) origin contributes no input, advance or driver. The root is simple over the function field in \(y\) (the other branch is described below). Each minor vanishes to order at least two along it. This gives the factor \(r^2\). The analogous \(y=0\) branch kills \(N_i\) and gives \(y\). These arguments prove the exact first divisor. The first degree bound is the Sylvester degree bound using the two sets of degrees above. The divisor has bidegree \((8,5)\) and total degree 13, giving the quotient bounds.

**Second quotient.** Work in the projective \(y\)-line. We use the following local fact: if both polynomials have total order at least \(e\) at a common point, and the specialization in \(y\) at this \(r\) has exactly multiplicity \(e\) there, the contribution to the resultant order is at least \(e^2\). Indeed, at that point the coefficients through degree \(j<e\) in the local \(y\) coordinate have \(r\)-order at least \(e-j\), while the degree-\(e\) coefficient is a unit. The \(e\) roots reducing to that point hence have \(y\)-order at least one, and substitution into the second polynomial gives order at least \(e\) on each. One may first use a projective coordinate with unit leading coefficient in \(y\), so the multiplier in the resultant product is a unit; the local contributions at different points add. Every exact local multiplicity needed for this argument is verified at the good place below.

* For \(r\to\infty\), write \(s=1/r\), \(w=1/y\), and use \(s^6 w^7 P_i(1/s,1/w)\). The total degree bound 11 implies order at least two at \((s,w)=(0,0)\); a unit coefficient of \(r^6 y^5\) in each \(P_i\) gives exact multiplicity two in \(w\) at \(s=0\). Thus the transformed resultant has at least four powers of \(s\). It is, up to sign, \(s^{84}\operatorname{Res}_y(P_i(1/s,y),P_j(1/s,y))\), so the degree bound is 80.
* At \((r,y)=(2,S),(S,2)\), put \(r=a+\epsilon,\ y=b+\zeta\epsilon\) for a generic formal slope \(\zeta\). The leading coefficient of \(H\) has order two. Upon setting \(k=K/\epsilon\), the leading coefficient of the resulting quadratic in \(K\) is a unit and all coefficients are finite; both \(K\)-roots are finite. The paired labels make all \(D_i,E_i\) finite, as \(y-r\) is a unit there. Thus \(R_i\) has total order at least six. The first divisor has order four (three from the univariate old factors, one from \(G\), which is simple in \(y\) there). Consequently both \(P_i\) have order at least two. These two contacts contribute \((r-2)^4\) and \((r-S)^4\).
* There is one more contact at \((S,S)\). On the diagonal \(r=y\), each \(M_i\) has a factor \(r-S\), an exact symbolic identity in the replay. Write subscripts \([j]\) for the coefficient of \(k^j\). Both \(D_{i,[1]}(r)\) and \(E_{i,[1]}(r;r)\) vanish at \(r=S\), by the paired all-\(V\) identities. The diagonal coefficient \(N_{i,[2]}=D'_{i,[1]}J-D_{i,[1]}J'\) vanishes to order at least two there. Thus \(M_{i,[3]}\) has order at least three and \(M_{i,[2]}\) order at least one. The diagonal leading coefficient of \(H\) has order two, and its linear coefficient is a unit (it is \(Q(S)J'(S)/(S-1)\) at \(S\)). One \(k\)-root remains finite and the other has pole of order two. The minor therefore has order at least one on the finite root and at worst \(-3\) on the pole. This makes \(R_i(r,r)\) vanish to order at least \(6+1-3=4\). Its first divisor at that diagonal point has order three, since \(G(S,S)=A(S)J'(S)\ne0\). Thus \(P_i(S,S)=0\), giving the fifth factor at \(r=S\).
* At \(r=0\), let \(k_0=-A(0)/J(0)\) and \(Z(X)=Q(X)/(m_0X)\). The second root of \(H(0,y,k)\) is \(k_2(y)=[Z(y)-A(y)]/J(y)\), the branch with \(\mathcal V(y)=Z(y)\). Put \(\Delta(y)=-Q(y)+m_0y[A(y)+k_0J(y)]\), of degree four at the good place. It is the simple-root guard for \(k_0\). The exact identity, verified symbolically with the actual rows, is
\[
 (M_{01},M_{02},M_{12})(0,y,k)=(-1,-1,6)\mathcal V(0)^2\,\mu(y,k),
 \qquad \mu(y,k)=N_0(0,y,k)/\mathcal V(0).
\]
Here \(\mu\) is polynomial, of \(y\)-degree at most two, and its \(k\)-coefficient is a constant times \((y-2)(y-S)\). Therefore \(\mu(y,k_2(y))\) is the genuine origin quadratic from the fixed-eighth proof, up to a nonzero scale. Its two roots avoid the first divisor and the two-branch denominator guards, after the \(r^2\) removal. At both roots the finite \(k_2\) branch gives \(M_i=0\) and hence \(P_i(0,y)=0\); these are two simple contacts.

  For the additional contact at \(y=\infty\), the derivative at \(r=0\) of \(\mathcal V(r)\) along the \(k_0\)-branch is \((y-1)Q'(0)[A(y)+k_0J(y)]/\Delta(y)\), bounded as \(y\to\infty\). The derivative of \(k\) is then bounded as well. Along that branch the coefficient of \(r\) in \(N_i\) has growth at most \(y^2\), from the cubic bounds on \(D_i,\mathcal V\) and division by \(y-r\); the coefficient of \(r\) in \(E_i\) grows at most as \(y\). Thus the leading \(r^2\) coefficient of \(M_i\) grows at most as \(y^3\). Along \(k_2(y)\), \(k\) and \(\mathcal V(0)\) are bounded and the displayed origin identity gives growth at most \(y^2\). The cube of the leading coefficient of \(H\) grows at most as \(y^6\). The specialization of \(R_i/r^2\) at \(r=0\) thus has degree at most 11 in \(y\), and the remaining first divisor there has degree five in \(y\), because \(G(0,y)\) has degree two. So \(P_i(0,y)\) has degree at most six. Its homogeneous form of generic degree seven has a simple root at infinity, the third contact giving \(r^3\).

## 3. Good reduction and the actual tenth row

Use the fully split prime **1697**. The five simple \(D_5\)-roots are \(216,337,849,1361,1482\); all twenty ordered pairs are covered. The fixed scalars and old basis are units. The first divisor has unit leading monomial, and the second is monic; both exact quotients have integral coefficients at the place. Each second resultant attains degree 80 and the deflated polynomial attains degree 68. Thus any characteristic-zero candidate \(r\) outside the old labels is algebraic and integral. The common residue gcd is squarefree of degree twelve and avoids \(0,1,2,S\). For every residue root of this gcd some \(P_i\) retains degree seven in \(y\); hence an actual \(y\) is integral, and the three residue \(P_i\)'s determine a unique \(\bar y\) by their linear gcd. These residues avoid \(0,1,2,S\) and keep \(G\ne0\). The full quadratic leader of \(H\) then makes \(k\) integral, with its residue determined by the common linear gcd of \(H,M_i\). The replays use one generator of each residue factor field; its conjugates satisfy the same checks. No unknown tap has been presumed integral.

For the known clean receiver \(z=X_{10}\), \(F(tz)=0\), giving six possible clocks. Put \(U(r)\) for the extra driver input minus its old interpolation divided by \(J(r)\), and choose \(i\) with residue \(E_i(r;y)\ne0\), already verified at each triple. The actual 9-to-8 tap obeys
\[
 N_{9,8}=-\frac{(y-r)J(y)N_i}{\mathcal V(r)J(r)E_i(r;y)} .
\]
Consequently an equivalent pair of columns for physical 10 is
\[
 E(r;z),\qquad
 \frac{E(y;z)-E(r;z)}{y-r}-
       \frac{N_i U(r)}{\mathcal V(r)E_i(r;y)}(0,0,1)^{\mathsf T}.
\]
The last component is the contribution from the actual \(W_9\) advance, rather than mistaking \(W_9\) for the driver input. In characteristic zero \(y-r\ne0\); the divided difference is a polynomial in the two clocks and continues to the derivative when **their residues** coincide. The verified nonzero residues of \(\mathcal V(r),E_i\) make the second term valid after reduction. This calculation does not exclude a residue collision by fiat.

At \(z=0,2,S\) the corresponding earlier padded row is a solution; rank two of these columns forces zero actual new taps, and the old five-input inverse plus the recovered stage-2 tap and row sum give the genuine duplicate, contrary to a width-nineteen tableau in the reduced chart (deleting that duplicate would leave width eighteen). At the three remaining clean clocks the appended true base residual has rank three with the two columns, so the original equation has no solution. The replay checks all 1,440 gates (240 triples counted over their conjugates, six clocks each) twice: by these residual columns and by starting with the original full paid and grade-six input columns and eliminating the five old donors. The 200 \(\bar r=\bar y\) triples use the derivative in that independent calculation as well. This excludes physical 10. With the preceding branches, it proves the stated scoped theorem.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
