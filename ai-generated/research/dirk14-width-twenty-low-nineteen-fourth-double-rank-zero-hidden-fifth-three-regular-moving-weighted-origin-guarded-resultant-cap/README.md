# A degree-90 guarded resultant for the moving regular weighted-origin DIRK14 projection

**Scope and result.** Use only the [single-mask moving weighted-origin chart](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin-finite-mask-projection/README.md), with its full original real ordinary width-twenty DIRK14 hypotheses. Thus \(\lambda\ne0\), the first ordinarily weighted clean is the literal zero, and \(a,t\) are the distinct proper clocks of the other two cleans, in physical order. That theorem earns \(G(0)\ne0\) and the one primitive \(\int_0^a XG(X)\,dX=0\), where \(G=W_\lambda/((X-a)(X-t))\). We obtain at most **90** possible first clocks \(a\), hence at most **90** moving parameters. This is a necessary scalar cap, not an enumeration or original-tableau exclusion.

## 1. The exact guarded scalar pair

Keep \(L_j(X)=P_j(2X-1)\), \(H=(L_6+L_7)/X\), \(W_\lambda=H-\lambda L_7\). Coprimality of \(H,L_7\) follows since a common root would also be a root of \(L_6\). From \(W_\lambda(a)=0\) and \(\lambda\ne0\), the actual guards are \(L_7(a)\ne0\), \(H(a)\ne0\), and \(\lambda=H(a)/L_7(a)\).

Use the same polynomial divided difference
\[
 K(a,X)=\frac{H(X)L_7(a)-H(a)L_7(X)}{X-a}
       =\sum_{i=0}^6 k_i(a)X^i .
\]
It is polynomial by the monic division with zero remainder, symmetric in \(a,X\), and of bidegree at most \((6,6)\). Its \(X\)-leader is \(k_6(a)=-[X^7]L_7\,H(a)\), so it has degree six on the guards. After substitution it equals \(L_7(a)W_\lambda(X)/(X-a)\). In particular \(K(a,t)=0\) and \(K(a,X)/(X-t)=L_7(a)G(X)\).

The origin guard has the exact sign
\[
 W_\lambda(0)=14+\lambda,\qquad
 \Delta_0(a)=H(a)+14L_7(a)=L_7(a)W_\lambda(0)=-aK(a,0).
\]
Indeed \(L_7(0)=-1\) and \(H(0)=[X](L_6+L_7)=-42+56=14\) by the shifted Legendre coefficients. Thus \(G(0)=W_\lambda(0)/(at)\ne0\) gives \(\Delta_0(a)\ne0\). Conversely this guard, at \(aL_7(a)\ne0\), excludes \(t=0\) among roots of \(K(a,\cdot)\). It is not a zero mask or an extra primitive.

For \(a\ne0\) define
\[
 P(a,Y)=a^{-2}\int_0^a X
              \frac{K(a,X)-K(a,Y)}{X-Y}\,dX .
\]
This is the restriction of a polynomial over \(\mathbb Q\), with coefficients
\[
 [Y^j]P=\sum_{i=j+1}^6\frac{k_i(a)a^{\,i-j-1}}{i-j+1},
       \qquad 0\le j\le5 .
\]
In fact the integrand term before integration is \(k_i(a)X^{i-j}Y^j\); the common factor \(a^2\) is exact before division. Thus \(\deg_a[Y^j]P\le11-j\) and \(p_5=[Y^5]P=k_6/2\), nonzero on the moving guards. At a root \(t\) of \(K(a,\cdot)\) with \(t\ne a\), this reduces to
\[
 P(a,t)=\frac{L_7(a)}{a^2}\int_0^a XG(X)\,dX .
\]
Consequently the guarded real scalar pair is exactly \(K(a,t)=P(a,t)=0\) with \(aH(a)L_7(a)\Delta_0(a)\ne0\), \(t\ne a\), and the parameter recovered as above. This characterization does not promise any physical realization. In particular a specialization with \(K(a,a)=0\) is not globally discarded: only the individual choice \(t=a\) is forbidden.

## 2. Nonidentity and degree of the deflated determinant

For a generic root, let \(a\) be an indeterminate and set \(\lambda=H(a)/L_7(a)\). This is a nonconstant rational function and hence transcendental. Since \(\lambda\in\mathbb Q(a)\), one has \(\mathbb Q(\lambda)(a)=\mathbb Q(a)\). The [generic seven-root action](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-all-proper-finite-mask-projection/README.md#2-the-generic-seven-root-action-is-3-transitive) implies that the stabilizer of \(a\) is transitive on the other six roots over this field. Hence \(K(a,Y)\), proportional to the other-root factor, is irreducible of degree six in \(\mathbb Q(a)[Y]\). It has no common root with the nonzero quintic \(P(a,Y)\), even over an algebraic closure. This establishes nonidentity without testing any candidate.

For explicit degree bookkeeping, let \(D(a)\) be the padded \((6,5)\) Sylvester determinant with rows \(Y^4K,\ldots,K,Y^5P,\ldots,P\) in descending powers \(Y^{10},\ldots,1\). Its degree in \(a\) is at most \(5\cdot6+6\cdot11=96\). In the first column the only nonzero entries are \(k_6\) and \(p_5=k_6/2\). Taking out exactly the factor \(k_6\) yields a polynomial \(D_*(a)\) of degree at most 90. This factor is safe to remove: \(k_6\ne0\) is an earned guard. No other specialization factor is removed.

There is also a direct check of the top coefficient. Put \(\kappa=-[X^7]L_7\,[X^6]H\ne0\). The degree-six coefficient in \(a\) of \(k_6\) is \(\kappa\), and the only \(a^{11}\) coefficient in the entire \(P\)-row polynomial is the constant-in-\(Y\) \(\kappa/7\), from \(i=6,j=0\). To get \(a^{96}\) in \(D\), use the top-degree layer of every row. The first five rows then have diagonal \(\kappa\) in the first five columns and zero entries before their diagonals. The last six have just their diagonal entry \(\kappa/7\) in the last six columns. This gives \([a^{96}]D=\kappa^{11}/7^6\), and \([a^{90}]D_*=\kappa^{10}/7^6\ne0\) for the stated row order. In particular \(D_*\) has degree exactly 90.

Each actual pair gives a common root with the two exact degrees, hence \(D_*(a)=0\). At most 90 distinct real \(a\) survive, and each fixes one \(\lambda\). The stricter cut still requires the origin guard and a real common \(t\ne a\); a resultant root alone is not that cut. No arithmetic replay, candidate scan, moving all-proper reproof, or stage-bound change is part of this result.
