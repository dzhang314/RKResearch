# The comparison norm has an irreducible degree-120 quotient

Use the one-parameter eight-weight grid and comparison polynomial \(\Pi(T)\) from the [literal-origin chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md). We prove
\[
                    \Pi(T)=(T+1)^{30}Q(T),
       \qquad Q\in\mathbb Q[T]\text{ irreducible},\quad \deg Q=120,\quad Q(-1)\ne0 .
\]
For every real parameter other than \(-1\) for which the seven proper roots are simple and nonzero, at most one of the **105 distinct comparison roles** can vanish. More strongly, every characteristic-zero root of \(Q\) admits a place above \(19\) with residue \(14+4u\), where \(u^2-u+2=0\) in \(\mathbb F_{19^2}\). At this place \(W_T=J_7+TJ_6\) has square-free reduction. These are claims about the ordinary node hull alone, not claims of realization or exclusion of a tableau.

## 1. The rational polynomial and its degree

As in the parent, put \(H_T=xW_T\), \(F_T(r,\tau)=r^{-1}\int_0^r[H_T(x)-H_T(\tau)]/(x-\tau)\,dx\), read as polynomials after the indicated divisions. For an unordered pair of root **indices** and a distinct third index, the individual comparison factor is
\[
       \frac{F_T(r,\tau)J_6(s)-F_T(s,\tau)J_6(r)}{r-s}.
\]
The antisymmetric numerator is divisible by \(r-s\) before evaluation. Thus the factor is well defined even when two roots coincide after reduction. Multiplying over the \(21\cdot5=105\) index roles gives a symmetric polynomial in the seven roots. Its coefficients as a symmetric polynomial belong to \(S=\mathbb Z[1/(2520\cdot6435)]\): the only primitive denominators are among \(1,\ldots,8\). The monic hull coefficients also belong to \(S[T]\), since \(\operatorname{lc}(J_7)=6435\). The integral form of the fundamental theorem of symmetric polynomials then gives \(\Pi\in S[T]\).

As \(T\) tends to \(+\infty\), six distinct roots tend to the six strictly interior simple roots of \(J_6\), and one root \(R\) has size comparable to \(T\), by the sum of the roots. On every bounded root \(r\) we have \(J_6(r)=-J_7(r)/T=O(T^{-1})\).
* If all three roots of a role stay bounded, \(F_T=O(T)\) and the factor is \(O(1)\). There are 60 such roles.
* In the 30 roles with \(R\) in the comparison pair, \(F_T(R,\tau)=O(T^7)\) by the degree and fixed leading coefficient of \(H_T\), while \(F_T\) at the bounded comparison root is \(O(T)\). The factor is \(O(T^6)\), using \(|R-r|\) comparable to \(T\).
* In the remaining 15 roles, \(\tau=R\). Uniformly for \(x\) between \(0\) and either bounded comparison root,
  \[
      \frac{H_T(x)}{x-R}=-\frac{T}{R}\,xJ_6(x)+O(T^{-1}).
  \]
  The exact identity
  \[
          \frac1r\int_0^r xJ_6(x)\,dx
                =\left(\frac4{45}-\frac r6\right)J_6(r)+\frac7{90}J_7(r)
  \]
  is checked coefficientwise. The bounded roots stay bounded away from zero, so \(F_T(r,R)=-(7T/(90R))J_7(r)+O(T^{-1})\). The same leading multiplier works for both comparison roots. In the antisymmetric numerator it cancels exactly against \(J_6(r)=-J_7(r)/T\) and \(J_6(s)=-J_7(s)/T\). The residual factor is \(O(T^{-2})\), since the bounded roots remain separated.

Consequently \(\deg\Pi\le 60\cdot0+30\cdot6-15\cdot2=150\). This degree bound does not use the later modular interpolations.

## 2. Fifteen actual double zeros at the Lobatto parameter

Write \(L=L_7\), the shifted Legendre polynomial with \(L(1)=1\). The defining Legendre formulas give
\[
       W_T=(1+T)L+B(x-1)L',\qquad
       B=\frac{7-8T}{56},\qquad
       J_6=L-\frac{x-1}{7}L'.
\]
At \(T=-1\) the proper hull consists of \(1\) and the six distinct interior roots of \(L'\). These roots are simple, so they extend analytically as separate root branches near \(-1\). Consider just the 15 roles where \(\tau\) is the branch at \(1\) and \(r,s\) are interior branches. Put
\[
       \lambda=(1+T)/B,\qquad \varepsilon=\tau-1,\qquad
       k=L'(\tau)/L(\tau).
\]
Here \(B,L(\tau)\) are nonzero in a neighborhood, \(\varepsilon=O(T+1)\), and the root equation gives \(\lambda=-\varepsilon k\). For every root \(r\) in this neighborhood, \(J_6(r)=(1+\lambda/7)L(r)\). Since \([x(x-1)L']'=56L\), integrating \(xL'\) at such a root gives \(r(1+\lambda/56)L(r)\). Hence
\[
       F_T(r,\tau)
          =B(1+\lambda/56)L(r)
             +\frac{B\varepsilon}{r}
                     \int_0^r\frac{x[L'(x)-kL(x)]}{x-\tau}\,dx .
\]
The integrand in the second term is a polynomial with analytic coefficients, since the numerator vanishes at \(\tau\). At \(T=-1\), \(k=56\) and
\(x(L'-56L)=-(x-1)(x^2L')'\). Thus that integral vanishes at each interior branch at \(T=-1\), where \(L'(r)=0\); it is \(O(T+1)\) nearby. The first term of \(F_T\) makes zero contribution to the antisymmetric numerator because \(J_6(r),J_6(s)\) are the same scalar times \(L(r),L(s)\). The remaining term is \(O((T+1)^2)\). Division by \(r-s\) is safe at these distinct interior roles. Multiplying the 15 double zeros and the other analytic factors proves divisibility by \((T+1)^{30}\); monic division over \(S\) gives \(Q\in S[T]\), \(\deg Q\le120\). 

## 3. Full-degree reductions and irreducibility

At \(p=167\) and \(179\), all denominators in \(S\) are units. For every affine \(t\) the replay splits the degree-seven hull, counting all seven linear factors with multiplicities. It evaluates the 105 factors on their **indices**, so coalescing labels do not remove roles. One evaluation uses synthetic division, primitive Horner values and the derivative formula when \(r=s\). The other expands each antisymmetric monomial and divides it by \(r-s\) symbolically before evaluation. Interpolation uses finite differences in the first mode and finite-field power sums in the second. There are more than 150 evaluation points at each prime and the degree proof above gives the same unique polynomial in either mode.

Both reductions have \(\deg\Pi=150\) and \(\deg Q=120\), with \(Q(-1)\ne0\) and the following irreducible-factor degrees, all multiplicity one:

| Prime | Degrees of the factors of \(Q\) |
|---|---|
| \(167\) | \(5,6,28,28,53\) |
| \(179\) | \(4,116\) |

Clear the rational denominators by a scalar supported on the primes of \(S\), then take the primitive integer part of \(Q\). The modular leading coefficients are units at both checked primes; hence neither clearing nor removal of integer content changes the modular factor degrees. By Gauss's lemma, a proper rational factorization would be a primitive integer factorization. The full leading degree at both primes preserves the degrees of each such factor on reduction. The degrees \(4,116\) are the only proper possibilities at \(179\); neither is a subset sum of the degrees at \(167\), since no degree is as small as \(4\) and \(116=120-4\). This proves irreducibility. It also proves square-freeness in characteristic zero, and the modular value at \(-1\) proves exact order \(30\) there.

At a parameter other than \(-1\) with seven simple nonzero real roots, each role factor is real analytic near the parameter. If two different index roles vanish, their product, including both multiplicities, has a zero of order at least two. There are no singular factors at simple roots, and \(Q\) is square-free. Thus there is at most one vanishing role. This inference counts roles, not just factors after an abstract polynomial factorization.

## 4. A quadratic place for every characteristic-zero root

Use \(u^2-u+2=0\) over \(\mathbb F_{19}\) (its discriminant is nonsquare) and set \(t=14+4u\). Its minimal polynomial is \(t^2+6t+18\), so \(t\ne-1\). The replay splits \(W_t\), of relative factor degrees \(1,1,2,3\), with seven distinct nonzero roots in a finite extension. It evaluates the product in the exact algebra of dual numbers, using the first variation \(-J_6(r)/W_t'(r)\) at each root when the parameter coefficient is \(1\). These denominators are units by square-freeness. Exactly one role vanishes and the result after the division by \((t+1)^{30}\) is
\[
                           Q(t)=0,\qquad Q'(t)=2+10u\ne0 .
\]
These are the value and derivative of the reduced polynomial, since the lifted seven roots solve the same monic hull modulo the square of the dual-number parameter and the norm is symmetric. The derivatives in both modes are evaluated on the same exact first-order lifts, with their independent norm formulas.

The coefficients of \(Q\) are \(19\)-integral. Hensel's lemma in the unramified quadratic extension of \(\mathbb Q_{19}\) supplies a root lifting \(t\). For any characteristic-zero root \(\theta\) of \(Q\), irreducibility identifies \(\mathbb Q(\theta)\) with the field generated by that lift over \(\mathbb Q\). Pulling back its \(19\)-adic place yields residue field exactly \(\mathbb F_{19^2}\): it is contained in that residue field and contains \(t\). This is a place on the parameter field and says nothing about preserving real root order under a field embedding. Any use of it for a tableau must extend the valuation to the actual coefficient field and reduce **necessary identities**, not transport the real tableau by an ordering-preserving automorphism.

## Replay

Both modes require python-flint. They share the finite-field splits and the explicit characteristic-zero identities, but use independent evaluation and interpolation formulas for the comparison norm. The arithmetic is small; no full DIRK tableau or prior large quadratic sweep is used in this standalone packet.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
