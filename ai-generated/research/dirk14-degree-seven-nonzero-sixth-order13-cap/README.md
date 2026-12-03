# Exact order-13 cap for the fixed old two-print fold

The literal [twelve-stage old bank](../dirk14-degree-seven-half-trapezoid-old/README.md)
and the degree-seven 12+8 fold below cannot give ordinary order 13.
This is a cap on this **specific fold**, not a new lower bound for
DIRK13 or a change to the real DIRK14 interval. The fold does attain
[exact order twelve](../dirk14-degree-seven-nonzero-sixth-order12/README.md).

## Exact scope

Keep all twelve old rows of the referenced rational bank. Its five
measured copies have clocks \(c=0,1,1/8,1/3,9/10\); weights on the
other seven old rows are zero. In reverse chronology the eight
physical new clocks in \(X=1-c\) are \(0,x_1,\ldots,x_7\).
The seven \(x_i\) are distinct and avoid the five measured old
clocks in \(X\). They need not be numerically increasing, positive
or interior. Individual weights, including both physical weights
at \(X=0\), are arbitrary real numbers. In particular **no division
by a weight** and no prescribed split at zero is assumed.

Let \(P_j\) denote polynomials of degree at most \(j\), and
\[
 B(X)=X(X-1)(X-7/8)(X-2/3)(X-1/10).
\]
The old decoder \(D\) extracts the scalar polynomial in the actual
basis \([1,c,\ldots,c^7,h,ch,c^2h,g]\) and expresses it in \(X\).
It interpolates all five measured copies. Write \(E\) for evaluation
on the eight new clocks, and use the actual fold
\[
 (Av)_{\rm new}=EJ D(v_{\rm old})+N Z(v)
       +k_6 f_6(v_{\rm old})+k_7 f_7(v_{\rm old}),\qquad
 Z(v)=v_{\rm new}-ED(v_{\rm old}).
\]
Here \(Jf(X)=\int_X^1 f(t)\,dt\), \(f_j\) extracts the coefficient
of \(c^j\) before reflection, and \(N\) is upper triangular in
reverse chronology. The two print columns \(k_6,k_7\) and all
entries of \(N\) are otherwise unrestricted. Use the actual clocks
\(A{\bf1}=c\). Repeated proper new clocks, overlaps with a measured
old clock, and changed old banks are outside this result.

## 1. Transfer from actual rooted order

For \(j\geq0\) the reflected adjoint row is
\[
 (D_j)_\ell=\sum_{i=0}^7 w_i X_i^j N_{i\ell}
                    -w_\ell X_\ell^{j+1}/(j+1),
\]
Let \(Z_m\) be the span of \(Z(v)\) for actual rooted profiles \(v\)
of size at most \(m\).

Assume ordinary order 13. The scalar rule, using the original
physical weights, integrates \(P_{12}\). The rooted unary/leaf
comparison at \(m+j+1\leq13\) gives
\[
 b^{\mathsf T}X^jAv=b^{\mathsf T}X^{j+1}v/(j+1)
\]
on each size-\(m\) profile, by adding at most \(j+1\) leaves
and using the same exact integral for the pure profile. On the
old measured copies the unary discrepancy from \(JD(v_{\rm old})\)
is exactly the sum of its sixth and seventh primitive prints,
with coefficients \(f_6,f_7\): the four kernel inputs are killed by
the measured old rows, and the scalar primitives through \(c^5\)
are pure there. On the new rows this is the displayed fold.
The actual full prints are \(\rho_i=Ac^i-c^{i+1}/(i+1)\),
\(i=6,7\); on the new rows they are precisely \(k_i\).
Their weighted \(X^j\) moments for \(j=1,2\) vanish by their
size-eight and size-nine rooted comparisons. Thus the above
identity, after scalar integration by parts, is
\(D_j Z(v)=0\) for \(j=1,2\) and \(m+j+1\leq13\).

In particular \(D_1\) annihilates \(Z_{11}\) and \(D_2\)
annihilates \(Z_{10}\). There are actual scalar inclusions
\[
 EB P_2\subset Z_9,\qquad EB P_4\subset Z_{10},
 \qquad EB P_5\subset Z_{11}.
\]
Indeed \(h=Ac^2-c^3/3\) is zero on every new row by the
fold and on the measured old copies. The three genuine
profiles \(c^i h\), \(i=3,4,5\), have size budgets \(i+4\);
their decoded quotients by \(B\) span \(P_2\), with the exact
determinant replayed below. The four pure reflected powers
\(X^k\), \(8\le k\le11\), give \(B\) times quotients of degrees
\(k-5\) with monic leading coefficients and size budgets \(k+1\).
Taking the relevant initial segments proves the inclusions.

If \(q\) is either \(D_1\) or \(D_2\), then \(q_0=0\) because
the origin comes first in reverse order. By the seven-site
Vandermonde formula and \(q\perp EBP_4\), it has proper entries
\[
 q_i=\frac{P(x_i)}{B(x_i)Q'_7(x_i)},\qquad
       Q_7(X)=\prod_{i=1}^7(X-x_i),\quad P\in P_1 .
\]
For each true size-eight discrepancy \(T^{\rm full}\) in
\(\{\rho_6,A(c^3h)\}\), let \(T=D(T^{\rm full}_{\rm old})\)
and \(\Gamma=Z(T^{\rm full})\). Both full discrepancies have pure
model zero, including \(A(c^3h)\) since the two size-seven inputs
in \(c^3h\) have cancelling pure models. Their original
weighted moments therefore give
\[
 \sum_{i=0}^7w_i X_i^j\Gamma_i=-\int_0^1 X^j T(X)\,dX
          \qquad(0\le j\le5).                       \tag{1}
\]
The old measured part of \(T^{\rm full}\) is its decoded value;
(1) uses only scalar exactness through degree twelve.

For \(k=0,1,2\) the true leaf pads \(X^k T^{\rm full}\)
lie in the rooted span through size \(8+k\).
Their residuals are \(X^k\Gamma+E(X^k T-D(X^k T^{\rm full}_{\rm old}))\).
The extra polynomial has degree at most \(7+k\) and vanishes
on the five measured copies, so \(q\) kills it by \(EBP_4\).
Thus \(q\) annihilates each of \(\Gamma,X\Gamma,X^2\Gamma\).
Interpolate \(P(x_i)\Gamma_i/B(x_i)\) on the seven proper
sites. The three vanishing cardinal sums successively kill
the coefficients of degrees six, five and four. Hence for
each print there is a polynomial \(S_T\in P_3\) with
\[
                   P(x_i)\Gamma_i=B(x_i)S_T(x_i).    \tag{2}
\]
This assertion does not divide by \(P(x_i)\).

## 2. A two-print test on the old bank only

For each \(T\) and each \(P\), multiply (1) by the coefficients of
\(X^jP\) for \(1\le j\le4\), then use (2) and scalar exactness.
At the origin \(X^j=0\), and \(B\) kills every measured old copy.
The degree is at most twelve. The result is exactly
\[
             \int_0^1 X^j(B S_T+PT)\,dX=0
                     \qquad (1\le j\le4).            \tag{3}
\]
The rational matrix of (3) on \(S_T\) has determinant
\(-8700469/2315093511380454604800000000\). Let \(a_T\) be its
solution when \(P=1\) and set
\[
       \kappa_T=[X^3]a_T,\qquad
       r_T=\int_0^1 X^5(Ba_T+T)\,dX .
\]
Label the two prints \(T_0,T_1\) in the stated order. Exact replay
gives the nonzero invariant
\[
         \Delta=r_{T_0}\kappa_{T_1}-r_{T_1}\kappa_{T_0}
                =\frac{156191335388}{1286645026827873825}.
\]

If \(P\) is constant nonzero, normalize \(P=1\). Combine the two
original \(j=5\) equations (1) using \(\kappa_{T_1},-\kappa_{T_0}\).
Then (2) gives the polynomial \(X^5B(\kappa_{T_1}a_{T_0}
-\kappa_{T_0}a_{T_1})\) on the weighted sites. Its possibly
unpaid degree-thirteen term **cancels**. The true scalar rule
therefore gives \(0=\Delta\), a contradiction.

Otherwise normalize \(P=X-s\). Let \(H\) be monic of degree four
with \(\int X^j B H=0\), \(1\le j\le4\), and \(v\in P_3\)
have the four moments \(\int X^j Bv=(0,0,0,1)_j\). The
same exact matrix gives both polynomials. Equation (3) shows
\[
             S_T=(X-s)a_T-\kappa_T H-r_T v .
\]
Indeed the fourth moment of the extra \(X(Ba_T+T)\) is \(r_T\)
and the other three vanish.

Take the original \(j=1\) equations (1) in the combination
with multipliers \(S_{T_1}(s),-S_{T_0}(s)\). Put a star on
this combination of either of the corresponding elements.
The polynomial \(F=X B S_*\) is divisible by \(X-s\).
The original combined weighted evaluation equals the scalar
evaluation of \(F/(X-s)\) on the observed stages:

- At any proper new \(x_i\ne s\) this is (2) multiplied by \(X_i\).
- If \(s=x_i\) at a proper new site, (2) and \(B(x_i)\ne0\)
  force both \(S_{T_0}(s)=S_{T_1}(s)=0\). The entire combination
  is then zero on both sides before any division.
- At an observed old site or the shared origin the original
  combined contribution on the sum of the left side of (1)
  is zero. The polynomial value is zero since \(B=0\); if that
  site equals \(s\), it is still zero because \(X B S_*\) has
  a double zero there. The unmeasured old rows have zero weight.

The quotient has degree at most eight. Thus ordinary scalar
exactness and (1) force
\[
             \int_0^1\left( X T_*+\frac{X B S_*}{X-s}\right)dX=0 .
\]
But this integral is exactly \(-\Delta\), for **every** real \(s\).
For example, expand \(S_*=(X-s)a_*+\Delta(H(s)v-v(s)H)\)
and use
\[
             \int_0^1 X B\,\frac{H(X)v(s)-v(X)H(s)}{X-s}\,dX=1 .
\]
The latter is a polynomial identity in \(s\), directly replayed.
It also follows without explicit coefficients: call the quotient
\(L_s\in P_3\). The first three moments of \((X-s)L_s\) against
\(X B\) vanish, and the fourth is \(-H(s)\). Orthogonality of
\(H\) to \(L_s\) then gives \(H(s)\int X B L_s=H(s)\).
Since monic \(H\) is not the zero polynomial, the identity holds
for all \(s\), without excluding roots of \(H\).

## 3. Causal contradiction

Both markers must vanish, \(D_1=D_2=0\).
There is an individually live proper new weight: otherwise
the exact scalar rule would give
\(0=\sum_i b_i B(X_i)^2=\int_0^1 B^2>0\).
For the first such row in reverse chronology, all earlier
proper weights vanish and the origin's \(X\)-powers vanish.
Reverse triangularity thus makes its actual linear adjoint
entry \(w_i x_i(N_{ii}-x_i/2)\); \(D_1=0\) gives
\(N_{ii}=x_i/2\). Its actual quadratic adjoint entry is then
\(w_i x_i^3/6\ne0\), contradicting \(D_2=0\).
This proof neither deletes nor normalizes any zero-weight
physical row.

## Exact replay

The arithmetic leaf pins only the literal older bank. It checks
the actual decoder/copy evaluations, rooted cubic print, measured
unary reads, \(BP_2\) rank, rational moment matrix, both print
coefficients and the exact undivided affine identity.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
