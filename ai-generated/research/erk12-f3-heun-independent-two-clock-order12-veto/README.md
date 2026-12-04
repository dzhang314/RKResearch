# A Jacobi obstruction for two independently moving Heun clocks

This excludes order twelve in one real **19-stage chart**, including every scalar score choice and up to two noncentral Jacobi clock coincidences in that chart. It does not exclude order eleven there, rule out arbitrary 19-stage tableaux, or change the unconditional ERK12 stage interval. The separate exact order-ten Heun tableau is unaffected.

## Physical and algebraic assumptions

Retain the three-row Heun head (two Heun rows and its literal output evaluation) and the quadratic derivative decoder
\[
 D(X)=(1-X,\ 3X(1-X),\ 3X^2-2X).
\]
Use the reflected coordinate \(T=1-X\), where \(X\) is the abscissa. The other rows, in order, are the rough row at \(a=19/35\), thirteen honest rows at \(b=1/5,x,y,3/14,\ldots,12/14\), a same-clock mirror of the rough row, and the retained endpoint at \(T=0\). The clocks \(x,y\) are independently free. All honest clocks are distinct and avoid the endpoints and \(a\). Only the old first stage has a possibly nonzero old-head score. The rough pair has scores \(1,-1\), and all honest and retained scores \(\lambda_i\) are nonzero.

Each compensated source is the true raw-stage profile minus the old three-stage profile evaluated by the decoder. An ordinary raw row has the decoder integral plus a strictly causal row of a matrix \(B\) applied to these sources. The mirror uses the rough decoder integral minus the row \(\nu\) applied to these sources; \(\nu\) is supported on the honest sites. The endpoint may have the usual extra multiple of the difference of the mirror and early rough stages. Let \(E\) evaluate a polynomial on the raw slots, including the early rough slot, and put
\[
 K(T)\coloneqq T(T-1),\qquad (Jf)(T)\coloneqq\int_T^1 f(t)\,dt,\qquad
 \mathbf X_K\coloneqq E(JK)-(JK)(a)\mathbf e_r .                         \tag{1}
\]
The rows of \(B\) pay \(B(EK)=\mathbf X_K\) and the analogous honest integration of \(KT\) (subtract its value at \(a\) on the rough slot). No other early or late entries of \(B\) are prescribed.

For precision, on the raw slots (zero score on the early rough slot) retain the old adjoint identities
\[
 \mathbf d_j^{\mathsf T}\coloneqq
  (\lambda_i T_i^j)_i^{\mathsf T}B-
           (\lambda_iT_i^{j+1}/(j+1))_i^{\mathsf T},\qquad
 \mathbf d_j^{\mathsf T}=r_j\nu,\quad
 (r_0,r_1,r_2)=(-1,-a,-2av/3),                                         \tag{2}
\]
where \(v=6/7\), \(w=11/14\), together with
\(\nu B=\frac{v}{3v-2w}(\nu_i(T_i-v))_i^{\mathsf T}\) and
\(\mathbf d_3^{\mathsf T}=(\nu_i s(T_i))_i^{\mathsf T}\) for a quadratic \(s\). The literal final columns force the quadratic coefficient of \(s\) to be nonzero. If \(H\) is the monic polynomial with roots at the thirteen honest clocks, the chart also retains
\[
                   \nu_i=\frac{C(T_i)}{(T_i-1)H'(T_i)},\qquad \deg C\le3 . \tag{3}
\]
The replay derives the four nonzero ratios \(\nu_i/\lambda_i\) at the final four honest clocks directly from (2), \(\nu B\), and \(\mathbf d_3\). It does not infer them from a previously fitted tableau.

## A necessary rank loss from original rooted products

The goal is to force a polynomial constraint on the scores before solving any later tableau entries. For a rooted tree \(t\), use the normalized Butcher weight vector
\[
          \boldsymbol\Psi_t\coloneqq \frac{t!}{|t|}\boldsymbol\Phi_t(A).
                                                                         \tag{4}
\]
Then its exact profile is \(X^{|t|-1}\), and the elementary-weight condition is \(\mathbf b^{\mathsf T}\boldsymbol\Psi_t=1/|t|\). This is just a nonzero rescaling of the original conditions. Its primitive error is
\[
          \boldsymbol\epsilon_t\coloneqq
             A\boldsymbol\Psi_t-\frac{\mathbf c^{\odot |t|}}{|t|}.        \tag{5}
\]

For the size-three bush, the compensated source is exactly \(EK\). Its primitive error vanishes on the honest, retained and old scored slots, and is the same nonzero \(-(JK)(a)\) at the rough and mirror rows. Indeed (3) gives \(\sum_i\nu_i f(T_i)=f(1)\sum_i\nu_i\) for \(\deg f\le9\), so \(\nu(EK)=0\); the endpoint correction on this size-three input vanishes because the rough and mirror rows agree on profiles through size three. Pair this error with \(\boldsymbol\epsilon_t\) by using the root with the two children, then replacing each child separately and both together by its number of leaves. At order twelve the resulting four original rooted identities are available for \(|t|\le8\). Their difference forces the rough and mirror primitives of \(t\) to agree. In particular, \(\nu\) kills the actual compensated source of each \(t\) through size eight, and the endpoint's extra mirror difference vanishes on all these inputs.

Pairing the same source with \(\mathbf d_3\) likewise gives zero through size eight. To see this directly, compare \(\lambda T^3 A\boldsymbol\Psi_t\) and \(\lambda T^4\boldsymbol\Psi_t/4\): a root with child \(t\) and up to three extra leaves gives the former, and adding up to four leaves at the root of \(t\) gives the latter. Both obey the same exact integral, by reversing the integration over \(0\le T\le 1-X\). The rough pair cancels; the decoder pieces have the same integral by scalar exactness, and the endpoint correction just proved does not contribute. The old scored endpoint is included in the scalar integral. For \(|t|>1\) its actual profile there is zero.

The compensated source for the size-four unary extension of the three-node chain is
\(3E(K-KT)-6\mathbf X_K\), so its honest and retained primitive error is \(-6\mathbf U\), where
\[
                \mathbf U\coloneqq B\mathbf X_K-EJ^2K                  \tag{6}
\]
is restricted to those fourteen sites. Call the nine literal size-five primitive errors on those sites \(\mathbf Z_t\). The following consequences use only original weights through order twelve:

- From a root with child \(t\) and additional leaves, the \(\lambda\)-moments of \(\mathbf U\) through degree seven and of each \(\mathbf Z_t\) through degree six vanish.
- The same profiles with \(j\) leaves, minus their scalar stars, have error \(X^j\boldsymbol\epsilon_t\) up to nonzero scaling. Their \(\nu\) and \(\mathbf d_3\) pairings vanish for \(j\le3\) for size-four children and \(j\le2\) for size-five children, since the source has size \(|t|+1+j\le8\). Decoder corrections do not affect these pairings: they are polynomials of degree at most two that vanish at \(T=1\), and (3) kills them even after multiplication by \(s\). The nonzero quadratic coefficient of \(s\) then yields the \(\nu\)-moments of \(\mathbf U\) through degree five and of each \(\mathbf Z_t\) through degree four, by successive elimination of lower powers.
- The roots with two children and extra leaves, compared to their leaf replacements, give the signed orthogonalities between \(\mathbf U,T\mathbf U,\mathbf Z_t\), including each vector with itself. The orders used here are at most twelve: \(4+4+2+1\), \(4+5+1+1\), and \(5+5+1\); the rough pairs cancel and the old scored errors vanish.

It remains to earn a third independent vector on the literal early rows. The first two values of \(\mathbf U\) are nonzero, so \(\mathbf U,T\mathbf U\) are independent and prescribe the coefficients of any \(\mathbf Z_t\) in their span. Use those two coefficients to test all nine actual primitive errors at the third honest row. Off \(x=15/43\) the two honest integrals and the value \(U_y\) solve a nonsingular three-tap system. The discrepancies are affine in \(U_y\). Three pairs of their literal equations give exact resultants in \(y\) whose common projection, after removing excluded factors and a positive quadratic, is one irreducible quintic in \(x\). Over that quintic the projected \(y\) is unique; one literal discrepancy fixes \(U_y\), and two others are nonzero. At \(x=15/43\) the same test in the actual remaining third tap forces \(y=127/491\) and fixes that tap. Then the literal fourth-row equations for placing all nine errors in the same span have rank \(2\) and augmented rank \(3\). These are checks of the original rooted recurrence, not only of the polynomial sectors.

Thus \(\mathbf U,T\mathbf U\) and some \(\mathbf Z_t\) form a three-dimensional totally isotropic subspace in the kernel of the twelve rows
\[
      (\lambda_i T_i^j)_i^{\mathsf T},\quad 0\le j\le6,\qquad
      (\nu_i T_i^j)_i^{\mathsf T},\quad 0\le j\le4 .                      \tag{7}
\]
Here \(T\mathbf u\) means coordinatewise multiplication by the reflected clocks. The form is \(\langle\mathbf u,\mathbf v\rangle=\sum_i\lambda_i u_i v_i\), with no positivity assumed of the individual scores. Since there are fourteen sites, (7) must have a dependence.

## What the dependence forces

Such a dependence is \(\lambda_i p(T_i)+\nu_i d(T_i)=0\), where \(\deg p\le6,\ \deg d\le4\). The retained nonzero score gives \(p(0)=0\). Pair with any \((1-T)r(T)\), \(\deg r\le4\): scalar quadrature is exact through degree eleven including \(T=1\), and (3) kills the second term. Therefore \(p/T\) is orthogonal to degree four for the positive weight \(T(1-T)\) on \([0,1]\). The degree-five Jacobi polynomial is its only nonzero possibility up to scale. Also \(p\ne0\), since \(C\ne0\) (the four late ratios are nonzero), so at least ten honest \(\nu_i\) are nonzero. We may hence scale the unique dependence to
\[
             p(T)=T J_5(T),\qquad
             J_5(T)\coloneqq
             \frac{(2T-1)(66T^4-132T^3+84T^2-18T+1)}{132}.             \tag{8}
\]
The rank of (7) is exactly eleven. Its whole three-dimensional kernel is thus isotropic.

Here is the consequence even when \(d\) vanishes at physical sites. Identify the row space in (7) using the signed pairing; its elements have entries \(p_0(T_i)+(\nu_i/\lambda_i)d_0(T_i)\). Multiplication by \(d\) gives the polynomial space \(d\,\mathbb R[T]_{\le6}+TJ_5\,\mathbb R[T]_{\le4}\). If \(g=\gcd(d,TJ_5)\) has degree \(h\), this space is \(g\,\mathbb R[T]_{\le10-h}\): the intersection of the two summands has dimension \(h+1\). Let \(L\) be the product of \(T-T_i\) over physical zeros of \(d\); by (8) these are simple roots of \(TJ_5\), so \(L\mid g\). Away from these zero sites, evaluation of the polynomial space is injective after dividing by \(L\), by the degree bound. The dimension lost on restriction is \(h\). It cannot exceed the number of sites omitted, so \(g=L\), and the whole coordinate space at these sites belongs to the signed row space.

Write \(P_0(T)\coloneqq T H(T)\). The kernel of (7) therefore consists of
\[
             u_i=\frac{d(T_i) f(T_i)}
                          {\lambda_i P_0'(T_i)},\qquad \deg f\le2 ,     \tag{9}
\]
including zero at the omitted sites. This follows by applying ordinary barycentric moment cancellation off the sites of \(L\), then multiplying back by \(d/L\). Isotropy of (9) says that the signed measure with masses
\(d(T_i)^2/(\lambda_i P_0'(T_i)^2)\) has zero moments through four. Consequently there is a polynomial of degree at most eight whose value at \(T_i\) is \(d(T_i)^2/(\lambda_i P_0'(T_i))\). Multiplying this polynomial by \(C\) and using the dependence (8) at each honest site gives the polynomial \((1-T)dJ_5\); both sides have degree at most eleven and agree at thirteen distinct points. In particular
\[
                             C\mid (1-T)dJ_5 .                         \tag{10}
\]

The second condition uses only exact scalar quadrature. With \(P(T)=T(T-1)H(T)\), write each scalar score as \(M(T_i)/P'(T_i)\) where
\[
 M(T)\coloneqq \int_0^1 \frac{P(T)-P(u)}{T-u}\,du+R_2(T),
 \qquad \deg R_2\le2.                                                   \tag{11}
\]
This describes all scores exact through eleven, by barycentric interpolation on the fifteen distinct scalar sites. The polynomial part of \(M J_5/H\) is
\[
 Q(T)\coloneqq
  \int_0^1\frac{T(T-1)J_5(T)-u(u-1)J_5(u)}{T-u}\,du.                    \tag{12}
\]
Indeed \(M/P\) has the same expansion through inverse degree fifteen as \(\int_0^1 (T-u)^{-1}\,du\), apart from the lower-degree adjustment \(R_2/P\), which cannot contribute here. Now \(C d+M J_5-QH\) has degree at most twelve and vanishes on all thirteen honest clocks by (3) and (8). Thus
\[
                              C d\equiv QH\pmod {J_5}.                  \tag{13}
\]
At any root of \(J_5\) not among the honest clocks, \(C\) and \(d\) both have nonzero value, since \(\gcd(Q,J_5)=1\). The four literal late ratios also specify \(d(T_i)=-T_iJ_5(T_i)/(\nu_i/\lambda_i)\). These conditions leave precisely a cubic interpolant plus one free multiple of the fixed quartic through the four late clocks. No individual score signs or nonzero-mass approximations were used.

## The terminal score fixes the remaining polynomial

Let \(W\) be the polynomial of degree at most eight used to derive (10), so \(CW=(1-T)dJ_5\). At the retained endpoint, \(P_0'(0)=H(0)\) and \(\lambda_0=-M(0)/H(0)\), hence \(W(0)=-d(0)^2/M(0)\). If \(d(0)\ne0\), the identity for \(CW\) would give \(C(0)d(0)+M(0)J_5(0)=0\). This contradicts the earlier polynomial identity \(C d+M J_5=QH\) at zero since \(Q(0)=5/27720\ne0\) and \(H(0)\ne0\). Thus \(d(0)=0\).

The terminal identity and the four late ratios now fix all of \(d\). The replay verifies that its degree is four, its root at zero is simple, and it is coprime to \(J_5\). Its cubic factor \(d/T\) is squarefree and does not vanish at \(1\). Moreover \(C(0)\ne0\) (otherwise \(C(0)=W(0)=0\) would give a double root of \(CW\) where \((1-T)dJ_5\) has a simple one), and \(\deg C\ge2\) since \(\deg W\le8\). Now \(C\) must contain the central root \(h=1/2\) and each noncentral Jacobi root among the honest clocks, by (13). It can contain no other Jacobi root. The fixed honest suffix, including \(b\), has no noncentral Jacobi clock.

Write \(J_4\) for the noncentral Jacobi quartic and \(H_f\) for the product over the eleven fixed honest clocks. In the quotient by \(J_4\), let \(R\) be the inverse of \(QH_f\); the replay checks that it exists. There are three exact cases:

- **Neither moving clock is a noncentral Jacobi root.** Up to scale \(C=(T-h)F\), where \(F\) is monic of degree one or two and divides \((1-T)d/T\). Equation (13) requires the residue of \(R(T-h)dF\) modulo \(J_4\) to be a scalar multiple of the monic quadratic \((T-x)(T-y)\). Its degree-three coefficient is nonzero in every case: the replay checks \(F=T-1\), each linear factor of \(d/T\), each such linear factor times \(T-1\), and each quadratic quotient of \(d/T\), by simple coprimality tests.
- **One moving clock is a noncentral root \(z\).** Cancel \(T-z\) at the three other Jacobi roots. The same residue modulo \(J_4/(T-z)\) must now be a scalar multiple of the remaining monic linear factor. Here \(F\) is constant or linear, and its possible roots are \(1\) and the roots of \(d/T\). Its degree-two coefficient is nonzero in the whole exact degree-four field of \(z\).
- **Both moving clocks are noncentral Jacobi roots.** Now \(C\) is proportional to \((T-h)(T-x)(T-y)\). At the two unmatched noncentral roots, (13) forces the two values of \(R(T-h)d\) to coincide. The exact multiplication matrix of this residue modulo \(J_4\) has squarefree characteristic polynomial, so its values at all four roots are pairwise distinct.

This contradicts order twelve for independently moving \(x,y\), with no restriction to the earlier rank-two prefix curve. Moving the first honest clock, changing the late ratios, letting the physical score support drop, or changing the head or the mirror falls outside the theorem.

Run `python3 erk12-f3-heun-independent-two-clock-order12-veto-20261204.py` with SymPy. It verifies the literal early rooted recurrences, the four late ratios, and all exact polynomial guards. The original-weight argument above is what makes the polynomial tests necessary. The replay is not a Lean formalization.
