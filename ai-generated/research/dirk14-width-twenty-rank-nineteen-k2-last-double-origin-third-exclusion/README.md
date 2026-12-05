# The weighted origin cannot first appear after two proper Gaussian witnesses

**Theorem (real, scoped).** Consider the original real ordinary lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), with zero ordinary moving coupling, \(\dim U_r=2\), \(U_r\not\subset M_4\), and \((\dim M_4,\dim M_5)=(3,4)\). Causally project just the true \(M_2\) line in reflected physical order. The first retained weighted origin can be preceded by **at most one** distinct proper weighted label. This holds for every original terminal clock, with repeated raw proper clocks allowed. The placements before all proper witnesses or between the first two proper witnesses are not excluded. The unrestricted real order-fourteen bound is unchanged.

The [nonzero complement exclusion](../dirk14-width-twenty-rank-nineteen-k2-last-double-nonzero-complement-exclusion/README.md) gives a genuine weighted reflected origin among the first three distinct weighted labels. We exclude its third placement. The idea is to recover a triangular four-row test on the first proper witnesses from the actual physical array. The first two witnesses precede the origin, and therefore provide one additional scalar identity each. Two independent marked identities at the fourth contradict the resulting four-row test.

## 1. Keep the actual leading scalar equations and all repeated weights

Work in reflected physical order with \(Y=I-C\), the reversed transpose \(N\), the original ordinary vector \(\mathbf b\), and \(M_j=\operatorname{Ann}E_{13-j}\), where grade is tree size minus one. By the [actual adjoint support theorem](../dirk14-width-twenty-unmarked-rank-nineteen-adjoint-support-cap/README.md), \(M_2=\mathbb R\mathbf q\subset U_r\). As earned in the [origin-prefix proof](../dirk14-width-twenty-rank-nineteen-k2-last-double-origin-prefix/README.md), \(\mathbf q\) is clock-local and has a nonzero entry at the original terminal \(s\), the first reflected physical row. Its clock is \(\alpha=1-c_s\), and \(b_s\ne0\). Let \(\pi\) project off this line by eliminating row \(s\), and \(E\) reinsert zero at that position. The retained clock is \(X\), the vector is \(\mathbf v=\pi\mathbf b\), and \(N'=\pi NE\) is the literal principal submatrix on retained rows: \((NE\mathbf z)_s=0\) by lower triangularity in reflected order. Write \(\lambda=b_s/q_s\). Since the line has the single clock \(\alpha\), for a polynomial \(P\) the eliminated part of \(\mathbf b\odot P(Y)\) is exactly \(\lambda P(\alpha)\mathbf q\).

For \(JP(x)=\int_0^x P(t)\,dt\), define the retained primitive error and a retained head by
\[
\begin{aligned}
 R(P)&\coloneqq N'(\mathbf v\odot P(X))-\mathbf v\odot JP(X),\\
 \mathbf h&\coloneqq-\lambda\pi N\mathbf q .
\end{aligned}                                                     \tag{1}
\]
The original \(D_1=0\) and \(D_2\in M_2\) give exactly \(R(1)=\mathbf h\) and \(R(x)=\alpha\mathbf h\). Indeed the retained error equals the projection of the original error minus \(\lambda P(\alpha)\pi N\mathbf q\). By the true grade advance \(N\mathbf q\in M_3\). Write \(a,b,c,d\) for the first four distinct proper weighted labels, with row indices \(i_1<i_2<i_3<i_4\) their first retained occurrences with nonzero weight. They are distinct proper Gaussian nodes; zero coupling and the local complement at zero leave no other nonzero retained weighted labels. By the hypothesis being excluded, the first weighted origin is after \(i_2\) but before \(i_3\).

At \(i_1\) there is no previous retained weighted row. If \(h_{i_1}=0\), the two exact scalar equations at that row force its actual diagonal to be both \(a\) and \(a/2\), impossible. Hence \(\mathbf h\ne0\) and its lift \(-\lambda N\mathbf q\) spans \(M_3\) modulo \(M_2\). The actual bands are
\[
             \pi M_3=\mathbb R\mathbf h,\qquad
             \pi M_4=\mathbf h\mathcal P_1(X),\qquad
             \pi M_5=\mathbf h\mathcal P_2(X).
\]
Here and below head polynomials multiply entrywise. Through degrees two, three and four, \(R(P)\) belongs to these bands, respectively, since the original discrepancy is in \(M_{\deg P+1}\) and the correction is already in \(\pi M_3\). We also have the genuine marked equations \(N'\mathbf h\in\mathbf h\mathcal P_1(X)\) and \(N'(X\mathbf h)\in\mathbf h\mathcal P_2(X)\): advance \(-\lambda N\mathbf q\in M_3\) by \(N\), or by \(Y\) and then \(N\), and subtract only an \(N\mathbf q\) correction in the projection. In particular no \(U_r/M_2\) term occurs in any of these reads.

The cited origin-prefix proof makes every retained origin row before \(i_4\) head-silent and excludes every unweighted head-live row before \(i_4\). To handle weighted repeats, take \(P=x(x-a)(x-b)(x-c)\). Its weighted input on the entire strict prefix before \(i_4\) is zero, including at the origin. Thus \(0=v_j JP(X_j)+h_j L(X_j)\) there, with one polynomial \(L\) of degree at most two. The pinned exact inner-root test gives \(JP(a),JP(b),JP(c)\ne0\). Consequently at each of these three labels \(L\) is nonzero, and **every** weighted row of that label before \(i_4\) has the same \(h_j/v_j\) as its first weighted witness. All other rows strictly before \(i_4\) have no head contribution, and all origins have no anchored scalar contribution. This proves the equality for literal physical repeats, even if their weights have opposite signs.

## 2. A causal four-row test independent of the terminal clock

Put \(z=(a,b,c,d)^{\mathsf T}\) and \(H_j=h_{i_j}/v_{i_j}\). Define the four-row array by its actual taps:
\[
 T_{kj}\coloneqq\frac{1}{v_{i_k}}
           \sum_{\substack{\ell\le i_k\\X_\ell=z_j}}
                 N'_{i_k,\ell}v_\ell .                            \tag{2}
\]
No \(T_{kj}\) with \(j>k\) is nonzero, since \(i_j\) is the first weighted witness of that label. Also \(T_{kk}=N'_{i_k,i_k}\). By the preceding ratio equality, at all four rows \(T\) represents the actual outputs on anchored monomials \(\mathbf v\odot X^m\), \(m\ge1\), and on the marks \(\mathbf h,X\mathbf h\), divided at the witnesses by \(v_{i_k}\). Weighted origins in the prefix vanish on every such input; every unweighted row strictly before \(i_4\) also vanishes on them. The current row \(i_4\) has nonzero weight, and no earlier head value at label \(d\) is missed. For the unanchored input \(\mathbf v\), the same representation is valid at the first two rows only, because they precede the first weighted origin. There is no replacement tableau or assumption about the output of an unanchored probe at rows three and four.

The first row of
\[
          T\mathbf 1=z+H\quad(k=1,2),\qquad
          Tz=z^{\odot2}/2+\alpha H
\]
gives \((a-\alpha)H_1=-a^2/2\), so \(\alpha\ne a\). The degree-two primitive belongs to the constant head line, and evaluating it at that same row gives
\[
          Tz^{\odot2}=z^{\odot3}/3+\frac{a(4\alpha-a)}{3}H .
\]
In fact \(T_{11}=a+H_1\) and \((a+H_1)a^2-a^3/3
= a(4\alpha-a)H_1/3\) after using the preceding identity. Define an auxiliary four-row operator and rescaled head by
\[
       S\coloneqq T-\frac{\alpha}{a}H\mathbf e_1^{\mathsf T},
       \qquad
       G\coloneqq-\frac{a(a-\alpha)}{3}H .                         \tag{3}
\]
It remains lower triangular. The subtracted column has image in the head line and \(\mathbf e_1^{\mathsf T}z^{\odot m}=a^m\). Thus the monomial errors at degrees three and four change only by constant head coefficients, and the same is true of both marked equations, after rescaling their head. The complete paid tests are
\[
\begin{aligned}
 S\mathbf 1&=z-3G/a^2 &&(k=1,2\text{ only}),\\
 Sz&=z^{\odot2}/2,&
 Sz^{\odot2}&=z^{\odot3}/3+G,\\
 Sz^{\odot3}&=z^{\odot4}/4+G\odot U(z),&
 Sz^{\odot4}&=z^{\odot5}/5+G\odot V(z),\\
 SG&=G\odot L(z),&
 S(z\odot G)&=G\odot W(z),
\end{aligned}                                                    \tag{4}
\]
with \(U,L\) affine and \(V,W\) quadratic or lower. The first identity follows because the subtracted head coefficient is \(\alpha/a\), leaving \((1-\alpha/a)H=-3G/a^2\). The operator (3) is used only for the algebraic obstruction (4); it is not used to modify the actual diagonals or to infer a new physical zero tap.

## 3. The fourth row is incompatible with the marked equations

The first row of (4) has \(S_{11}=a/2\) and \(G_1=a^3/6\). On the second, the first three scalar equations give
\[
 \begin{aligned}
 S_{21}&=-\frac{b^2(a+b)}{2a(a-3b)},&
 S_{22}&=\frac{b(a-b)}{a-3b},&
 G_2&=-\frac{ab^2(3a-b)}{6(a-3b)} .
 \end{aligned}
\]
Both \(a-3b\) and \(3a-b\) are nonzero for all the tested roles. The first two rows therefore determine \(U,L\) by interpolation, and give the first two values of \(V,W\).

On the third row let \(y=G_3\). The first three anchored scalar equations solve uniquely for its three taps as affine functions of \(y\), by the Vandermonde matrix with rows of exponents \(1,2,3\) at \(a,b,c\). The equation \(SG=G\odot L(z)\) gives a quadratic in \(y\). Its leading and constant coefficients are nonzero by the exact check, so \(y\ne0\). The other scalar and marked equations determine \(V(c)\) and \(W(c)\) by dividing by \(y\); three values now determine each quadratic.

On the fourth row put \(u=G_4\). Four anchored scalar equations express its taps as affine functions of \(u\), using the exponents \(1,2,3,4\) at \(a,b,c,d\). The first marked equation has the form \(e_0+e_1u+e_2u^2=0\). Subtract \(d\) times that marked equation from the second. This cancels the term \(dS_{44}u\) exactly and gives \(f_0+f_1u=0\). In consequence
\[
                      e_0f_1^2-e_1f_0f_1+e_2f_0^2=0 .            \tag{5}
\]
This implication needs no division by \(f_1\) or by \(u\).

The exact replay evaluates (5) in the **whole quadratic algebra of the third-row equation**, not just on its linear factors. At each of three split primes, \(643,1321,2819\), the seven shifted Legendre roots are distinct, nonzero, and all 840 ordered quadruples pass. All denominators used before the third row and that quadratic's leading coefficient are units; its constant coefficient is a unit as well, allowing division by the class of \(y\). The expression in (5) is a unit in every quadratic algebra. One mode computes taps and polynomial values with Lagrange interpolation and uses the quotient norm. The other uses elimination, divided differences, and the three-by-three Sylvester determinant with a separate unit test.

To justify the characteristic-zero implication, normalize the degree-seven Gauss polynomial to monic at one of these good places. Its real roots are integral there and reduce bijectively to the seven simple residue roots. The quadratic in \(y\) is monic after division by its unit leading coefficient, so the actual \(y\) is integral at a place of its algebraic extension. The unit checks imply the nonvanishing of all needed ratios and of (5) after evaluation at **any** such residue root of the third-row quadratic, even if that root is not in the base residue field. Thus (5) cannot vanish over the reals. Neither the fourth head nor any coefficient of its affine condition is used as a denominator.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The physical and polynomial arguments above prove the scoped real exclusion; the replay supplies its exact finite arithmetic, not a whole-tableau Lean theorem.
