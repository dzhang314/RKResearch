# No extra dirty row can intervene after four live proper heads

**Scope.** Take the real marked width-20 order-14 \(C(2)\) chart with \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), and either no nonterminal clean row or just the literal clean origin. Suppose the fourth proper dirty debut has nonzero sixth head. Then the prefix through the fifth proper dirty debut has only the literal origin and the five distinct proper dirty rows after the four actual masks are cleared. All five proper heads are nonzero. In particular, the [first-five diagonal and Jacobi restrictions](../dirk14-width-twenty-marked-c2-uninterrupted-fifth-live-clock-flag/README.md) apply in this entire live-fourth subcase, including when there are later repeated dirty clocks. This does not exclude the whole subcase or a dead fourth.

The [rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) supplies exactly four literal axes \(K\), and the actual bands \(F_6=K+\mathbf w\mathcal P_1,\ F_7=K+\mathbf w\mathcal P_2\). Equal-clock dirty copies have unequal head values. The terminal cardinal gives \(wR=xD\) on dirties in the cleanless case, with \(\deg R\le2\), and the origin clean cardinal gives \(wR=D\) in the other case, with \(\deg R\le1\); \(D=L_7'/56\) is the fixed Lobatto derivative. Neither argument requires dividing by \(R\) on a repeated clock. The actual first diagonal equals its clock \(c_1\), so \(C(2)\) gives \(c_1^2=c_1^2/2\) and \(c_1=0\). Every nontrivial rooted input and every positive scalar power vanish there, so all pure directions, including the head, vanish there. The row is not a mask because its coordinate axis cannot lie in \(F_6\). It is the literal origin. Any later dirty numeric zero has nonzero head, by unequal heads in the cleanless case, and by \(D(0)=1\) in the clean-origin case.

The [first-three chronology](../dirk14-width-twenty-marked-c2-live-rank-three-chronology-transfer/README.md) supplies three distinct proper live heads before any added retained row. The same three-primitive detector extends to the gap after the third but before the fourth proper debut: the refunded inputs \(xV_3\mathcal P_2\) still vanish through the first extra row in that gap, where \(V_3\) is the first-three proper hull. The three independent primitive reads at the original first three heads span all quadratic multipliers. An extra dirty zero with live head would require all these multipliers to vanish at zero, and at an extra proper copy the unequal head values would require all to vanish at its clock. Neither can occur. It remains to exclude the first extra row after the fourth and before the fifth.

## 1. A four-node recurrence with the actual fourth diagonal

Let \(T\) be the principal array on dirty rows and the literal origin, in their original order; the masks and terminal do not participate in its causal reads. For \(f\in x\mathcal P_5\), add an affine multiple \(\mathbf w q\) of the true head to cancel the first three proper rows when their \(f/w\) values are affine. Write \(g=f(c)+\mathbf w q(c)\) on the retained rows. Subtracting all mask values is legitimate in original grade six, so \(Tg-(Jf)(c)\) has the genuine quadratic head form \(wQ_2\), where \(Jf(x)=\int_0^x f\). In particular \(Tg\) is zero at the literal origin and first three proper rows and equals \(\delta g(d)\) at the fourth proper clock \(d\ne0\), where \(\delta\) is its actual diagonal. All of the first four heads are nonzero.

Write \(U_3,U_4=(x-d)U_3\) for the first-three and first-four monic hulls and \({\rm DD}_j\) for divided difference on the first \(j\) proper clocks. The quadratic error bound at four nodes gives
\[
          {\rm DD}_4((Jf-\delta f)/w)=b\,{\rm DD}_3(f/w).
\]
Indeed the left vanishes whenever the right-hand difference vanishes: adding \(\delta q\) does not alter the third divided difference. Extend by linearity on \(x\mathcal P_5\) and call its proportionality constant \(b\). Set \(a=\delta-bd\) and
\begin{equation}
             M_j\coloneqq\sum_{i=1}^4\frac{z_i^j}{w_iU_4'(z_i)} .
\end{equation}
For \(f=x^k,\ k=1,\ldots,6\), \(u=k+1\), the exact relation is
\begin{equation}
                  (1-ub)M_{k+1}=u a M_k.
                  \tag{1}
\end{equation}
We use all six coefficients, which only spend original scalar primitives through degree six.

## 2. An inserted numerical origin would give an incompatible recurrence

At an extra zero row with nonzero head \(w_0\), let its literal tap from the fourth proper dirty be \(h\) and its actual diagonal \(\epsilon\). For compensated \(g\), its only remaining retained read is \(h g(d)+\epsilon w_0q(0)\). Since \(Jf(0)=0\), the third divided difference of \(Tg/w-Jf/w\) on the first three proper clocks and zero yields
\[
  \sum_{i=1}^{3}\frac{Jf(z_i)-\epsilon f(z_i)}
                         {w_i z_i U_3'(z_i)}
                    =B\,{\rm DD}_4(f/w)+\xi\,{\rm DD}_3(f/w).
\]
To see the exact constants that matter, on the compensation subspace,
\(g(d)=w_4 U_3(d){\rm DD}_4(f/w)\) and
\(q(0)=U_3(0)\sum_{i=1}^3 f(z_i)/(w_i z_i U_3'(z_i))\) by interpolation. Thus \(B=h w_4 U_3(d)/(w_0U_3(0))\); \(\xi\) just extends off that subspace. Test \(x^k\) and use \(U_4'(z_i)=(z_i-d)U_3'(z_i)\) for \(i\le3\). With \(e=\epsilon+B-\xi d\), this gives
\begin{equation}
              (1-u\xi)M_{k+1}-(d+u e)M_k+u\epsilon d M_{k-1}=0
                 \qquad(k=1,\ldots,6;\ u=k+1).
                 \tag{2}
\end{equation}
In particular the actual tap and actual extra diagonal have not been set to zero.

If \(a\ne0\), use (1) at \(u,u-1\) in (2) for \(u=3,\ldots,7\), clearing denominators. With \(D_u=1-ub\) this gives \(P(u)M_k=0\), where
\[
 P(u)=a(u-1)\{ua(1-u\xi)-(d+ue)D_u\}
                    +u\epsilon dD_{u-1}D_u .
\]
The degree is at most three and \(P(0)=ad\ne0\). If no \(D_u\) for \(u=2,\ldots,7\) vanishes, \(M_1,\ldots,M_7\) are all nonzero by (1) and Vandermonde. Otherwise its sole zero \(u_0\) forces \(M_1,\ldots,M_{u_0-1}=0\) and all subsequent moments up to \(M_7\) nonzero. Four consecutive zeros are impossible: the four distinct nonzero nodes and nonzero barycentric weights give an invertible Vandermonde at any four consecutive powers. Thus \(u_0\le4\). For \(u_0\le3\) there are still at least four nonzero \(M_k\) for \(u=k+1=3,\ldots,7\), contradicting the nonzero cubic. In the remaining \(u_0=4\) case, \(M_1=M_2=M_3=0\), \(M_0\ne0\), and \(M_4,M_5,M_6\ne0\). Equation (2) at \(k=1\) gives \(\epsilon=0\), and at \(k=3\) it gives \(\xi=1/4=b\). For \(k=4,5,6\), (1) and (2) then require \(d=u(a-e)\) at three distinct \(u\), impossible since \(d\ne0\).

If \(a=0\), (1) makes all \(M_2,\ldots,M_7\) zero except possibly one. The only positions avoiding four consecutive zeros are \(M_4\) or \(M_5\). Let \(e_j\) now denote elementary symmetric functions of the four proper nodes. The hull recurrence
\(M_{j+4}=e_1M_{j+3}-e_2M_{j+2}+e_3M_{j+1}-e_4M_j\)
at \(j=2,3\) gives \(e_2=e_3=0\) for a sole \(M_4\), or \(e_1=e_2=0\) for a sole \(M_5\). The latter makes the sum of squares of the four nonzero real nodes zero. The former does the same for their reciprocals, since \(e_1(1/z)=e_3(z)/e_4(z)\) and \(e_2(1/z)=e_2(z)/e_4(z)\). This excludes the inserted numeric origin without using any fifth proper read.

## 3. An inserted proper copy has the same obstruction as a dead fifth

Let the extra dirty row have clock \(r\) equal to one of \(z_1,\ldots,z_4\), and a different head \(w'_r\) from the earlier \(w_r\ne0\). Define \(\mu=1-w'_r/w_r\ne0\). Comparing the same quadratic error \(Q_2(r)\) at the two rows and using the actual extra tap \(h\) and diagonal \(\epsilon\) gives
\[
 \begin{split}
  g_{\rm extra}&=\mu f(r)+(w'_r/w_r)g_{\rm old},\\
  \mu Jf(r)&=h g(d)+\epsilon g_{\rm extra}-(w'_r/w_r)(Tg)_{\rm old}.
 \end{split}
\]
If the old row is in the first three, both its terms are zero; if it is the fourth, \(g_{\rm old}=g(d)\) and \((Tg)_{\rm old}=\delta g(d)\). Thus in either case the pair of actual reads gives
\[
             Jf(r)-\epsilon f(r)
                  =B\,{\rm DD}_4(f/w)+\xi\,{\rm DD}_3(f/w)
\]
with some constants, with no division by \(w'_r\). This is exactly the second recurrence in the [dead-fifth proof](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md#1-the-first-four-and-the-dead-fifth-would-force-ordinary-tdt-moments), after clock dilation by \(r\) and dividing the row coefficients by \(r\). The first recurrence there is (1). Its exact calculation uses no assumption that its normalized clock \(1\) is different from the four nodes; only those four themselves must be distinct and nonzero. Hence the four normalized barycentric moments through degree six are those of \(2t\,dt\).

The unequal heads at the proper copy and the same fixed product identity on both rows force \(R(r)=D(r)=0\). Multiplying those four moments by \(D(rt)\) gives zero, since the weights become interpolation numerators of degree at most two divided by \(U_4'\), under either fixed product identity. This step does not divide by \(R(r)\). The same Lobatto integral in the [dead-fifth proof](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md#2-the-fixed-lobatto-numerator-gives-the-contradiction) is \(L_7(r)/(56r)\ne0\), contradicting the claimed moments. No first extra proper repeat is possible.

Thus the next retained row after the fourth is the distinct fifth proper dirty debut. The pinned dead-fifth theorem makes its head nonzero, and the subsequent diagonal and Jacobi analysis legitimately applies. Later interpositions were not tested.

## Replay

The two exact modes check the new extra-zero divided difference, coefficient branching, compressed polynomial comparison and actual repeat-row reduction. The real reciprocal-square and chronological arguments are mathematical, not a standalone Lean theorem or a new unrestricted stage floor.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
