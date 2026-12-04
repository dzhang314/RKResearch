# The marked singleton two-clean fifth head has no remaining placement

**Scope.** Consider a real ordinary lower-triangular order-14 tableau of physical width 20 in the marked \(C(2)\) chart \(b_s\ne0\), \(c_s=1\), \(e_6=13\), \(e_7=15\), \(e_{11}=19\). There cannot be thirteen singleton \(q\)-dirty rows, four literal joint-zero ghost axes \(K\), two weighted nonterminal \(q\)-clean rows, and a genuine visible fifth head with \(f_5=4\). The [missing-mask reduction](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-single-cut/README.md) left the proper clean row after exactly six or seven dirties, with an available fourth pivot and a failed fifth pivot. We close both placements using the fourth pivot; no fifth or sixth tap is assumed beyond that prior reduction. This does not exclude the entirely silent \(f_5=3\) case or the unrestricted marked \(C(2)\) chart.

Use the physical terminal-normalized representative, which preserves the true ranks, \(C(2)\), and the original order. The two actual clean rows are the literal first origin and one proper fixed Lobatto clock \(r\). Use the nonzero scalar rescaling \(D=L_7'/56\) of the shifted Legendre derivative, and its exact quotient \(P=D/(x-r)\); scaling \(P\) only rescales the head. The normalized true head \(\mathbf w\) equals \(P(\mathbf c)\) on the singleton dirty rows and is zero on both clean rows, \(K\), and the terminal. We have the actual pure bands
\[
  F_6=K+\mathbf w\mathcal P_1(\mathbf c),\qquad
  F_7=K+\mathbf w\mathcal P_2(\mathbf c).
\]
We use the full literal \(K\) refund at grade **six** only. No literal grade-five refund is assumed.

## 1. An explicit fourth row gives proportional divided differences

The fourth dirty diagonal vanishes. Indeed, the available fourth pivot in the earlier packet produces a grade-five principal input zero on the first three dirties and the initial clean, and nonzero at the fourth. Its genuine quadratic commutator multiplier vanishes on the first three live heads and therefore vanishes identically. Its diagonal term at the fourth gives the claimed zero diagonal.

All dirty heads preceding the proper clean are nonzero. The actual proper-clean column has dirty values proportional, after including the genuine quadratic remainder, to \(J(xP)+P Q_2\), with \(\deg Q_2\le2\) and \(Jf(x)=\int_0^x f(t)\,dt\). The column is zero on earlier dirty rows by triangularity. If one of those clocks were a root of \(P\), the value there would be a nonzero multiple of \(J(xP)\) at another proper Lobatto root. The replay directly checks the product of these thirty ordered distinct-root values modulo 1237 and 1361, obtaining 263 and 141 for the stated normalization of \(D\). The leading coefficient and discriminant of \(D\) are units at both primes, so the true six roots are integral and have distinct reductions. This certifies the primitive nonvanishing in characteristic zero.

In addition, none of the first four dirty clocks is zero. To see this, take the scalar inputs
\[
  f\in x\prod_{i=1}^{3}(x-u_i)\,\mathcal P_2 ,
\]
where \(u_i\) are the first three distinct proper dirty clocks. After using the genuine \(K\) directions at grade six, these inputs and their \(A\)-images vanish through the third proper dirty row. They also vanish at the fourth dirty row if that fourth clock is zero: its diagonal is zero. The scalar primitives at the first three proper dirty clocks have rank three, since a primitive in their kernel has double roots at all three \(u_i\) and at zero, but degree at most seven. If a dirty origin occurred before the third proper row or was the explicit fourth dirty row, the primitive would also read zero at that origin. As \(P(0)\ne0\), the true quadratic pure multiplier would vanish at zero and leave only two dimensions for the three independent proper reads. This excludes any dirty origin among the first four.

Let \(z_1,z_2,z_3,z_4\) be these four actual dirty clocks. For a scalar \(f\in x\mathcal P_5\), the values \(f(z_i)/P(z_i)\) on the first three clocks are affine precisely when their second divided difference is zero. In that event, add a genuine affine head multiple to \(f(\mathbf c)\) to cancel exactly those three dirty inputs, and clear \(K\) at grade six. The actual \(A\)-images vanish through the explicit fourth. Hence the third divided difference of \(Jf/P\) on the first four clocks is zero, by the quadratic seventh band. The former divided difference is a nonzero functional on \(x\mathcal P_5\) (evaluation on the three distinct nonzero clocks is onto). Thus the latter is a scalar multiple \(\eta\) of the former.

To write this identity on monomials, put
\begin{equation}
 \omega_i\coloneqq\frac{1}{P(z_i)\prod_{j\ne i}(z_i-z_j)},\qquad
 M_k\coloneqq\sum_{i=1}^4\omega_i z_i^k .
\end{equation}
In the three-node divided difference the \(i\)-th coefficient is the corresponding four-node coefficient multiplied by \(z_i-z_4\); the fourth coefficient becomes zero. Testing the proportionality on \(x^k\) gives
\[
  (1-(k+1)\eta)M_{k+1}=-(k+1)\eta z_4 M_k,\qquad 1\le k\le6 .
\]
Here \(\eta\ne0\), because otherwise the four successive zero moments \(M_2,\ldots,M_5\) and the distinct nonzero clocks would force all \(\omega_i=0\).

## 2. The proportionality determines the normalized cubic and the head values

Let \(d=z_4\), \(t_i=z_i/d\), and \(\sigma=1/\eta\). Thus \(t_4=1\) and the first three \(t_i\) are distinct from zero and one. Define
\begin{equation}
 U(t)\coloneqq\prod_{i=1}^3(t-t_i),\qquad
 V(t)\coloneqq(t-1)U(t),\qquad
 \nu_i\coloneqq\frac{1}{P(dt_i)V'(t_i)} .
\end{equation}
Since \(\omega_i=d^{-3}\nu_i\), the preceding six moment identities are equivalent to
\[
  \sum_{i=1}^4 \nu_i t_i
      \big[t_i(1-t_i)\varphi'(t_i)
          +(2-(2-\sigma)t_i)\varphi(t_i)\big]=0,
       \qquad \varphi\in\mathcal P_5 .
\]

First take \(\varphi=V\ell\) with \(\ell\in\mathcal P_1\). The first three weights \(t_i^2(1-t_i)/P(dt_i)\) annihilate affine polynomials, so they are proportional to \(1/U'(t_i)\) by three-node interpolation. There is consequently a nonzero scalar \(h\) such that
\[
  P(dt_i)=h\,t_i^2(1-t_i)U'(t_i)\quad(i\le3).
\]
Taking \(\varphi=U\) gives \(\sigma/P(d)=\sum_{i=1}^3 t_i^2/P(dt_i)=1/(hU(1))\), where the last equality is the partial fraction identity for \(1/U\) at one. Thus \(P(d)=\sigma h U(1)\).

For each of the first three nodes, take the degree-two cardinal \(\ell_i\) of that node among \(t_1,t_2,t_3\) and set \(\varphi=(t-1)\ell_i^2\). At the other two interior nodes the value and derivative are zero, and the endpoint term at one is zero. At \(t_i\), use \(2\ell_i'(t_i)=U''(t_i)/U'(t_i)\). This yields
\[
 t_i(1-t_i)U''(t_i)+(2-(3-\sigma)t_i)U'(t_i)=0 .
\]
The polynomial on the left has degree at most three and leading coefficient \(3(\sigma-5)\), so
\[
 t(1-t)U''+(2-(3-\sigma)t)U'+3(5-\sigma)U=0 .
\]
Its three lower coefficient equations successively exclude \(\sigma=7,6,5\), and give
\[
 U(t)=t^3-\frac{12}{7-\sigma}t^2
       +\frac{36}{(7-\sigma)(6-\sigma)}t
       -\frac{24}{(7-\sigma)(6-\sigma)(5-\sigma)}.
\]
Since \(U(1)\ne0\), the numerator \((1-\sigma)(2-\sigma)(3-\sigma)\) of \(U(1)\) also excludes \(\sigma=1,2,3\).

## 3. The fixed Lobatto polynomial cannot fit these four head values

Use the cleared polynomial \(W=(7-\sigma)(6-\sigma)(5-\sigma)U\). Define
\begin{equation}
  G(t)\coloneqq P(dt),\qquad
  F(t)\coloneqq t^2\big((1-t)W'(t)+\sigma W(t)\big).
\end{equation}
By the four head evaluations, \(G-\alpha F\) is divisible by \((t-1)W(t)\) for some nonzero scalar \(\alpha\). Both polynomials have degree at most five, so
\[
 G-\alpha F=(A+Bt)(t-1)W
\]
for some scalars \(A,B\). Because \(F\) has zero constant and linear coefficients and \([(t-1)W]_{t=0}=24\), the constant and linear coefficients determine \(A,B\) uniquely. Subtracting their contribution from \(G\) leaves coefficients \(R_2,\ldots,R_5\) proportional to \(F_2,\ldots,F_5\). In these expressions the subscripts denote coefficients of the indicated powers of \(t\). Since \(F_2=60(3-\sigma)\ne0\), the three equations are \(F_2R_j-F_jR_2=0\) for \(j=3,4,5\).

The replay builds these exact equations using
\[
  D(x)=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1
\]
and the synthetic quotient at \(r\), where \(D(r)=0\). Each equation has a factor \(\sigma-3\), which is nonzero on the candidate chart. After clearing rational content and that factor, the three polynomials have \(d\)-degrees \(3,4,5\). The characteristic-zero Gröbner basis over the degree-six field of \(r\) is
\[
   d^3,\qquad d(\sigma-5),\qquad(\sigma-3)(\sigma-5).
\]
In particular \(d=0\), which contradicts the actual nonzero fourth dirty clock. This proof uses the exact irreducibility check for \(D\), so the calculation applies to every real root \(r\) of \(D\).

A separate exact elimination avoids choosing the field embedding. The resultants in \(d\) of the degree-three equation with the two others, reduced modulo \(D(r)\), have \(\sigma\)-degrees 12 and 15. Dividing both by the exact permitted factor \((\sigma-3)(\sigma-5)^3\) leaves degrees 8 and 11. Those two resulting polynomials have the same degrees and are coprime at all six roots of \(D\) at each of the split primes 1237 and 1361. This is a certified nonzero second resultant in characteristic zero: its coefficients are integral at those primes (reducing modulo \(D\) only divides by its leading coefficient 429), and any algebraic \(r\) is integral at a place above either prime. If the characteristic-zero second resultant vanished at \(r\), it would vanish at the residue root as well, contradicting the fixed-degree coprimality check. The moving \(\sigma\) and \(d\) are not reduced modulo a prime.

Thus both remaining proper-clean placements from the missing-mask packet are impossible. No numerical optimization, sign assumption, or whole width-20 exclusion is involved.

## Replay

The fast path verifies the two exact first resultants and the split-place guard for their second resultant. The direct path computes the characteristic-zero Gröbner basis in the actual fixed-root number field. These checks support the stated exact rank case, not a new standalone Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
