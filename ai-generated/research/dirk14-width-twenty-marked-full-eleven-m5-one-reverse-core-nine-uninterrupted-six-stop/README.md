# One-core M5 nine-clock pole: uninterrupted sixth clean debut excluded

**Theorem (real, scoped).** In the original width-twenty order-fourteen \(M_5\)-double rank tuple \((13,15,16,18,19,20)\), with one reverse invariant core, nine dirty clocks and zero numerical reverse-head pools, an extra unweighted coordinate must occur strictly between the fifth and sixth proper clean debuts in the actual reflected quotient. This is in addition to the [uninterrupted first five](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-nine-clean-five/README.md). It excludes the uninterrupted sixth even when the forward pole is at numerical one. It does not exclude all interpositions or the entire nine-clock cell.

The extra scalar condition is supplied by the original forward quartic head profile. Its effect on the reflected pencil is independent of the as-yet unknown pole \(\rho\).

## 1. The actual six-clean pencil

Use the [sixth diagonal theorem](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-nine-sixth-peer/README.md) and its two earlier pins. Suppose there is no extra before sixth. In the actual reverse causal quotient by the clock-local \(d\)-line, the first zero clock is the literal terminal with nonzero scalar base and zero head. Then the first six proper clean clocks \(t_i\) are the six distinct interior roots of \(D=L_7'/56\), in their actual chronology, and the sixth diagonal is zero. Write \(q_i,\beta_i\) for the projected true grade-five head and base at the clean representatives; both are nonzero. For scalar degree at most six and mark of degree at most three, the true projected primitive law is
\[
                 T(\beta p+qR)-\beta Jp\in q\mathcal P_4,
                       \qquad Jp(x)=\int_0^x p(t)\,dt .
\]
This uses \(q\mathcal P_3\subset M_6\), its true \(M_7^0\) advance, and the actual same-clock omission by \(d\).

Put \(V_j(x)=\prod_{i=1}^j(x-t_i)\), and \(\ell_j(f)=\sum_{i\le j}\beta_i f(t_i)/(q_i V_j'(t_i))\) for \(j=5,6\). An anchored scalar \(p\in x\mathcal P_5\) admits a degree-three mark \(R\) matching \(\beta p+qR=0\) on the first five proper rows precisely when \(\ell_5(p)=0\), by ordinary interpolation. It is also zero at the literal zero row because its head is zero. Lower triangularity and the sixth's zero diagonal give zero output through sixth. The true residual on the first six therefore implies \(\ell_6(Jp)=0\). The functional \(\ell_5\) is nonzero on this scalar space (evaluation at the first five distinct nonzero clocks is onto). Thus \(\ell_6(Jp)=\gamma\ell_5(p)\) for some real \(\gamma\).

Put \(d_*=t_6\) and \(\omega_i=\beta_i/(q_i V_6'(t_i))\). For \(p=x^k\), \(1\le k\le6\), the identity gives
\[
 A(\gamma)\boldsymbol\omega=0,\qquad
 A(\gamma)_{ki}=t_i^{k+1}
                 -\gamma(k+1)(t_i-d_*)t_i^k .
\tag{1}
\]
In particular \(\det A(\gamma)=0\). The last column has no \(\gamma\); the determinant and every cofactor have degree at most five.

## 2. The quartic forward profile gives an independent row on the same vector

Switch temporarily to original forward clocks, writing \(x_i=1-t_i\). In their original order the nine dirty numerical labels are the seven nonterminal Lobatto nodes (zero and the six roots of \(D\)), and two off-grid labels \(\rho,\sigma\). Put \(G=X D(X)\) and \(V(X)=(X-\rho)(X-\sigma)G(X)\). The original orthogonal lifts at these dirty clocks satisfy \([qh]_x\ne0\), where brackets mean the sum over the nonterminal clock fibre. The exact pairing of \(q\mathcal P_4\subset M_7^0\) with \(h\mathcal P_3\subset E_6\) gives
\[
                           \sum_{V(x)=0}[qh]_x x^k=0
                                     \qquad (0\le k\le7).
\]
The Vandermonde nullspace on the nine distinct labels is one-dimensional. Its residue vector gives \([qh]_x=\kappa/V'(x)\) with \(\kappa\ne0\).

On the grid, the exact nine-pole profile is \(f=(C-\rho I)h\), with \(f=0\) on the clean class and \(f=P_4(x)\ne0\) on the other class for a polynomial \(\deg P_4\le4\). The clean projected \(q_i\) is the **original pooled \(q\) on that clean class**: away from the core there is just one row; at a core-grid triple projection sums the duplicated class's two entries; at off-grid core no grid row changes. Thus the zero numerical \(q\)-pool gives
\[
               [qh]_{x_i}=-q_i\frac{P_4(x_i)}{x_i-\rho}.
\]
Using the just-earned residue and \(V'(x_i)=(x_i-\rho)(x_i-\sigma)G'(x_i)\), this gives the exact polynomial samples
\[
               P_4(x_i)=\frac{-\kappa}{q_i (x_i-\sigma)G'(x_i)}.
\tag{2}
\]
No \(\rho\) remains. In particular equality of clean and dirty clocks does not equate their raw signed weights.

Since \(P_4\) has degree at most four on six distinct interior nodes, the leading interpolation coefficient vanishes:
\[
        \sum_{i=1}^6\frac{P_4(x_i)}{\prod_{j\ne i}(x_i-x_j)}=0 .
\]
Let \(s_*=1-\sigma\), and let \(B(x_i)=\beta_i\) be the ordinary nonzero Lobatto mass at the clean representative. Substituting (2), using \(V_6'(t_i)=-\prod_{j\ne i}(x_i-x_j)\), yields
\[
                   \sum_{i=1}^6
                    \frac{\omega_i}{B(x_i)G'(x_i)(s_*-t_i)}=0 .
\tag{3}
\]
All divisors here are nonzero: \(s_*\) is off the interior grid, \(B\) is the positive fixed Lobatto rule, and the proper \(G\)-roots are simple. For the arithmetic it suffices that \(B(x_i)\) is the integral of the scalar cardinal on the eight fixed Lobatto nodes; no special closed form for the weights is assumed.

## 3. Exact finite exclusion

The true forward first-three clock law says exactly one of those clocks is \(\sigma\), with the other two fixed proper roots of \(D\). Thus \(s_*=1-\sigma\) satisfies one of
\[
\begin{gathered}
  ab(a+b)+(a^2-4ab+b^2)(1-s_*)=0
                         &&(a,b\hbox{ distinct, unordered fixed roots}),\\
  (b+c)(1-s_*)^2+(b^2-4bc)(1-s_*)+b^2c=0
                         &&(b,c\hbox{ distinct, ordered fixed roots}).
\end{gathered}
\]
The first case is the position of \(\sigma\) third; the symmetry of the first two clocks gives the second family. We include every role, not just those whose unknown real \(\sigma\) passes other guards.

Multiply (3) by \(\prod_i(s_*-t_i)\). If \(w(\gamma)\) is the first column of the adjugate of \(A(\gamma)\), the resulting row annihilates \(w(\gamma)\): that column is zero or in the line of \(\boldsymbol\omega\) when the rank is five; at lower rank every cofactor is zero. It follows that the two polynomials
\[
 \det A(\gamma),\qquad
 \Xi(\gamma,s_*)=
       \sum_i\frac{w_i(\gamma)}{B(x_i)G'(x_i)}
                             \prod_{j\ne i}(s_*-t_j)
\]
have a common root in \(\gamma\). For both good split places, the first determinant has degree five and a unit leading coefficient. The second's norm modulo this degree-five determinant, a polynomial of degree at most twenty-five in \(s\), is computed by the determinant of multiplication by \(\Xi\) in the five-dimensional quotient. The replay verifies it coprime to all 45 candidate polynomials for every distinguished sixth label. The five earlier roles need not be ordered in these tests: permuting those columns only permutes the sample vector and changes harmless determinant signs.

For the real implication, the roots of monic \(D/429\) are integral at either good place and reduce bijectively to the six checked residues. The leading coefficients of the \(\sigma\)-conditions and of \(\det A\) are units in every role; hence \(s_*,\gamma\) are algebraic and integral at a place of their common number field over the prime. Every cardinal division, integration denominator, proper derivative and ordinary mass used in (3) reduces to a unit in the replay. If both determinant and \(\Xi\) vanish at the real pair, reduction gives a common root there in the algebraic closure of the residue field. Multiplication by \(\Xi\) in the finite quotient would not be invertible (evaluate at that common root), so its norm would vanish at the reduced \(s_*\), contrary to the checked gcd. This includes all algebraic conjugates; no arbitrary original tableau coefficient is specialized.

Thus the sixth clean proper debut cannot be uninterrupted after the first five.

## Replay

The direct pins supply the original nine-clock spaces and both physical prefix/suffix facts, including the zero sixth diagonal in this case. Both exact modes run the two modular norm calculations; the scalar cardinal weights are evaluated directly and the norm polynomial is reconstructed at 26 consecutive residues with its paid degree bound. No unrestricted lower-bound increase or whole-tableau Lean-native certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
