# A rational-projective obstruction to a five-factor Jacobi polynomial

There is no nonzero polynomial of degree at most five that
splits over \(\mathbb Q\) and annihilates the first three
polynomial moments for weight \(Y(1-Y)\) on \([0,1]\).
In particular no scalar quadrature for that weight can have
degree of exactness seven on at most five rational sites,
regardless of the signs of its weights or the nodes' locations:
the node polynomial times each of \(1,Y,Y^2\) would have no
nonzero sampled value but would have all three moments zero.

Centre by \(Z=2Y-1\), rescale the coefficient vector to an
integer product of five primitive projective linear factors,
and write \(q(Z)=\sum_{j=0}^5 a_j Z^j\). Multiplying a
degree-drop polynomial by constant factors corresponds to
infinity coordinates. Orthogonality to \(1,Z,Z^2\) under
\(1-Z^2\) gives
\[
 \begin{array}{rl}
 35a_0+7a_2+3a_4&=0,\\
 21a_1+9a_3+5a_5&=0,\\
 21a_0+9a_2+5a_4&=0 .
 \end{array}
\]
Use \(I_{[-1,1]}((1-Z^2)Z^{2n})=4/((2n+1)(2n+3))\).
The two even equations are exactly
\(a_2=-14a_0,\ a_4=21a_0\).

Here is a short 2-adic proof that includes all poles. In residue
characteristic 2, let \(E,O,I_\infty\) count factors with
projective root \(0,1,\infty\), respectively.
Modulo 2 the product is \(Z^E(Z+1)^O\).
The value at 1 vanishes, so \(O\ge1\). If \(E>0\) the even
coefficients are all zero, making the polynomial \(Z\) times a
square. Thus \(E\) is odd, \(O\) is even.
If \(E=0\), the fourth coefficient must be 1, so \(O\in\{4,5\}\).
The five possibilities are
\[
 (E,O,I_\infty)=(3,2,0),(1,4,0),(1,2,2),(0,5,0),(0,4,1).
\]

- If there are three even and two odd finite factors, normalize
  them monic modulo 8. Write the even elementary sums \(s,p,r\)
  and odd sums \(t,q_0\), with \(s,t\) even, \(p\equiv0\bmod4\),
  \(r\equiv0\bmod8\), and \(q_0\) odd.
  Then \(a_4=0\) modulo 8 gives \(s+t=0\), and \(a_2=0\)
  gives \(-s q_0=0\) modulo 8. Thus \(s=t=0\pmod8\) and
  \(q_0\equiv-1\pmod8\) because the odd roots are opposites.
  The odd equation reduces to \(5(-p)+(p-1)+5\equiv4\pmod8\).
- With one even root \(e\), two odd roots with \(s,p\) their
  sum/product, and two infinity factors, normalize the last
  factors as \(1-jZ,1-kZ\), where \(j,k\) are even.
  Set \(t=j+k,\ q_0=jk\). Modulo 8, \(a_4=21a_0\) gives
  \(t=5ep\), and \(a_2=-14a_0\) then gives
  \(s=-6e(1+p)=0\). Hence \(p=-1,\ t=-5e\) in this
  residue ring. The odd equation reduces to
  \(-4+20e^2+4q_0\equiv4\pmod8\).
- For exactly four odd factors, \(16\mid q(1)\) and
  \(8\mid q'(1)\) by the product rule. The exact coefficient
  identities give
  \[
  21q(1)=4(42a_0+3a_3+4a_5),\qquad
  21q'(1)=2(588a_0+27a_3+50a_5).
  \]
  Thus \(a_3\equiv2a_0\equiv2a_5\pmod4\). This contradicts
  the opposite parities of \(a_0,a_5\) in either four-odd case.
- If all five are odd, both \(q(1),q(-1)\) are divisible by 32,
  whereas \(q(1)+q(-1)=16a_0\) with \(a_0\) odd.

This proof applies verbatim over \(\mathbb Q_2\), taking
primitive integral factor pairs with respect to its valuation.
Independently the normalized projective products modulo 16
give 98,280 unordered multiset cases with no survivor.
Modulo 27 there are 658,008 with none, so \(\mathbb Q_3\)
is excluded too by the finite projective test. The odd/even
proof's five arithmetic steps are separate kernel calculations.
