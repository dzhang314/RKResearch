# Complete corefree zero-pool exclusion for the two remaining full-eleven double placements

**Theorem.** There is no original real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen with
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})
 \in\{(13,15,16,18,19,20),(13,15,17,18,19,20)\}
\]
whose maximal reverse clock-invariant core is zero and whose genuine escaping reverse head \(q\) has zero signed numerical pool at every clock.

This closes both zero-pool corefree charts, without an extra \(C(2)\), forward-mask-rank, or physical-row-placement hypothesis. Nonzero \(q\)-pools and nonzero reverse core remain separate. In particular, the unrestricted real DIRK14 lower bound is not increased by this theorem alone.

## 1. The only surviving case has nine zero-pool labels and missing fifth refund

Use the [nine-label exact pole reduction](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-nine-zero-pole-chronology/README.md). The genuine cyclic high reverse bands give a causal scalar-primitive correction of rank at most \(n-5\), where \(n\) is the number of dirty numerical labels. The three-debut detector gives rank at least three; the physical count, with the literal terminal and at least two dirty rows per zero pool, gives \(8\le n\le9\). The [complete eight-label obstruction](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-eight-zero-complete/README.md) excludes \(n=8\).

For \(n=9\) the pole reduction earns \(C(2)\), nine actual dirty pairs, one literal joint-zero ghost, and the terminal. Use the [full fifth refund exclusion](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-nine-zero-full-refund-complete/README.md) and the [actual missing-refund cut](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-nine-zero-missing-refund-sigma-cut/README.md). The genuine forward spaces satisfy
\[
 F_4=K+\mathbb R I_\rho,\quad F_5\cap U=F_4,\quad\dim F_5=4,\quad
 U=K+\mathbb R I_\rho+\mathbb R I_\sigma,\quad
 F_6=U+h\mathcal P_2,\quad F_7=U+h\mathcal P_3 .
\tag{1}
\]
Here \(\rho,\sigma\) are distinct ordinary-zero pair labels, neither among the seven nonterminal Lobatto labels. In particular \(\sigma\ne0\). The full forward clock-invariant pure subspace is \(U\).

Let \(T=\pi A E\) be the lower triangular causal numerical quotient, with the actual clock-commuting elimination map \(\pi\) and causal section \(E\) along \(U\); write \(\beta=\pi\mathbf1\), \(g=\pi h\). The quotient has the same numerical chronology and primitive laws as in the preceding pinned proofs. By [the complete early-extra exclusion](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-nine-zero-missing-refund-no-early-extras/README.md), the literal initial origin (base one, head zero) is followed by five uninterrupted proper numerical debuts with base one and nonzero heads \(g_i\). Write their clocks \(t_1,\ldots,t_5\). These are distinct nonzero roots of the fixed polynomial
\[
      D(X)=429X^6-1287X^5+1485X^4-825X^3+225X^2-27X+1 .
\tag{2}
\]
There is no numerical interpolation row before the fifth among these other than the literal origin and the preceding proper debuts.

We use two distinct already earned laws. If \(Jp(X)=\int_0^X p(t)\,dt\), the genuine full degree-six bank gives
\[
 T(\beta p+gQ)-\beta Jp\in g\mathcal P_3
             \quad(\deg p\le6,\;\deg Q\le2).
\tag{3}
\]
For the grade-five bank only, the actual combined missing-component cut is
\[
 Y=\beta p+gR,\qquad
 \deg p\le5,\quad\deg R\le1,\quad p(\sigma)+\lambda(R)=0,
 \qquad (CT-TC-T^2)Y\in g\mathcal P_3.
\tag{4}
\]
The preceding actual bilinear cut proof establishes that no nonzero anchored cut match of an affine \(R\) with \(R(\sigma)=0\) can vanish at the first five proper headed debuts. We do not replace the grade-five cut by a full grade-five scalar bank.

## 2. The fifth proper numerical diagonal must vanish

Choose \(R=X-\sigma\). Interpolate \(p\in X\mathcal P_4\) to satisfy
\[
     p(t_i)=-g_i R(t_i)\quad(1\le i\le4),\qquad
     p(\sigma)=-\lambda(R).
\tag{5}
\]
The five interpolation labels are distinct nonzero, so this anchored interpolation is uniquely possible: interpolate \(p(X)/X\) on these five labels. At the origin \(p(0)=0\) and \(g=0\). Thus \(Y\) in (4) vanishes on the full strict prefix of the fifth proper numerical debut. Its fifth coordinate is nonzero by the preceding true no-five-match result, since \(R\ne0\) and \(R(\sigma)=0\).

The commutator in (4) has zero coordinates on the strict prefix by lower triangularity. Its cubic multiplier therefore vanishes at \(t_1,\ldots,t_4\), where the head is nonzero. It is identically zero. At the fifth proper row, earlier \(Y\) and \(TY\) coordinates vanish, the diagonal terms in \(CT-TC\) cancel, and the commutator coordinate is exactly
\[
                         -T_{55}^{\,2}Y_5 .
\]
Here the indices \(1,\ldots,5\) enumerate the proper numerical debuts, not the initial literal origin. Since \(Y_5\ne0\), the actual fifth proper numerical diagonal is zero. This uses only the cut in (4); no additional grade-five directions have been refunded.

## 3. A new consequence of the full degree-six bank

Put \(V_j(X)=\prod_{i=1}^j(X-t_i)\),
\[
 \omega_i=\frac{1}{g_i V_5'(t_i)},\qquad
                 \ell(p)=\sum_{i=1}^5 \omega_i p(t_i).
\tag{6}
\]
Each \(\omega_i\ne0\). For \(p\in X\mathcal P_5\), a quadratic mark \(Q\) can match the scalar input on the first five headed proper labels if and only if
\[
                              \ell(p)=\ell(Xp)=0 .
\tag{7}
\]
Indeed the unique degree-at-most-four interpolant of the values \(p(t_i)/g_i\) has degree at most two exactly when its top two coefficients vanish. The leading coefficient is \(\ell(p)\). On its zero set, the next coefficient is \(\ell(Xp)\). These two functionals are independent on the anchored scalar space, since evaluation onto those five distinct nonzero labels is surjective and \(\omega_i\ne0\).

For any \(p\) on their common kernel, take \(Q(t_i)=-p(t_i)/g_i\) there. The input in (3) vanishes at all first five proper debuts and the literal origin. So do all these numerical outputs, by causality. Consequently \(Jp(t_i)/g_i\) interpolate to a cubic, and \(\ell(Jp)=0\). This proves that as functionals on \(X\mathcal P_5\)
\[
                              \ell(Jp)=\ell(Lp)
\tag{8}
\]
for some real affine polynomial \(L\).

Next take the pure scalar input \(p=XV_4\). It is zero on the entire strict fifth prefix, and the fifth proper diagonal just proved to be zero means its fifth output is also zero. Equation (3), with \(Q=0\), again gives \(\ell(Jp)=0\). Since this scalar has exactly one nonzero evaluation among the five, namely at \(t_5\), equation (8) implies \(L(t_5)=0\). Write \(L(X)=a(X-t_5)\).

Here \(a\ne0\). If \(a=0\), the monomials \(p=X^k\), \(1\le k\le5\), in (8) would give five invertible Vandermonde moment equations on the five nonzero weights \(\omega_i t_i^2\). Hence for the six monomials \(p=X^k\), \(1\le k\le6\), multiplication by \(k+1\) gives, equivalently for every \(f\in X^2\mathcal P_5\),
\[
 \sum_{i=1}^5\omega_i f(t_i)
       -a\sum_{i=1}^4\omega_i(t_i-t_5)f'(t_i)=0 .
\tag{9}
\]
In particular writing \(f=X^2 r\) shows that the following confluent weights annihilate every polynomial \(r\) of degree at most five:
\[
 \begin{aligned}
 u_i&=\omega_i t_i^2-2a\omega_i(t_i-t_5)t_i,\quad
 v_i=-a\omega_i(t_i-t_5)t_i^2 &&(1\le i\le4),\\
 u_5&=\omega_5 t_5^2 .
 \end{aligned}
\tag{10}
\]

## 4. The fixed proper-grid confluence obstruction

For the four distinct double nodes \(t_1,\ldots,t_4\) and simple node \(t_5\), the annihilator of degree-at-most-five polynomials in the nine-dimensional space of confluent weights has dimension three: the six-dimensional polynomial evaluation is injective by the degree bound on root multiplicities.

Let \(K_*(X)=(X-t_5)V_4(X)^2\). For \(B\in\mathcal P_2\), the sum of the simple-pole residues of \(B(X)r(X)/K_*(X)\), including the simple coefficient of each double-pole partial fraction, is zero: this rational function decays at least as \(X^{-2}\) for \(\deg r\le5\). At a double node define \(K_i=K_* /(X-t_i)^2\). The derivative coefficient in that residue is \(B(t_i)/K_i(t_i)\), and the value coefficient is
\[
               \frac{B'(t_i)}{K_i(t_i)}
                  -\frac{B(t_i)K_i'(t_i)}{K_i(t_i)^2}.
\]
These residue weights span the whole three-dimensional annihilator, since a zero residue-weight row forces \(B(t_i)=0\) at all four double nodes and hence \(B=0\).

Thus the weights (10) are the residue row of a nonzero \(B\). Each \(v_i\ne0\), so \(B(t_i)\ne0\) for \(1\le i\le4\). Comparing the ratio \(u_i/v_i\) with the residue ratio gives
\[
 -\frac{1}{a(t_i-t_5)}+\frac2{t_i}
   =\frac{B'(t_i)}{B(t_i)}
       -\frac1{t_i-t_5}
       -2\sum_{\substack{1\le j\le4\\j\ne i}}\frac1{t_i-t_j}.
\]
Equivalently, putting \(\eta=1/a\), we obtain the four equations
\[
 (z_i-\eta) B(t_i)=(t_i-t_5)B'(t_i),\qquad
 z_i=1+2(t_i-t_5)
             \left(\frac1{t_i}+\sum_{\substack{1\le j\le4\\j\ne i}}
                                           \frac1{t_i-t_j}\right).
\tag{11}
\]
They are homogeneous linear equations on the three coefficients of \(B\), with coefficient matrix
\[
  M_{ik}(\eta)=(z_i-\eta)t_i^k-(t_i-t_5)k t_i^{k-1},
       \qquad i=1,\ldots,4,\quad k=0,1,2 ,
\tag{12}
\]
where the derivative term for \(k=0\) is zero. A nonzero \(B\) implies that all four \(3\times3\) minors \(m_j(\eta)\) vanish at the same \(\eta\).

For each of the 30 fixed roles (choose a subset of four roots of \(D\), then a fifth root from the other two), the twelve polynomials
\[
                       \eta^i m_j(\eta),\qquad
                                0\le i\le2,\quad 1\le j\le4
\tag{13}
\]
span the polynomials of degree at most five over the characteristic-zero splitting field of \(D\). Here is the exact finite verification. Both primes \(1237\) and \(1361\) split \(D\) into six distinct nonzero roots and leave the leading coefficient \(429\) invertible. Over each residue field, the coefficient matrix of (13) has rank six for every one of the 30 roles. The four minors in every role have full cubic degree; the products of their leading coefficients over the enumerated roles are \(226\) and \(1150\), respectively. The two replay modes compute the determinant polynomials independently (coefficient expansion versus interpolation at four test values with an additional check), and determine full row span by elimination versus choosing a nonzero six-row determinant.

To lift this exact rank fact, choose a prime of the splitting field above either split rational prime. All six fixed algebraic roots are integral there, and their residues are the six distinct roots in the residue field, since \(D/429\) is monic and has distinct reduction. Every denominator of (11) is a unit there. The coefficient matrix of (13) specializes to one of the verified fixed-root roles up to row order and minor sign. A nonzero six-row determinant modulo that place is nonzero in characteristic zero. This proves the spanning assertion for the actual five proper labels. In particular a linear combination of (13) is the constant polynomial one. They cannot all vanish at any real \(\eta\). This argument specializes only the fixed algebraic nodes, not an unknown real parameter of the original tableau.

This contradicts (11). Together with the two earlier count/refund exclusions, it rules out the entire scoped zero-reverse-core, zero-pool branch for both remaining full-eleven double placements.

## Replay and status

The mathematical deductions use original exact grade-pairing and causal quotient laws from the five pinned preceding proofs. The replay verifies their manifests and the new fixed-node rank certificates in both modes. This is a written exact-arithmetic obstruction, not yet a Lean theorem encompassing the original tableau.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
