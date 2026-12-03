# The actual intervening clean row excludes the a13/e11 chart

**Result.** Under the protected real strict width-nineteen ordinary
ERK12 nonneutral escaping \((r,q)=(4,3)\) hypotheses, take nonbinary
later \(a\) and \(c_4=c_5=a\). The pair of first fixed failure rows
\((i_e,i_a)=(11,13)\) is impossible. The two clocks need not be
numerically ordered, and the clean clock at physical 12 may equal
the numerical clock of the origin or of \(e\). This is not a
claim about \(i_e=10\) or \(i_a\ge14\).

Use the
[actual pure-earlier normalization](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-pure-earlier-normalization/README.md)
and the
[fixed grade-seven pencil at \(i_a=13\)](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-a13-e12-complete/README.md#1-the-six-clean-heads-and-a-genuine-compensated-primitive).
In particular the representative preserves the failure indices;
\(x=c/t,\ A_0=A/t,\ t=a/2=c_3,\ E=e/t\).
The actual complementary cubic \(\mathcal P\) is nonzero at \(0,E,2\);
its simple roots are \(\beta_1,\beta_2,\beta_3\).
Let \(R\) be the monic hull of the six clean model heads through
physical 12 and \(A_*\) the nonzero genuine \(i_a=13\) scalar
read of the grade-six null. With
\[
   \Xi=(\beta_1,\beta_2,\beta_3,2),\qquad
   G=X^2(X-E)^2(X-2)Q,\quad\deg Q\le 2,
\]
that pencil proves
\[
   G'(2)=1,\qquad
   G'(\beta)=R(\beta)/A_*\ne0,\qquad
   G(\beta)=\lambda(\beta-2)G'(\beta).
   \tag{1}
\]
Here \(A_*=R(2)/(1-\rho\mathcal P(2))\), with the original
4/5 constant comparison \(1=\rho V\bmod U_a\), where
\(V=w/w_3\) and \(U_a\) denotes the clock-2 part of \(U\).

## 1. The paid primitive has an affine ratio on four fixed sites

In the actual clean-head census used for (1), the unique unmatched
spare is before the pure earlier failure. Therefore through physical
10 there are **five** clean model heads, literal origin and raw 2,
the nondirty 4/5 pair and the unmatched spare. The sixth clean head
is precisely physical 12, after the pure earlier failure at 11.
Write \(B=x_{12}\) and \(R_5=R/(X-B)\).
In particular \(B\notin\Xi\), since clean clocks have
\(\mathcal P\ne0\) and are off 2.

The [actual grade-five decoder](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-prefix-decoder/README.md)
gives a true grade-five input \(\mathcal N_5\), numerical zero
through physical 10, with scalar model
\(m=R_5-\mathcal P L_2\). It uses the linked \(U\)-read for the
unmatched spare, the actual 4/5 local rule, and a \(d\)-correction
at raw 2. In particular
\[
          m(0)=0,\qquad m(2)=R_5(2)/(1-\rho\mathcal P(2)).
\]
The actual \(A_0\mathcal N_5\) is zero through physical 11 and
has genuine grade six. Its scalar model \(T=Im\), for \(I\) the
primitive from zero in \(X\), has degree at most six.
At the pure earlier failure its \(F_6\)-read is zero, so
\(T(E)=0\). Also \(T(0)=T'(0)=0\).
There is no assumption that \(T\) is zero at physical 12,
or that a tap into that row is zero.

On each of the initial five actual clean heads the advance reads
\(T+\mathcal P L_3\) for one \(L_3\) of degree at most three,
because its pure room is \(F_6=U+VP_3\). Thus for an affine
polynomial \(\ell\),
\[
                       T+\mathcal P L_3=R_5\ell .
   \tag{2}
\]
On actual 4/5, the same original constant comparison gives
\(L_3(2)=-\rho T(2)\). Evaluating (2) at \(2\) and at
the three fixed \(\beta\), and using (1), gives two identities
at every \(\xi\in\Xi\):
\[
       (\xi-B)m(\xi)=A_*G'(\xi),\qquad
                   T(\xi)=\ell(\xi)m(\xi).
   \tag{3}
\]
For \(\xi=2\), the first identity uses
\(R_5(2)/(1-\rho\mathcal P(2))\); for \(\xi=\beta\)
it uses \(m(\beta)=R_5(\beta)\). In particular these are
nonzero derivative reads at all four sites. The independent
primitive equation \(T(E)=0\) makes the scalar space in
(3) exactly a subspace of \(X^2(X-E)P_3\).

## 2. Two degree-four equations in the last actual clean clock

Let \(q_j=G'(\xi_j)\).
Write \(L_j\in X^2(X-E)P_3\) for the derivative cardinal
polynomials \(L_j'(\xi_i)=\delta_{ij}q_j\).
The derivative evaluation matrix on
\(X^2(X-E)\{1,X,X^2,X^3\}\) is invertible by the exact
receipt below. Thus (3) determines \(T/A_*\) uniquely in
this scalar space. Use an indeterminate \(Z\); putting
\(D(Z)=\prod_j(\xi_j-Z)\), define
\[
 \begin{split}
  U(X,Z)&=\sum_j L_j(X)\prod_{h\ne j}(\xi_h-Z),\\
  V_i(Z)&=(\xi_i-Z)U(\xi_i,Z)/q_i .
 \end{split}
   \tag{4}
\]
In particular \(U(X,B)=D(B)T(X)/A_*\), by the four
derivative reads, and \(V_i(B)=D(B)\ell(\xi_i)\)
by the second identity in (3).
All four values belong to a single affine function of
\(\xi_i\). Consequently the two degree-at-most-four
polynomials
\[
 \mathcal C_j(Z)=
   (\xi_1-\xi_j)V_0(Z)+(\xi_j-\xi_0)V_1(Z)
                   +(\xi_0-\xi_1)V_j(Z),\qquad j=2,3,
   \tag{5}
\]
with indices \(0,1,2,3\), both vanish at \(Z=B\).
No coefficient of \(\ell\), physical column, or off-site
weight is assumed nonzero.

## 3. Exact full-pencil arithmetic

Run `node replay.js` here with stock Node. For each of 491 and
1373 it checks all 120 oriented fixed root orders, including both
orientations of \(e,a\) and all listings of the complementary
roots. The five roots of
\(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\)
are distinct and fully split at both primes with unit leader.
All normalized roots are integral at any place above these primes:
the fixed polynomial is monic after inverting its unit leader,
while the differences and \(t=a/2\) are units by the split
distinct roots and nonzero fixed constant. The elementary
rational coefficients here have unit denominators.

The monic degree-three pencil in \(\lambda\) is the actual
determinant of (1), not a formal extra condition. The degrees and
leading units, the normalized kernel solve (first two pencil
rows and \(G'(2)=1\)), all four \(q_j\), and the derivative
cardinal determinant are checked by norms in the **entire
monic cubic quotient**. The assertions allow a reducible cubic:
a nonzero multiplication determinant modulo the prime suffices
for an inverse in the finite quotient. Each actual root
\(\lambda\) is integral since the pencil has a monic lift;
the checked units carry the normalization and every subsequent
denominator to every such place.

The two leading coefficients in (5), and their padded \(4,4\)
Sylvester determinant, are units in that same quotient in all
120 checks at each prime. The padded determinant is computed by
a divisor-free subset expansion, adding the sign of each new
inversion of assigned columns. Thus the exact characteristic-zero
determinant is nonzero at every fixed root assignment and every
possible true pencil root. The real \(B\) is not reduced modulo
any prime: its two common-root identities (5) contradict the
nonzero characteristic-zero Sylvester determinant.

The checksum columns are the pencil leader, its normalized solve
norm, the four \(q_j\)-norms, the derivative determinant norm,
the two actual leaders of (5), and the resultant norm:
```text
491   481 226  134  134  134 1 111 244 463  42
1373 1330 211 1198 1198 1198 1 294 701 124 925
```
