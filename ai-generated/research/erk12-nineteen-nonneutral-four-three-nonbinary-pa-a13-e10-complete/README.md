# Two grade-five inputs and the literal eleventh column exclude a13/e10

**Result.** Under the protected real strict width-nineteen ordinary
ERK12 nonneutral escaping \((r,q)=(4,3)\) hypotheses, with nonbinary
later \(a\) and \(c_4=c_5=a\), the first fixed failure indices cannot
be \((i_e,i_a)=(10,13)\). The proof uses two actual compensated inputs
and a mixed gate in the true physical eleventh row, not an order
condition on a shortened or folded tableau.

Use the
[pure-earlier normalization](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-pure-earlier-normalization/README.md)
and the
[paired fixed pencil at i_a=13](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-a13-e12-complete/README.md#1-the-six-clean-heads-and-a-genuine-compensated-primitive).
They preserve all actual clocks and failure indices and give the
normalized \(x=c/t,\ A_0=A/t,\ t=a/2=c_3,\ E=e/t\).
Write \(\Xi=(\beta_1,\beta_2,\beta_3,2)\) for the three roots
of the actual complementary cubic \(\mathcal P\) and the later
fixed clock, in these units. The five-root polynomial in the
original clock is
\(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\).
The fixed pencil gives a nonzero scalar \(A_*\) and
\[
 \begin{gathered}
 G=X^2(X-E)^2(X-2)Q,\quad \deg Q\le2,\quad G'(2)=1,\quad
 G'(\beta)=R(\beta)/A_*\ne0,\\
      G(\beta)=\lambda(\beta-2)G'(\beta).
 \tag{1}
 \end{gathered}
\]
Here \(R\) is the monic hull of the six true clean model heads
through physical 12, and
\(A_*=R(2)/(1-\rho\mathcal P(2))\) from the original
4/5 constant comparison \(1=\rho V\bmod U_a\), with \(V=w/w_3\).

## 1. Two true inputs and four fixed derivative reads

The actual census in (1) includes exactly one unmatched
spare before the earlier failure, physical origin and raw 2,
the nondirty pair 4/5, and six clean model heads.
Since the pure earlier failure is physical 10, the
first four clean models are through physical 9 and the
other two are physical 11 and 12. Write \(B=x_{11},C=x_{12}\).
The clean clocks are distinct, off 2, and nonzero under
\(\mathcal P\); thus \(B\ne C\) and \(B,C\notin\Xi\).
No further constraint on \(B,C\) such as ordering, positivity,
or separation from 0 or \(E\) will be used. Factor
\[
                R=R_4(X-B)(X-C)
\]
with \(R_4\) the monic hull of the four actual early clean heads.

The
[grade-five decoder](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-prefix-decoder/README.md)
with scalar heads \(R/(X-B)\) and \(R/(X-C)\) produces
two genuine grade-five inputs \(\mathcal N_B,\mathcal N_C\)
annihilating the actual first nine rows. Indeed their heads
vanish on all four early clean clocks; the linked \(U\) read,
literal raw-2 correction, origin and a-pair receipts of the
decoder give the remaining actual zeros. Let \(m_D\) denote
the scalar model of \(\mathcal N_D\), \(D=B,C\).
It differs from \(R/(X-D)\) by \(\mathcal P\) times
a quadratic. It has \(m_D(0)=0\) and
\[
 m_D(2)=\frac{R(2)}{(2-D)(1-\rho\mathcal P(2))},\qquad
             (\xi-D)m_D(\xi)= A_*G'(\xi)\quad(\xi\in\Xi).
 \tag{2}
\]
The second equation is (1) at a complementary root and the
first equation at 2. Adjusting a head to include an extra
later clean root does not remove the grade-five anchor on the
true unmatched row.

Write \(T_D=Im_D\) for the scalar primitive from zero.
The actual \(A_0\mathcal N_D\) has grade six and zero
entries through physical 10. At the pure earlier failure its
\(F_6\)-part is zero; hence \(T_D(E)=0\). Also
\(T_D(0)=T_D'(0)=0\), so
\[
            T_D\in X^2(X-E)P_3 .
\]
In its true \(F_6=U+VP_3\) correction room, the four zero
clean reads give a polynomial identity of degree at most six,
\[
 T_D+\mathcal P L_{3,D}=R_4\ell_D,\qquad \deg\ell_D\le2 .
 \tag{3}
\]
On the actual 4/5 reads \(L_{3,D}(2)=-\rho T_D(2)\).
Consequently for all \(\xi\in\Xi\),
\[
      \ell_D(\xi)
         =\frac{(\xi-B)(\xi-C)T_D(\xi)}{A_* q_\xi},
                    \qquad q_\xi=G'(\xi).
 \tag{4}
\]
For the roots \(\beta\) this is simply (1) and (3); at 2 the
factor \(1-\rho\mathcal P(2)\) cancels in the original 4/5 rule.

## 2. The quadratic trace and the actual mixed gate

Index the four members \(\xi_i\) of \(\Xi\) from 0 to 3.
Let \(L_i\in X^2(X-E)P_3\) be derivative cardinals
\(L_i'(\xi_j)=\delta_{ij}q_{\xi_i}\).
The derivative evaluation determinant is an exact unit
guard checked below (already checked for the
[intervening-clean case](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-a13-e11-complete/README.md)).
Set
\[
 \begin{split}
 D_4(Z)&=\prod_i(\xi_i-Z)=\prod_i(Z-\xi_i),\\
 U(X,Z)&=\sum_i L_i(X)\!\prod_{j\ne i}(\xi_j-Z),\\
 w_i&=\bigl(\prod_{j\ne i}(\xi_i-\xi_j)\bigr)^{-1},\\
 Q_k(Z)&=\sum_i w_i\,\xi_i^k U(\xi_i,Z)/q_{\xi_i}\quad(k=0,1,2),\\
 R_E(Z)&=\partial_X U(E,Z),\\
 \mathfrak L(Z)&=Q_1(Z)-ZQ_0(Z),\qquad
 \mathfrak N(Z)=Q_2(Z)-ZQ_1(Z).
 \end{split}
 \tag{5}
\]
Here \(P_3\) denotes polynomials of degree at most three.
The other \(Q_k\) and \(R_E\) have degree at most three in
\(Z\). By (2), \(D_4(D)T_D(X)/A_*=U(X,D)\).
The cubic coefficient in the interpolant of the right side
of (4) is zero, because \(\ell_D\) has degree at most two.
Using the cubic coefficients \(w_i\) of the ordinary
Lagrange cardinals and clearing \(D_4(D)\ne0\) gives
\[
       \mathfrak N(B)-C\mathfrak L(B)=0,\qquad
       \mathfrak N(C)-B\mathfrak L(C)=0.
 \tag{6}
\]

For the third gate use **literal physical 11**. Both grade-five
inputs vanish through physical 9, so each \(A_0\)-row11 read is
exactly the tap from physical 10 times the original input there.
The latter is \(m_D(E)=A_*R_E(D)/D_4(D)\) by the pure
earlier row. On physical 11 the former is \(R_4(B)\ell_D(B)\)
by the actual clean head rule (3). Thus the cross-product of
these identities, with the same tap for both, gives
\(\ell_B(B)m_C(E)-\ell_C(B)m_B(E)=0\), since
\(R_4(B)\ne0\). This argument does not divide by a tap or
assume either derivative at \(E\) is nonzero.

For \(Z=B\), the Lagrange cardinal at \(\xi_i\) times
\((\xi_i-B)\) is \(-w_iD_4(B)\).
Use this when interpolating the values (4) at \(B\).
It gives
\[
 \ell_B(B)=-[Q_1(B)-CQ_0(B)],\qquad
 \ell_C(B)=-\frac{D_4(B)}{D_4(C)}[Q_1(C)-CQ_0(C)].
\]
Hence the actual mixed gate becomes
\[
      [Q_1(B)-CQ_0(B)]\,R_E(C)-\mathfrak L(C)R_E(B)=0.
 \tag{7}
\]
This step uses both genuinely available inputs at the same
original causal row, not two freely chosen scalar integrations.

## 3. Exact eliminants with the diagonal factor removed

The padded \(4,4\) resultant of \(\mathfrak L,\mathfrak N\)
is nonzero by the arithmetic below. Thus (6) gives
\(\mathfrak L(B)\ne0,\ C=\mathfrak N(B)/\mathfrak L(B)\).
Using \(Z\) as a free variable, put
\[
 \Delta=\mathfrak N-Z\mathfrak L,\quad
 \mathcal T_k(H)=\sum_{j=0}^k [X^j]H(X)\,
                         \mathfrak N^j \mathfrak L^{k-j}.
\]
Then (6), second equation, and (7) respectively give at \(Z=B\)
\[
 \begin{split}
 H_2&=\mathcal T_4(\mathfrak N)-Z\mathcal T_4(\mathfrak L),\\
 H_3&=(\mathfrak L Q_1-\mathfrak N Q_0)\mathcal T_3(R_E)
                         -\mathcal T_4(\mathfrak L)R_E .
 \end{split}
 \tag{8}
\]
Their degree bounds are \(17,19\) by (5).
Both are exactly divisible by \(\Delta\) in the
characteristic-zero coefficient algebra. To see this,
temporarily put an independent \(Y\) in place of the
argument \(\mathfrak N\) in the homogenized evaluation
\(\mathcal T_k(H)\), and **only** in the coefficient
\(\mathfrak L Q_1-\mathfrak N Q_0\) in \(H_3\).
At \(Y=Z\mathfrak L\) the first expression is
\(\mathfrak L^4(\mathfrak N-Z\mathfrak L)\)
(the polynomials being evaluated are not changed);
the second expression is identically zero.
Thus substitution \(Y=\mathfrak N\) proves both divisions.
The leader of \(\Delta\) is the negative leader of
\(\mathfrak L\); it is a unit by the receipt. The quotient
degrees are at most \(12,14\).
The only discarded guard satisfies
\(\Delta(B)=(C-B)\mathfrak L(B)\ne0\) by the two distinct
actual clean clocks and (6).
Both quotients must therefore vanish at the original real \(B\).

## 4. Reproducer and characteristic-zero transfer

Run `node replay.js` here. For each of 491 and 1373 it checks
all 120 fixed oriented assignments. Every assignment of the
five true real fixed roots reduces to an assignment among the
five distinct split roots there; the unit fixed leader and
constant, root differences, \(t\) and polynomial integration
denominators are preserved. The full monic cubic pencil quotient
contains every residue of \(\lambda\); its leading coefficient
before monic normalization, kernel solve determinant, the four
\(q_{\xi_i}\), and the degree-six derivative cardinal determinant
have unit norms. The norm argument does not assume the pencil
cubic is irreducible or split.

At each oriented bank, the mod-prime degrees of
\(\mathfrak L,\mathfrak N,\Delta,H_2,H_3\) are
\(4,4,5,17,19\), with checked units for the two resultant
leaders and for \(\Delta\). Monic division by the latter after
inverting its unit leader preserves the exact
characteristic-zero quotients proved above. Both quotient
degrees are preserved as \(12,14\). The ordinary Euclidean
resultant recurrence over the cubic quotient uses only unit
pivots (checked by the inverse routine), so its norm is the
norm of the corresponding padded Sylvester determinant.
The first resultant and the last quotient resultant are units
for all oriented banks. Consequently the characteristic-zero
quotients at every true fixed/pencil assignment have no common
root. The real \(B,C\) themselves are never reduced modulo a prime.

The checksum columns are the pencil leader, normalized solve,
four \(q_{\xi_i}\), derivative cardinal determinant,
\(\mathfrak L,\mathfrak N\) leaders, their resultant,
\(\Delta\) leader, both quotient leaders, and the final resultant:
```text
491   481 226  134  134  134 1 111   33 279 108   33  469  68 118
1373 1330 211 1198 1198 1198 1 294 1333 918 524 1333 1362 343 313
```
