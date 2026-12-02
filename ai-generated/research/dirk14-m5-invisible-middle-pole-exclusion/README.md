# Real DIRK14 width 19: the one-early-head invisible middle affine pole is impossible

This closes the remaining **middle** escaping invisible affine grade-four pole of the real literal-terminal-one C(2), full-\(E_{11}\) width-19 \(M_5\) band. Keep the exact [escaping affine-pole chart](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md) (\(k=1,z=2,\ f_5=4,\ F_4\ne U_f,\ d\in U_r\), not-all-zero numeric \(q\) pools), including the literal physical duplicate and its signed weights. The [early proof](../dirk14-m5-invisible-early-pole-exclusion/README.md) excluded an exceptional class before the fourth weighted nonzero clean class, and the [middle pencil proof](../dirk14-m5-invisible-middle-pole-cubic-list/README.md) excluded its no-early-head alternative. Here we treat the remaining case: the first exceptional complementary class lies between the fourth and fifth such clean classes in **reverse-last order**, and exactly one off-pole head class occurs before the fifth. It can be either before or after the fourth clean class. This proves no stage bound beyond the stated chart; it does not apply when both exceptional classes are after the fifth.

Use \(x=c,\ y=1-c,\ \lambda=1-\tau\) for the actual reflected pole, and \(\xi\) for the reflected clock of the one early off-pole head. Thus \(\xi\ne\lambda\). The actual fit \(P(x)\) is coprime to \(G=xD\), \(D=L_7'/56\). The first six weighted nonzero clean labels in reverse-last class order are the six fixed interior real roots of \(D(y)\); \(y=1\) (the true forward origin class) is last. The ordinary projected weights \(\beta\) are precisely the eight clean Lobatto weights and zero on other classes. Write \(W=\pi q\) for the actual signed **class** covector; at a shared numeric clock the clean-class value is not the full numeric pooled value. Both exceptional classes have \(W\ne0\), as does the actual off-pole head. The literal mask and terminal have \(W=0\); the terminal still has its nonzero ordinary weight. The quotient \(N'=\pi N E\) uses the original reversed transpose \(N\), sums covectors on literal classes with \(\pi\), and inserts with \(E\) at their last physical reverse representatives. It is triangular in that class order. No stage of the actual tableau has been deleted.

## 1. A mixed degree-four primitive eliminates the physical donor

Label the first four weighted nonzero clean clocks \(a,b,c,d_4\), and let \(X=(a,b,c,d_4)\), \(F_4(y)=\prod_{r\in X}(y-r)\). To avoid confusion, \(d_4\) in this section is just the fourth clean clock, not the reverse cubic \(d\). Put
\[
    V_r=P(1-r)G'(1-r)\beta_r,\qquad
    \beta_r/W(r)=\mu(\lambda-r)V_r,\qquad \mu\ne0.
\]
The second relation is the exact clean-class residue in the preceding packets, with the same nonzero \(\mu\) at each clean label. All \(V_r\) and \(\lambda-r\) here are nonzero.

We use two **different** actual grade guards. First, \(\deg f\le2\) gives
\[
                     N'(W f(y))\in W\mathcal P_3.
\]
Indeed lift the vector to the physical \(q f(y)\in M_5=U_r+q\mathcal P_2\); the true \(N\) advances it into \(M_6=U_r+q\mathcal P_3\). The difference between this lift and \(E\pi\) of it lies in \(U_r=\mathbb R d\) (it is the within-class zero-sum row of the unique repeat). Its \(N\)-advance lies in \(M_4\), so it does not enlarge the projected cap. Second, for any actual weighted scalar input \(p\) of degree at most four, the true projected primitive error is
\[
                   N'(\beta p(y))-\beta Jp(y)\in W\mathcal P_2,
                   \qquad Jp(y)=\int_0^y p .
\]
This is the genuine reflected \(M_5\) error, plus the signed duplicate correction whose \(N\)-advance is again in \(M_4\). In particular it is not an assertion that \(N'\) still has the original first two exact reverse mates.

Now take the actual degree-two polynomial \(f(y)=(\lambda-y)(y-\xi)\), and the unique anchored degree-at-most-four polynomial \(p\) satisfying
\[
                     p(0)=0,\qquad p(r)=(r-\xi)/V_r\quad(r\in X).
\]
The two inputs \(\mu W f(y)\) and \(\beta p(y)\) **agree on the entire actual projected prefix through the first exceptional class**. At the four weighted clean classes this is the exact residue equality. At any earlier head it holds because the only possible head is at \(\xi\) and its ordinary class pool is zero. At the first pole class it holds because \(f(\lambda)=0\) and its ordinary pool is zero. At the \(h\)-mask it holds because both covectors vanish, and at the terminal it is the anchor \(p(0)=0\), not an assumed zero terminal ordinary weight. The true origin class is last and is not in this prefix. In particular this matching does not require the early head to be later than the fourth weighted class, or the two exceptional classes to be adjacent.

By lower triangularity their projected numerical outputs agree on that prefix. In the difference
\[
 Z=\mu N'(W f(y))-\big(N'(\beta p(y))-\beta Jp(y)\big)
\]
the two grade guards show \(Z=W S(y)\), \(\deg S\le3\). On the first exceptional class \(Z=0\), so \(S(\lambda)=0\) since its \(W\) is nonzero. At the four clean rows \(Z(r)=\beta_r Jp(r)\). Dividing \(S\) by \(\lambda-y\) and the nonzero common scale \(\mu\), the four values \(V_r Jp(r)\) must fit a polynomial of degree at most two. Their highest divided difference therefore vanishes:
\[
           \sum_{r\in X}\frac{V_r Jp(r)}{F_4'(r)}=0.                 \tag{*}
\]
This is a clean, fixed mixed contact; neither the physical first weighted donor clock nor the moving reflected pole remains in it. True inability to reach the next class, not a symbolic rank count, gave its anchor at \(\lambda\).

## 2. The saturated cubic has just one admissible parameter

Use the exact pencil notation of the [middle packet](../dirk14-m5-invisible-middle-pole-cubic-list/README.md) (the four-contact fixed chart element \(P_0\), the unique degree-drop cubic \(P_\infty\), and \(P_t=P_0+tP_\infty\)). The previously proved \(P_\infty\) Sylvester guard excludes the degree-drop datum. For finite \(t\) the true early head \(\xi\) is a common root of the middle interpolants \(T_2,T_3\), obtained from the fourth and fifth anchored nodal primitives. Their Sylvester determinant \(R(t)\) has exact degree five, with the squared inadmissible factor \(P_t(1-a)^2\) from the first two weighted knots, leaving the exact degree-three polynomial \(R^{(3)}\).

Two additional exact factors of that cubic are \(P_t(1-c)\) and \(P_t(1-d_4)\). At a zero of either, its shared interpolation knot has zero assigned value in both \(T_2,T_3\), so that knot is a simultaneous root. Consequently \(R(t)\) has the corresponding affine factor. The standalone exact census verifies that these two affine factors have nonzero slopes, distinct roots and no overlap with the known affine \(P_t(1-a)\) factor. They therefore divide the cubic in characteristic zero. Their roots are **not allowed**, since all three forward sites are roots of \(G\) and \(P\) is coprime to \(G\). Thus every actual fit must satisfy the single residual linear polynomial
\[
       R^{(1)}(t)=
       \frac{R(t)}{P_t(1-a)^2 P_t(1-c) P_t(1-d_4)}=0 .
\]
Leading guard is exact. This argument does not infer anything about the real roots of the earlier cubic from a numerical solver and does not rely on discarding a moving \(\xi\).

## 3. Exact fixed determinant at the remaining linear root

For \(u\in X\), let \(L_u(y)\) be the anchored cardinal of degree four on \(\{0\}\cup X\), with zero at \(0\), value one at \(u\), and zero at the other three weighted knots. Thus
\[
 p(y)=\sum_{u\in X}(u-\xi)L_u(y)/V_u .
\]
Clearing the true nonzero product \(\prod_{r\in X}V_r\), equation (*) is exactly \(A(t)-\xi B(t)=0\), with
\[
 \begin{split}
 C_u(t)&=\sum_{r\in X} V_r(t)\,J L_u(r)/F_4'(r),\\
 B(t)&=\sum_{u\in X} C_u(t)\prod_{r\in X,\ r\ne u}V_r(t),\\
 A(t)&=\sum_{u\in X} u\,C_u(t)\prod_{r\in X,\ r\ne u}V_r(t).
 \end{split}
\]
These are genuine fixed parameter polynomials in the algebraic splitting field of \(D\), and each of \(A,B\) has degree at most four. If \(T_2(y;t)=\sum_{i=0}^2 T_{2,i}(t)y^i\), the necessary homogeneous identity from \(T_2(\xi)=0\) and \(A=\xi B\) is
\[
                       J_2(t)=\sum_{i=0}^2 T_{2,i}(t) A(t)^i B(t)^{2-i}=0 .
\]
There is no division by \(B\): if \(B(t)=0\), the mixed contact forces \(A(t)=0\) and the displayed test is still necessary. The analogous \(J_3\) for \(T_3\) is replayed as an independent arithmetic corroboration; \(J_2\) suffices.

For every one of the \(720\) admissible first-five **interior** orders, the replay evaluates \(J_2\) at the **fixed algebraic** root of \(R^{(1)}\) and finds it nonzero at both splitting primes. Chronological enumeration is all ordered first-five choices without replacement from the six distinct interior roots; the sixth is forced and the origin last. The exact output products (residual linear leading coefficient, resultant with \(J_2\), resultant with \(J_3\), literal evaluation of \(J_2\) at the linear root) are
\[
\begin{array}{c|rrrr}
202751&54321&199594&120483&101653\\
202987&14759&21550&56030&125090 .
\end{array}
\]
All fixed positive-degree and denominator guards are preserved: the roots of \(D\) split distinctly, the first-contact cofactor and the early-head Sylvester guards are checked, all required primitive integer divisors and distinct-node differences are units, and the residual leading coefficient is a unit. Hence each fixed characteristic-zero evaluation is nonzero, by reduction at a prime of the splitting field. This calculation does not specialize an actual unknown tableau row, duplicate weight, pole, or head clock modulo a prime. The only parameter evaluated at a prime is the unique exact **fixed algebraic** candidate forced by \(R^{(1)}\).

This contradicts the necessary mixed contact on the sole remaining middle geometry. Together with the separate no-head middle and early proofs, any remaining tableau in this particular escaping invisible chart must have **both** exceptional complementary classes after the fifth weighted nonzero clean class in reverse-last order. No statement about the invisible invariant one-repeat chart or an unrestricted stage bound follows.

Run `python3 -B replay.py`, `lean -j1 MixedContact.lean`, and `sha256sum -c SHA256SUMS`. The module-style Lean source verifies the guarded, division-free scalar substitution used in \(J_2\), not the whole chronology or census.
