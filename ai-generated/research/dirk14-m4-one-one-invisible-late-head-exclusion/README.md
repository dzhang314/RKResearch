# Original real DIRK14 M4 invisible one-one: every head precedes the second proper forward clean

**Scope.** Real ordinary lower triangular order-14 tableau of width 19,
in the original full-\(E_{11}\) M4 double-gain with one invariant
forward and one invariant reverse clock direction. Continue the
[literal invisible cell](../dirk14-m4-one-one-invisible-tail/README.md):
one mask class, nine head classes on distinct head clocks, eight
positive Lobatto clean classes, and a single physical duplicate.
All six proper clean clocks are the fixed interior Lobatto knots.
A class representative always means its **earliest physical forward
row**. Every head representative is before the second proper
forward clean representative. Raw stage 18 can still be a later
physical copy of an earlier head class. The third and earlier
remaining rank conditions are not implied by this result; in
particular this does not exclude the entire cell.

## 1. Actual common bands

Use \(y=1-c\), \(N=A^{\mathsf T}\) in reverse chronology. The class
sum \(\pi\) and insertion \(E\) at earliest forward representatives
give a lower triangular \(N'=\pi N E\) in retained reverse order,
ordinary base \(\beta=\pi b\), and signed head \(W=\pi q\).
The only deleted axis is the true local cubic \(d\).
The genuine spaces here are \(M_3=\mathbb R d\),
\(M_4=\mathbb R d+q\mathcal P_1\), \(M_5=\mathbb R d+q\mathcal P_2\),
and \(M_6=\mathbb R d+q\mathcal P_3\).
The discrepancy \(\pi N(I-E\pi)\) lands in
\(\pi M_4=W\mathcal P_1\), since its input lies in \(\mathbb R d\).
Thus for any scalar polynomial of degree at most four,
\[
       N'(\beta p)-\beta J_y p\in W\mathcal P_2,\qquad
       N'(W),N'(yW)\in W\mathcal P_2.
\]
The scalar statement uses genuine reverse integration by parts
into \(M_5\); the two head inputs lift to \(q,yq\in M_4\) and
advance to \(M_5\). Here \(J_y p(y)=\int_0^y p(s)\,ds\).
The proper clean ratio is
\[
     \frac{\beta_r}{W_r}
         =-\frac{\beta_r P(r)G'(r)}{\eta t}
         \quad(r=c\text{ in the fixed proper set}),\qquad
         G=xD,\quad D=L_7'/56.
\]
All these proper \(W_r\ne0\). Each head class has \(W\ne0\)
from \(qw=\eta/K'\) on the nine-head hull \(K\); the literal
terminal and the separate mask are \(W\)-silent, and the mask has
\(\beta=0\). These are class, not numeric, pools if classes share
a clock.

In forward order, \(v=wL(c)\in F_4\), \(v^2=wP(c)\),
\(H\) is the true local mask at \(\tau\), and
\[
 F_6=\mathbb RH+w\mathcal P_3,\quad
 F_7=\mathbb RH+w\mathcal P_4,\quad
 e_s=G(c)+u_s+wS(c),\qquad L^2G+SP=tK,\quad t\ne0.
\]
Here \(\deg P\le5\), \(\deg S\le4\), and \(L=1\) or \(x-\theta\).
The prior result gives \(\gcd(P,G)=1\), so \(P\) is nonzero at
0 and every proper clean. The ordinary class rule is exactly the
eight-node Lobatto rule through degree 13.

For a pure vector in \(F_8,F_9\), interpolate actual clean values
on the eight fixed knots by a polynomial of degree at most seven.
All pure vectors through grade 10 are constant on the 18 classes
since \(E_{10}=\operatorname{Ann}d\). Thus signed physical copies
do not alter these evaluations: subtracting the causally inserted
ordinary base from the raw weights is in \(\mathbb R d\), and all
nonclean classes have ordinary pool zero. The origin value is
zero by the original zero first row. The ordinary moments
\(b c^j F_8=0\) for \(j\le5\), and \(b c^j F_9=0\) for
\(j\le4\), and the exact Lobatto moments give the interpolant spaces
\(\mathbb R H_8\) and \(\operatorname{span}(H_8,H_9)\), respectively,
where \(H_8=L_6+L_7\), \(H_9=L_5-L_7\) with shifted Legendre
normalization \(L_j(1)=1\). At a proper knot \(r\),
\[
 H_8(r)=2rL_7(r)\ne0,\qquad
 3H_9(r)=13(r-1)H_8(r).
\]
The first follows from the derivative recurrence and \(L_7'(r)=0\);
the second follows by the Legendre three-term recurrence. Both
fixed identities are also checked modulo \(D\) in the replay.
Consequently one proper clean zero kills the grade-eight clean line;
two distinct proper clean zeros kill both grade-nine lines.
The true \(F_7\) values are zero at every clean.

## 2. A genuinely grade-six contrast for a selected late head

Let \(\xi\) be the clock of a head whose **earliest** physical
forward row occurs strictly after the second proper clean.
Denote the first three proper forward cleans by \(a,b_2,c_3\),
where these are clocks, not ordinary weights. We construct an
actual \(\Phi\in E_6\) supported only on the clean classes
and the selected head class, with scalar model
\[
 F=x(x-a)Q,\qquad \deg Q\le4,\quad Q\ne0.
\]
On every proper clean \(r\ne a\), the model has
\[
                     P(r)=k(r-\xi)Q(r),\qquad k\ne0                 \tag{1}
\]
for one global scale \(k\). In particular neither \(r-\xi\)
nor \(Q(r)\) is zero at any of those five knots.

The true grade-five vector
\(\Theta=P(c)-L(c)v-P(\tau)H\) is clean-only: its head term
cancels by the square, including at a simple active pole where
\(P=v=0\). Put \(\Omega=K/(x-\xi)\).
For \(L=1\), the leading terminal degree makes \(P\) quintic.
Divide \(\Omega=P B+U\) with \(\deg B\le3,\deg U\le4\).
Then \(G=t(x-\xi)U+P V\) with \(\deg V\le2\).
For affine \(L\) with inactive pole, \(P(\theta)\ne0\).
Choose the unique affine \(B\) making \(\Omega-P B\)
zero to order two at \(\theta\); put \(U=(\Omega-P B)/L^2\).
Thus \(\deg U\le6\); the terminal equation and coprimality
of \(P,L\) give \(G=t(x-\xi)U+P V\), with
\(L^2 V=t(x-\xi)B-S\) and \(\deg V\le2\).

If \(L=x-\theta\) has a simple active pole different from
\(\xi\), write \(P=LQ_0\) and \(\Omega=L\Omega_0\).
The actual common head value there is
\(w_*=-G(\theta)/S(\theta)\ne0\), and \(Q_0(\theta)\ne0\).
Fix \(B\) by the jets
\[
 B(\theta)=\Omega_0(\theta)/Q_0(\theta),\qquad
 Q_0(\theta)B'(\theta)=\Omega'_0(\theta)-Q'_0(\theta)B(\theta)
                                      +w_*B(\theta).
\]
Then \(U=(\Omega_0-Q_0B)/L\) has degree at most six and
\(U(\theta)+w_*B(\theta)=0\). We have
\(L(G-t(x-\xi)U)=Q_0(t(x-\xi)B-S)\).
Coprimality \(L,Q_0\) first gives \(Q_0\mid G-t(x-\xi)U\).
The terminal polynomial equality at the pole gives
\(S(\theta)=t(\theta-\xi)B(\theta)\). Thus
\(G(\theta)-t(\theta-\xi)U(\theta)=0\), and after this extra
root \(G=t(x-\xi)U+P V\), with \(\deg V\le2\) by the same
\(L^2 V\) identity. These divisions are polynomial, not a division
at a zero physical head value.

In all three cases \(Z=U(c)+wB(c)-U(\tau)H\) is actually
grade six since \(w\mathcal P_3\subset F_6\), is zero on the
mask, and is zero on every head except the selected one
(including both raw copies if any). Subtract
\((\alpha+\delta C)\Theta\) to obtain \(\Phi\) and
\(F=U-(\alpha+\delta x)P\), using the nonzero \(P(0),P(a)\)
to make \(F(0)=F(a)=0\). The preceding polynomial relation becomes
\[
                      G=t(x-\xi)F+\gamma x(x-a)P
\]
because its remaining coefficient of \(P\) is quadratic and zero
at \(0,a\). If \(\gamma=0\), then \(\xi\) is a fixed simple
root of \(G\) other than \(0,a\), so is a different proper knot.
At the first proper clean \(a\), \(\Phi\) is literally zero
through that row, but its true grade-seven advance has clean
value \(J_x[G/(x-\xi)](a)/t\ne0\), excluded by the exact
30 ordered unequal-center contacts in the replay.
If \(F=0\) instead, \(P\) would share the proper roots other
than \(a\) with \(G\). This is also impossible. Divide \(F\)
by \(x(x-a)\), and evaluate the displayed identity at
the proper \(r\ne a\) to obtain (1).

If the **selected** head is itself the active pole (\(\xi=\theta\)),
none of these jet divisions is needed. With \(Q=P/L\), the
true grade-four \(Q(c)-v-Q(\tau)H\) is clean except at that
single physical pole class. Multiply by \(C(C-a)\) to obtain
the required \(\Phi\in E_6\) and model \(F\).
Here (1) is already the exact polynomial \(P=(x-\xi)Q\).
All earlier and later raw pole copies stay visible in this
support statement. A head sharing numerical clock 1 with
the separate terminal is still its own class.

## 3. Four or five real forward reads on that exact contrast

Since the head exception is after the second proper clean,
\(\Phi\) vanishes through the first proper clean \(a\).
The true commutator \(K_A=CA-AC-A^2\) on \(\Phi\) is in
\(F_8\), and also zero there, killing the entire \(H_8\)
sample line. At the first \(b_2\)-clean it is the literal
\(-A_{ii}^2\Phi_i\), because the input vanishes strictly
before that row. Either \(\Phi_i=0\) or its diagonal is
zero. Consequently the actual \(A\Phi,A(C\Phi)\) vanish
at both \(a,b_2\). Their rooted grades 7 and 8 give four
homogeneous equations in \(Q,\lambda\):
\[
 J_xF(a)=J_xF(b_2)=0,\qquad
 J_x[xF](r)+\lambda H_8(r)=0\quad(r=a,b_2).                         \tag{2}
\]

If the head exception is even after the third proper clean,
\((C-b_2)\Phi\in E_7\) is zero throughout the literal
prefix before \(c_3\). Its \(F_9\) commutator is zero at
the earlier cleans \(a,b_2\), killing both clean lines by
§1. The same literal diagonal refund, or zero pivot input,
forces \(A((C-b_2)\Phi)=0\) at \(c_3\).
Since the difference from \(A(C\Phi)\) is grade seven,
the grade-eight primitive error uses the **same** \(\lambda\).
This is the fifth true forward read
\[
                    J_x[(x-b_2)F](c_3)+\lambda H_8(c_3)=0.           \tag{3}
\]
No numerical closure is substituted for a rooted grade,
and none of these steps requires the stronger M5 reverse rank.

## 4. Two independent reverse cuts

Put \(\zeta=1-\xi\) and write \(y_1,\ldots,y_6\) for the proper
cleans in retained reverse physical order. For each used
\(y_i\ne 1-a\), set
\[
  V_i=Q(1-y_i)G'(1-y_i)\beta_{1-y_i},\qquad
          (\beta/W)_i=\kappa(y_i-\zeta)V_i,\quad \kappa\ne0 ,
\]
using (1) and the actual class residues in §1.
These \(V_i\) and gaps are nonzero.

**Head after the third proper forward clean.**
Take \(p=y\prod_{i=1}^3(y-y_i)\), degree four.
The actual input \(\beta p\) is zero through those first three
proper rows and at the selected head, which lies before
the fourth proper in retained reverse order. This includes
earlier zero-weight heads, even if they share a numeric clock.
By §1 its fitted error in \(W\mathcal P_2\) gives a quadratic
with values \((\beta/W)_i J_y p(y_i)\) at the three proper rows
and a root at the literal signed head \(\zeta\), by choosing the
sign of the error accordingly. After division by \(y-\zeta\),
the three values \(V_i J_y p(y_i)\) fit one affine polynomial.
Their second divided difference is a sixth homogeneous linear
equation in \(Q,\lambda\). The exact coefficient determinant
with (2)–(3) is nonzero for **every** chronological order of the
six proper knots. Thus no head representative occurs after the
third proper forward clean.

**Head after the second proper forward clean.**
In the remaining interval take the latest forward head
representative, equivalently the first reverse head.
There are no earlier heads in the retained reverse prefix
through this row, and the first four proper retained reverse
cleans precede it. Take the degree-at-most-four anchored
interpolant \(p(0)=0,\ p(y_i)=1/(\kappa V_i)\) for \(i=1,\ldots,4\).
Then \(\beta p=(y-\zeta)W\) on this entire physical prefix:
at the four cleans this holds by the ratio, at the origin
of reverse order and mask both sides are zero, and at the
first head the linear factor is zero. There is no untracked
weighted row: the discarded duplicate already entered through
the genuine correction in §1. Thus the two actual advances
agree on the prefix. Subtracting their admissible error terms
shows that \(\beta J_y p\) agrees there with \(W\) times a
polynomial of degree at most two, by the genuine
\(N'(W),N'(yW)\in W\mathcal P_2\). At the head this polynomial
has the real root \(\zeta\); at the four clean rows its values
are \((\beta/W)_i J_y p(y_i)\).
Consequently the four values
\[
     V_i J_y p_*(y_i),\qquad
     p_*(0)=0,\quad p_*(y_i)=1/V_i ,
\]
have an affine fit. Not merely a quadratic fit is imposed.

For (2), the displayed four-row matrix has a nonsingular
first-four-column pivot, giving a unique Cramer parameterization
by \((m,n)=(Q_4,\lambda)\). This is a nonzero real projective
pair because \(Q\ne0\). Thus each \(V_i\) is a fixed binary
linear form. Compute the affine-fit divided differences on
\((y_1,y_2,y_3)\) and \((y_1,y_2,y_4)\), and clear exactly
\(\prod_{i=1}^4 V_i\ne0\); they are fixed binary quartics.
Their fixed-size homogeneous Sylvester determinant is nonzero
in all 720 orders. In particular the quartics have no common
projective zero, including either coordinate axis:
a nonzero determinant means their degree-three multiples span
all binary forms of degree seven. This contradicts the
affine fit and proves the scoped chronology.

## Verification boundary

~~~sh
python3 -B verify_inputs.py
python3 -B replay.py
lean -j1 LateHeadExclusion.lean
sha256sum -c SHA256SUMS
~~~

The replay uses four fully split finite primes and verifies squarefree
degree-six fixed knot hulls, the fixed Lobatto weights and their
degree-13 moments, and the affine-fit coefficient arithmetic.
All four batches use finite elimination independently cross-checked
by integral Bareiss, with optional FLINT integer determinant
cross-check. The nonzero determinant families are on fixed algebraic
knots only. At a place over each split prime all fixed denominators
are units: the leading hull coefficient, the distinct root differences,
the primitive denominators, and the Cramer pivot are checked. Hence
no real assignment of these fixed ordered knots gives a zero
determinant. No unknown clock, amplitude, or projective parameter
is reduced modulo a prime. The stock Lean module checks the
quadratic-by-root quotient, the shadow cancellation and the pole
jet, not the rooted calculus or the exhaustive arithmetic.
