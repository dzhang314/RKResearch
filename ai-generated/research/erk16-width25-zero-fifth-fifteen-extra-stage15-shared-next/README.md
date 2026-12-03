# Stage fifteen forces its next physical seed to share the extra clock

Consider the original strict explicit width-25 ordinary order-sixteen
chart with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
actual zero fifth fit, and fifteen reflected seed labels on fifteen
singleton physical seed rows. Work over a field with \(16!\ne0\).
Assume the unique nonseed/nonblind/nonterminal extra row \(e\)
is at physical stage **15**, and all eight original blind rows
physically precede it. Then the next actual seed row, at
**physical stage 16**, has \(y_{16}=y_e\).
This is a necessary shared-next constraint, not an exclusion
of a stage-15 tableau. The earlier-blind premise is supplied
for the nonorigin extra by the
[upper-primitive gate](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md)
in particular in characteristic zero and \(103\).

## 1. The actual constant suffix vectors and their reverse moments

The nine later seeds are stages 16–24, followed by the
terminal, as there are no later blind or extra rows.
Write \(a_i=y_{15+i}\), \(1\le i\le9\), in strict physical
order, and \(\xi=y_e\ne0\). By the
[singleton-extra structure](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
one has \(b_e\ne0,d_e=0\). The nine \(a_i\) are distinct,
but one may equal \(\xi\). For each \(k\) define
\(T_k(Z)=\prod_{i=k}^9(Z-a_i)\), and let \(g_k\) have seed read
\[
 d_{15+i}(g_k)_{15+i}=1/T_k'(a_i)\quad(k\le i\le9),
\]
zero on all other physical sites including the terminal.

Use the
[full graded bands](../erk16-width25-full-eighth-lower-middle-census/README.md).
For \(k\ge3\), \(g_k\in E_{5+k}\) by the signed
Vandermonde equations; \(g_1,g_2\) also belong to \(E_8\).
Thus strictness and the next grades give
\[
 Yg_k=a_k g_k+g_{k+1},\qquad
 Ag_k=\kappa_k g_{k+1}+\eta_k e_t\quad (k\ge3,\ k\le8).
\]
Here \(Y=\operatorname{diag}(y)\) and \(e_t\) is the
terminal axis. At the first two vectors there is additional
room: \(Ag_1\) has seed span \(g_2,g_3,g_4\), and
\(Ag_2=p g_3+q g_4+\eta_2 e_t\) for some scalars \(p,q\).
Indeed \(Ag_1,Ag_2\in E_9\) and the two later suffix lengths
are eight and seven, respectively, with five signed
constraints. The shifted \(g\)'s correspond to numerators
of consecutive degrees by cancellation of first factors
of \(T_k\).

Let \(D_n=b^{\mathsf T}A^n g_2\), \(F_n=b^{\mathsf T}A^n g_3\),
\(J_n=b^{\mathsf T}A^n g_4\), and use \(\kappa=\kappa_3\).
The same
[true reverse-word calculation as in the earlier tails](../erk16-width25-zero-fifth-fifteen-extra-stage16-shared-next/README.md)
gives for \(1\le n\le6\)
\[
 \begin{split}
 D_{n+1}&=pF_n+qJ_n,&
 (n+1)D_{n+1}&=a_2 D_n+F_n,\\
 F_{n+1}&=\kappa J_n,&
 (n+1)F_{n+1}&=a_3 F_n+J_n.
 \end{split}                                                 \tag{1}
\]
The two first equalities in each column come from actual
advances and \(A^n e_t=0\) at \(n\ge1\).
The word \(Y N^n-(n+1)N^{n+1}\) acting on \(b\),
with \(N=A^{\mathsf T}\), has residual in \(L_n\):
the leading polynomial terms cancel in
\(Y N^n b-(n+1)N^{n+1}b\).
Both \(g_2,g_3\) kill these \(L_n\) through \(n=6\),
so pairing gives the other two equalities.
Thus (1) is paid with the original physical flags.

## 2. The tail recurrence keeps two tested moments zero

We show that there are two indices in \(1,\ldots,5\)
at which **all** of \(D_n,F_n,J_n\) vanish, independent
of any relation between \(a_1\) and \(\xi\).

If \(\kappa=0\), (1) gives \(F_2,\dots,F_7=0\),
\(J_2,\dots,J_6=0\) and \(D_3,\dots,D_7=0\), as needed.
Otherwise let \(K=\kappa^{-1}\) and \(h_n=n+1-K\).
Then
\(J_n=K F_{n+1}\) and \(h_n F_{n+1}=a_3 F_n\).
Also
\[
 a_2D_n=((n+1)p-1)F_n+(n+1)qK F_{n+1}.                     \tag{2}
\]

* **\(a_2a_3\ne0\).** If \(F_n\) is nonzero at one of
  \(1,2,3\), then \(F_3,\ldots,F_7\) are nonzero by
  the \(h_n\) recurrence. Equating the two expressions
  for \(D_{n+1}\) from (1) and (2), and canceling these
  nonzero values, gives
  \[
    a_2(p h_n+qK a_3)h_{n+1}
     =a_3\bigl(((n+2)p-1)h_{n+1}+(n+2)qK a_3\bigr)
                                             \quad(n=3,4,5).
  \]
  This is a degree-two polynomial identity in \(n\).
  The leading coefficient forces \(p=0\) because
  \(a_2\ne a_3\). Canceling \(a_3\), the constant
  coefficient in \(n+2\) then gives
  \(a_2qK+1=0\), and the linear coefficient gives
  \(qK a_3=0\), contradiction.
  If the first nonzero \(F_l\) is instead at \(l=4,5\),
  then \(K=l\) since \(F_{l-1}=0\).
  Advancement gives \(D_{l-1}=0,\ D_l=qK F_l\).
  The \(n=l-1\) equation in (1) yields \(q=0\).
  Then \(n=l\) gives \(p=1/(l+1)\), and \(n=l+1\le6\)
  gives \(F_{l+1}=a_2 F_l\). But \(h_l=1\) gives
  \(F_{l+1}=a_3F_l\), contradiction. Thus
  \(F_1,\ldots,F_5=0\), \(J_1,\ldots,J_4=0\), and
  \(D_2,\ldots,D_5=0\).

* **\(a_2=0,\ a_3\ne0\).** Any nonzero \(F_n\) among
  \(1,\ldots,4\) would propagate to nonzero values at
  \(4,5,6,7\). Equation (2) would give
  \(((n+1)p-1)h_n+(n+1)qK a_3=0\) at \(n=4,5,6\).
  Its constant coefficient as a degree-two identity
  in \(n+1\) is \(K\ne0\), impossible. Therefore
  \(F_1,\ldots,F_4=0\), \(J_1,\ldots,J_3=0\), and
  \(D_2,\ldots,D_4=0\).

* **\(a_3=0\)** (so \(a_2\ne0\)). Apart from \(F_1\),
  at most one \(F_l\) with \(2\le l\le7\) can be
  nonzero, and that requires \(K=l\).
  If \(3\le l\le5\), then advancement gives
  \(D_{l+1}=pF_l,\ D_{l+2}=0\).
  The first recurrence for \(D\) at \(n=l+1\)
  forces \(p=0\). At \(n=l-1\) it then forces
  \(q=0\), since \(D_l=qK F_l\) and
  \(D_{l-1}=F_{l-1}=0\). Its \(n=l\) case then
  contradicts \(F_l\ne0\). If \(l=2\), the three
  sequences all vanish at \(n=4,5\).
  If \(l=6,7\), or there is no such \(l\), they
  all vanish at \(n=3,4\).

The comparisons use \(a_2\ne a_3\) only for genuine singleton labels,
and include all zero-clock and zero-advance cases.

## 3. Compare the first two extra-axis profiles

Set \(v_m=A^m e_e\), \(B_m=b_e\xi^m/m!\ne0\) for
\(0\le m\le7\), using the paid reverse primitive.
The original \(E_8\) membership of the literal extra
axis and its true advances give
\[
                 d_{15+i}(v_m)_{15+i}=P_m(a_i)/T_m'(a_i)
                       \quad (m\le i\le9),\qquad \deg P_m\le3 .
\]
The moving suffix has \(10-m\) seed sites and
\(6-m\) moment restrictions through grade \(8+m\)
for \(1\le m\le5\) (none for \(m=6\)).
The numerator is nonzero, since a terminal-only
advance would give \(B_{m+1}=0\) for \(m\le6\).

A degree drop from cubic \(P_1\) to lower \(P_2\)
is impossible. The nonzero \(g_4\) top coefficient of
\(v_1\) is the only contributor to a \(g_5\) term in
\(A v_1\); so a drop forces \(\kappa_4=0\).
Then \(v_2\) is in the seed span of \(g_2,g_3,g_4\),
\(v_3\) in that of \(g_3,g_4\), \(v_4\) in the
\(g_4\) line, and \(v_5\) is terminal-only.
Thus \(v_6=0\) contrary to \(B_6\ne0\).

For the two profiles, cancellation of the first physical
root in \(T_1\) now gives
\[
          (Y-a_1)v_1=\rho v_2+\beta g_2+\gamma g_3
                           +\delta g_4+\text{terminal}.
\]
If \(P_2\) is cubic, remove the same cubic degree in
\(P_1\); otherwise both degrees are already at most two.
This is the represented quadratic numerator in the
\(g_2,g_3,g_4\) basis, with no missing top-degree case.

Finally use the true mixed reverse word
\((N Y N^n b)_e=(n+1)B_{n+2}\) for \(1\le n\le5\).
As in the
[actual mixed-word argument](../erk16-width25-zero-fifth-fifteen-extra-not17/README.md),
the word is paid through length seven, its residual
is in \(L_{n+1}\) and hence vanishes at \(d_e=0\).
It gives
\[
      \beta D_n+\gamma F_n+\delta J_n
                     =\bigl((n+1)-\rho-a_1(n+2)/\xi\bigr) B_{n+2}.
\]
If \(a_1\ne\xi\) the affine multiplier on the right is
nonconstant and cannot vanish at two distinct tested indices.
The simultaneous zeros of the three actual tail sequences
from Section 2 contradict this. Thus the first later
physical singleton has \(a_1=y_{16}=\xi\), as claimed.
The shared-next continuation is separate.
