# More than one dirty abscissa forces exactly five

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, the quadratic stage defect is nonzero at **one or five** distinct numerical abscissae. More precisely, the six-dirty possibility is excluded at every clock count and without a minimal-donor assumption. In the multidirty case the second distinct nonzero clean abscissa is never half the first. This does not exclude the five-dirty or solitary-dirty cases or change the unrestricted real stage interval of 19–20.

The [preceding rank count](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md) gives five or six dirty abscissae in the multidirty case. If there are six, [the two-input exclusion](../erk12-late-surplus-one-adjoint-six-dirty-fixed-clean-required/README.md) shows that at least one of the first two distinct nonzero clean abscissae is fixed. We will instead show that neither could be fixed. The key point is to control the early clean stages without assuming that every clean stage on an exceptional fixed fibre is individually truthful.

## The first two clean abscissae cannot change their primitive values early

Normalize those first two abscissae to $1,t$ and the tableau matrix to the same units. Put $P=1-3X/t+(4/t-2)X^2$, $k=X(X-1)(X-1/2)$, $B=(X-t)k$, $H=I_B$, writing $I_f(X)=\int_0^X f(z)\,dz$. Use the original vectors $\mathbf S$ with model $B$, $\mathbf U=A\mathbf S$, and $\mathbf h=H(\mathbf c)-\mathbf U$ from the [multidirty commutator](../erk12-late-surplus-one-adjoint-thirteen-all-multidirty-exclusion/README.md). The initial clean representatives at $1,t$ have $U=0$ and $H(1),H(t)\ne0$. Together with five independent dirty columns $\mathbf d\mathcal P_4(C)$, $\mathbf h,C\mathbf h$ span $F_6$ by their nonsingular two-clean minor. This applies to five as well as six dirty labels.

Use the genuine grade-five input $\mathbf W=C(C-I)(C-tI)(P(\mathbf c)-\mathbf d/\lambda)$ with model $W=X(X-1)(X-t)P$. Its actual values vanish on every dirty stage and on every clean stage at $0,1,t$. There are other clean abscissae because each of the seven fixed abscissae has a clean representative. Let $Y$ be the first *physical* occurrence of a clean stage outside $0,1,t$; we use its abscissa for the same letter. We have $A\mathbf W=0$ on the whole prefix **up to and including** that occurrence.

The defect $I_W(\mathbf c)-A\mathbf W$ belongs to $F_6$, so on every clean stage it equals $D(c_i)h_i$ for a single affine polynomial $D$. The first clean representatives at $1,t$ determine $D(1)=I_W(1)/H(1)$ and $D(t)=I_W(t)/H(t)$. The integrals are
\[
 I_W(1)=\frac{(2t-1)^2}{60t},\qquad
 I_W(t)=\frac{t^3(2t-1)(2t^2-6t+5)}{60}.
\]
If $t=1/2$, $D$ vanishes identically and $I_W(X)=X^2(X-1)^2(X-1/2)^2$. At stage $Y$ this would be both zero and nonzero. Thus $t\ne1/2$ throughout the multidirty chart. As $t\ne0$ and $2t^2-6t+5>0$ on the reals, both values of $D$ are now nonzero. At **any** earlier clean representative of $r=1$ or $t$, the equality $I_W(r)=D(r)h_i$ forces $h_i=H(r)$ and hence $U_i=0$. No claim of grade-six constancy on the entire exceptional fibre is needed.

## The first other clean abscissa has a fixed numerical incompatibility

Suppose there are six dirty labels. Their six rank contributions, seven clean fixed contributions, and the two extra clean contributions at $1,t$ exhaust the total local rank fifteen. Consequently no nonfixed clean abscissa outside $1,t$ exists, making $Y$ fixed. The clean part of each fixed fibre apart from $1,t$ has rank one: its individual clean stages are truthful through grade six by the nonzero clean fixed evaluation proved in the [rank-count packet](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md). This includes the origin, so $U=H(0)=0$ on its clean stages.

We also need dirty constancy *along the prefix*, not on the entire tableau. A common rank-three basis on an exceptional mixed fibre would not by itself imply independent constancy on its two statuses. Instead, restrict the previous identity $I_W(\mathbf c)-A\mathbf W=P(\mathbf c)V(\mathbf c)+D(\mathbf c)\mathbf h$ to the early dirty stages, where $P V$ denotes the dirty multiple and $\deg V\le4$. For dirty repetitions at fixed $1$ or $t$, the values $P,V,c_i$ are fixed, $A\mathbf W=0$, and $D(1),D(t)\ne0$. Therefore $h_i$, and hence $U_i$, is constant on these dirty repetitions throughout the prefix through $Y$. At any other dirty label the clean part, if present, has no disagreement by saturation; the local basis is $1,d$ at mixed fibres and $1$ at pure dirty fibres. This also applies to a nonfixed mixed $1$ or $t$. Thus $U$ is constant on dirty repetitions up to $Y$. We use no global constancy assertion on the dirty part at an exceptional fixed $1$ or $t$.

The first representatives of dirty $x,y,1,t,v$ have $U=0$ by the original chronology ($v$ is the fifth dirty abscissa); no new clean label precedes $v$. At the first representative of the sixth dirty abscissa $u$, if it occurs before $Y$, all earlier $U$ vanish: this follows from the preceding prefix constancy, including the clean stages. Only earlier dirty $v$ can have $S\ne0$. The all-stage commutator $(CA-AC-A^2)\mathbf S=0$ now gives $(u-v)U_u=0$. Distinctness implies $U_u=0$, which propagates up to $Y$ on that dirty label as well. We conclude $\mathbf U$ vanishes on **all** predecessors of $Y$.

Through-grade-six truth on the clean target $Y$ implies $I_H(Y)=(A\mathbf U)_Y=0$ and $I_W(Y)=(A\mathbf W)_Y=0$. As in the pinned commutator proof these equations, with $Y\ne0$, yield
\[
 q(Y)=48Y^5-324Y^4+890Y^3-1245Y^2+880Y-250=0,\qquad
 t=\frac{Y(4Y^2-9Y+5)}{6Y^2-15Y+10}.
\]
There are no real denominator exceptions: $6Y^2-15Y+10>0$, and $t\ne0$ by construction. Let $D_0(X)=(X-1)(132X^5-330X^4+300X^3-120X^2+20X-1)$. Its six roots are the original **nonzero** fixed abscissae. Form the squarefree resultant of $D_0(X)$ and $D_0(rX)$ in $X$, and remove $r-1$. The resulting degree-thirty $R(r)$ vanishes at every ratio of different nonzero fixed abscissae, including the endpoint. Exact arithmetic over $\mathbb Q$ gives
\[
 \gcd(q(Y),R(Y))=1,\qquad
 \gcd\left(q(Y),(4Y^2-9Y+5)^{30}R\big((6Y^2-15Y+10)/(4Y^2-9Y+5)\big)\right)=1.
\]
If normalized $1$ had been fixed, then $Y$ would have been such a ratio. If normalized $t$ had been fixed, then $Y/t$ would have been such a ratio. Both are impossible. This contradicts the previous fixed-node requirement and finishes the entire six-dirty exclusion. The computations are exact characteristic-zero identities, not a sample of real abscissae and not a native Lean proof.
