# A first honest positive Q-score must be at least nine; rank-deficient ninth prefix has finite model clocks

**Theorem.** Retain the strict real width-19 ERK12 aligned full-spread late-surplus \((r,q)=(4,4)\) chart with ordinary neutrality and a positive fixed Q-host, as in the [fixed-host structure theorem](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-structure/README.md). Let a be the first positive honest Q-score, \(k\) its original physical index. Then \(k\ge9\) (the known suffix gives \(k\le11\)).

If \(k=9\), write \(s=c_3\), \(x=c_6\), and \(\tau=2s\). There are two alternatives:

* The actual grade-four numerical space restricted to physical 1–8 has full rank eight. Then the stage-a row is itself aligned on this original prefix, with nonzero eighth coefficient, \(c_8=a\) and \(c_7\ne a\).
* Its rank is seven. Then with \(\hat s=s/a,\ \hat x=x/a\),
\[
\begin{split}
 D(\hat s)\hat x&=\hat s(30\hat s^2-20\hat s+3),\\
 D(X)&=200X^4-240X^3+120X^2-30X+3,\qquad D(\hat s)\ne0 .
\end{split}                                                       \tag{1}
\]
In this deficient alternative the entire set of eight effective model-clock candidates is finite algebraic over the fixed-root field; the actual three host w-amplitudes and the silent accessory clock are not thereby proved finite. In particular this is a finite-clock reduction, not exclusion of every ninth prefix.

All other fixed-host cases from the suffix theorem remain separate. No unrestricted ERK12 interval change is claimed.

## 1. Seven predecessors are impossible by original prefix ranks

Use grades equal to rooted size minus one and the exact first-six inlet inherited in the fixed-host theorem. The literal nondirty coordinates 1,3,4,5,6 have four numerical labels \(0,s,\tau=2s,x\), all distinct, with repeated \(\tau\) at 4,5 and \(w_4\ne w_5\). The dirty axis is the actual physical2, and \(w_3,w_4,w_6\ne0\). The two raw repeat reads (u,w) are independent, so neither 4 nor 5 is an honest score. Therefore the grade-three room
\[
                    E_3=\mathcal P_3(c)+\langle d,w\rangle
\]
has full restriction rank six on the first six physical rows: scalar cubics span the constants on the four nondirty fibres, w distinguishes the repeated peers, and d supplies the independent physical2 axis. Every shorter initial prefix also has full grade-three restriction rank.

The fixed-host geometry proves that there is no additional nondirty raw at \(\tau\) before the first positive score a. If \(\tau=\kappa\), stages 4,5 already exhaust the two early host raws (the other raw is physical15 and unique host score16). If \(\tau\ne\kappa\), it is the other accessory label; 4,5 exhaust the unique active model and unique silent accessory raw there. Any other same-clock honest fixed score is not before a. At any other earlier label \(0,s,x\), an additional seventh predecessor peer must have a different w-value from the existing peer: this follows from distinct host raw w-values, the active/silent accessory distinction, or a possible new effective origin-clock model raw with \(w=P(0)\ne0\), in contrast with the literal origin w=0. No other effective model duplicates are present.

Consequently if a has at least seven predecessors, the actual grade-four room
\[
                  E_4=\mathcal P_4(c)+\langle d,w,Cw\rangle
\]
has full rank seven on original physical 1–7. If stage7 has a genuinely new numerical clock, scalar quartics span the five nondirty fibre constants and w distinguishes \(\tau\). If stage7 repeats one of \(0,s,x\), there are four nondirty fibres with two distinct duplicate fibres at different clocks. The restrictions of w and Cw modulo fibre constants distinguish both: their two contrast reads are \((\Delta_\tau,\Delta_y)\) and \((\tau\Delta_\tau,y\Delta_y)\), with nonzero determinant \(\Delta_\tau\Delta_y(y-\tau)\). In both cases the single d-axis increases the rank to seven. This includes a new raw at numerical origin and assumes no unjustified distinct-clock hypothesis.

Now let B be the actual a-row restricted to all its k−1 predecessors and let \(A_*,C_*\) be their original prefix tableau and clocks. For any genuine grade-at-most-five profile with scalar polynomial model \(g(X)\), honesty of a through grade six gives
\[
                      B\,\mathbf v=\int_0^a g(X)\,dX .
\]
This is just the ordinary order-six rooted condition for the scaled prefix method. Define the actual local rows
\[
 \beta_*=B(aI-C_*),\qquad
 h_*=2\beta_* A_*-\beta_*(aI-C_*).
\]
The local grade-four identity gives that \(BA_*-\beta_*\) annihilates \(E_4\) restricted to the prefix, by integrating \(Jg\) and \((a-X)g\). Likewise \(h_*\) annihilates the grade-three prefix, since for every such scalar g,
\[
 2\int_0^a(a-X)(Jg)(X)\,dX=\int_0^a(a-X)^2g(X)\,dX .
\]
All profiles involved have grade at most five before B is applied. We must have \(h_*\ne0\): \(\beta_*\mathbf1=a^2/2\ne0\), and if \(h_*=0\), its defining equality at the last nonzero \(\beta_{*,i}\) would give \(\beta_{*,i}(a-c_i)=0\) by strictness, contrary to \(\beta_{*,i}=B_i(a-c_i)\ne0\).

If the honest row had at most six predecessors, full grade-three prefix rank would immediately force \(h_*=0\). If it had exactly seven, full grade-four rank would give \(BA_*=\beta_*\), hence \(\beta_{*,7}=0\) by strictness, so also \(h_{*,7}=0\). Full grade-three restriction on the first six would then give \(h_*=0\) again. Thus the first positive honest score must be physical at least nine.

The same proof shows that a hypothetical positive honest row with more predecessors cannot have B supported only on the first seven: restriction to that physical prefix is still a genuine order-six identity for every grade-at-most-five profile, because of actual triangularity.

## 2. The full-rank eighth prefix forces a literal endpoint repeat

For a at physical9 with full rank-eight \(E_4\) restriction, \(BA_*=\beta_*\). We have \(B_8\ne0\) by the last assertion of §1, so \(\beta_{*,8}=0\) and hence \(c_8=a\). Therefore \(h_{*,8}=0\). If \(c_7=a\) also, then \(\beta_{*,7}=0\) and \(h_{*,7}=0\) (only possible later contribution is \(\beta_{*,8}=0\)). Full grade-three restriction on the first six would contradict \(h_*\ne0\). This proves the aligned case of the theorem.

## 3. The deficient eighth prefix has a single explicit clock equation

Assume instead rank less than eight; §1 proves it is exactly seven. Put
\[
\begin{aligned}
 M(X)&=X(X-s)(X-2s)(X-x),\\
 R(X)&=X(X-2s)\,[sx-(x-s)X].
\end{aligned}
\]
The two genuine grade-four profiles \(M(c)\) and \((s^3/w_3)(C-2sI)w-R(c)\), each corrected by a suitable multiple of d at physical2, vanish on the first six. The second assertion uses the exact original first-six identity
\[
                       w_6/w_3=x^2(2s-x)/s^3
\]
from the previous inlet, and follows by substitution at \(0,s,2s,x\). Their scalar models are \(M\) and \(-R\); they are independent because M has degree four and R has degree at most three and is nonzero. The actual grade-four room has dimension eight, so the rank-seven restriction to the first eight has a nontrivial kernel in their two-dimensional span. For some scalars \(\lambda,\mu\), not both zero, the genuine grade-four profile with scalar model \(S=\lambda M-\mu R\) is zero on the entire first-eight prefix. Its C-mark remains zero and has grade five. Thus
\[
                       \int_0^a S=0,\qquad\int_0^a XS=0 .
\]
Use the exact identity \(M-R=X^2(X-2s)^2\), and scale \(X=aY\). The moment determinant of the latter nonzero polynomial with R, for marks 1,Y on \([0,1]\), must vanish. Writing \(t=s/a,\ u=x/a\), the normalized polynomial \(W=Y^2(Y-2t)^2\) and R have moments
\[
\begin{aligned}
 \int W&=1/5-t+4t^2/3,& \int YW&=1/6-4t/5+t^2,\\
 \int R&=t/4-2t^2/3+u(-1/4+t-t^2),&
 \int YR&=t/5-t^2/2+u(-1/5+3t/4-2t^2/3),
\end{aligned}
\]
where the common powers of a cancel. Expanding their two-by-two determinant, multiplied by 1800, gives
\[
                 -t(30t^2-20t+3)+u D(t)=0 .
\]
This is (1). If \(D(t)=0\), then \(t\ne0\) forces \(q(t)=30t^2-20t+3=0\). But the exact identity
\[
             27D(t)=(180t^2-96t+26)q(t)+(3-2t)
\]
then requires \(t=3/2\), not a root of q. Thus \(D(t)\ne0\), with every division guarded.

## 4. All effective model clocks are finite in the deficient case

The fixed positive a, host \(\kappa\) and monic P all belong to a fixed algebraic extension. If \(\tau=\kappa\), s is the fixed \(\kappa/2\), and (1) fixes x. Otherwise \(\tau\) is the offhost accessory label. Since s and x are distinct from \(\tau\), the nondirty raws at 3 and 6 with nonzero w are each either the singleton active offhost model or one of the early host raws; they cannot be the sole silent accessory, which is at \(\tau\). If one clock is the host, it is fixed: \(s=\kappa\) fixes x by (1), while \(x=\kappa\) and (1) give a nonzero polynomial of degree four for t (its leader is \(200\kappa/a\ne0\)). If both are offhost models, their actual \(w=P(c)\) and the first-six equation give
\[
 P(x)=P(s)(x/s)^2(2-x/s).
\]
With \(q(t)=30t^2-20t+3,\ x=a t q(t)/D(t)\) this is the polynomial equation
\[
 D(t)^3P(a t q(t)/D(t))
                   -P(at)q(t)^2[2D(t)-q(t)]=0 .             \tag{2}
\]
After expanding the first term it is a polynomial of degree exactly twelve: the constant coefficient \(P(0)\ne0\) contributes the leader \(200^3P(0)\), and all other terms have degree at most eleven. Thus it gives a finite algebraic candidate set for t, and (1) then for x. This proves finiteness of s,x in all deficient cases with no arbitrary-variable modular integrality assumption.

In every case at least one of original 3,6 is an offhost active model: if \(\tau\) is offhost, at most one of their clocks can be the host; if \(\tau=\kappa\), neither is the host and at most one can be the single silent accessory. Therefore w3 is finite once these clocks and which is active are specified: it is P(s) in the first option, or is obtained from \(w_6=P(x)\) by the nonzero first-six ratio in the second.

The nonzero scalar kernel combination \(\lambda M-\mu R\) from §3 is unique up to scale. Indeed the two integrals of M,R cannot both vanish because \(\int_0^a(M-R)>0\). If \(\mu=0\), all preceding nondirty clocks belong to the fixed four-label set \(0,s,2s,x\). Otherwise put \(K=-\lambda/\mu\), determined by the two fixed scalar integrals (the first integral of M is nonzero in this case). Every original nondirty prefix read at clock \(X\ne2s\) then satisfies the cubic polynomial model
\[
       w=\frac{w_3}{s^3}\,X[sx-(x-s)X+K(X-s)(X-x)].
\]
Every offhost active model before a has \(w=P(X)\). Away from the possible model at \(2s\), its clock thus belongs to the roots of a finite cubic whose constant is \(P(0)\ne0\) after subtracting the displayed cubic. Hence the entire set of *preceding offhost model labels* is finite algebraic. This statement does not assume the single silent accessory clock is one of those labels.

There are five offhost model raws altogether before physical12, with one or both early host raws preceding a. Because a is physical9, its eight predecessors therefore contain \(n=4\) or \(n=3\) offhost models, respectively. The remaining offhost early model hull \(M_5(X)\) of degree five is a product of the monic n-node preceding hull \(M_n\) and a monic factor of degree \(5-n\le2\). The last two offhost models after 11 have the fixed finite labels \(1-\delta,1-z_*\) (tail theorem), and the host is one effective model label \(\kappa\).

The exact adjoint h-pool Vandermonde gives two more linear conditions on this quintic hull. Indeed the eleven nonzero h-pools occur at the three P-score clocks and the eight effective model labels, and have zero moments through degree nine. Thus for each forward P-root \(r=1-\rho\),
\[
 S_r P'(r) H_8(r)=\text{nonzero common constant},\qquad
 H_8=(X-\kappa)(X-1+\delta)(X-1+z_*)M_5.
\]
The actual calibrated ratio \(S_r=-\omega_r\rho^2(\rho-p)/(4q_0(\rho))\), with q0 affine root \(\delta\), cancels the \(\delta-\rho\) factor. Hence
\[
  \omega_r\rho^2(\rho-p)^2 P'(r)(z_*-\rho)\,M_5(r)
          =\text{same common constant for all three P-roots}.
\]
All three multipliers are nonzero by fixed distinctness, positive Lobatto weights, and the exact suffix quadratic's no-fixed-root guard. Also \(M_n(r)\ne0\) because effective models avoid P-roots. This makes the evaluations of the remaining degree-at-most-two monic factor at three distinct r proportional to a single fixed nonzero vector. Evaluation on three nodes is injective in degree at most two; the preimage of that line has dimension at most one, and a monic normalization yields at most one candidate factor. All other fixed choices are finite, including \(z_*,\delta\). This proves the asserted finiteness of all effective model-clock candidates in the rank-deficient ninth prefix.

No claim is made that the still-free host raw polynomial-feature amplitudes or the offhost silent accessory clock are finite under these arguments, or that any candidate is an actual order-twelve tableau. No native Lean or global lower-bound claim is made.
