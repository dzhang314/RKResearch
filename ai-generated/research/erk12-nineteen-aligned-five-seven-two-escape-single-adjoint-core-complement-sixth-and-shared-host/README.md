# A genuine sixth cubic donor and the shared-host numerator

**Scope.** Retain the [complementary localized cubic chart with literal reverse tail](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-literal-tail/README.md) (\(\alpha=0,\delta=1\)) in the real width-nineteen aligned full-spread single-clock two-escape core. Let \(\theta=c_2\), \(t=c_3\), \(p=2t=c_4=c_5\), and let \(\xi\) be the fixed interior shared root of \(N_1\) and \(D_5\). Put \(J_5=F/N_1\), \(F=XD_5\).

1. Literal stage 6 is cubic-active at a nonzero clock \(r=c_6\), distinct from \(t,p\), with
   \[
                       v_6=\frac{\theta}{4t}r^2(r-p).
   \]
   If literal stage 7 is clean at \(q=c_7\), then \(q\notin\{0,p,\xi\}\), and its clock determines \(r\) from the displayed relation in §2.
2. For \(\beta=0\), \(M_3(\xi)=0\) **if and only if** a literal raw cubic peer has clock \(\xi\). In the no-peer branch, the actual stage-15 host read and the full five-root raw hull satisfy the exact nonzero identity in §3.

These restrictions use the original strict ordering; neither the unrestricted real interval (**19–20**) nor the whole complementary chart is closed. Written exact proof with a small symbolic check, not a native Lean result.

## 1. A new cubic peer is forced immediately after stage 5

The known low pure flags are \(F_3=\mathbb Rd+\mathbb Rv\), \(F_4=\mathbb Rd+vP_1\), and \(F_5=\mathbb Rd+vP_2+\mathbb Rw\). Here \(P_k\) denotes scalar polynomials of degree at most \(k\) evaluated at the clock. Write \(Jf(X)=\int_0^X f(s)\,ds\).

First suppose stage 6 were clean, so \(d_6=v_6=0\). The only nonzero \(d\)-read on its strict predecessors is stage 2. Indeed for \(\lambda=0\) it is the only such read, and for \(\lambda\ne0\) the other \(d\)-peer is the actual first reverse score at stage 18. Thus \(v_6=(Ad)_6=0\) gives \(A_{62}=0\). Set \(H_3(X)=X(X-t)(X-p)\). All other predecessors have clocks \(0,t,p\), so \((AH_3(c))_6=0\). At the clean stage the same grade-four advance equals
\[
                       JH_3(c_6)=c_6^2(c_6-p)^2/4 .
\]
This forces \(c_6=0\) or \(p\). Either would duplicate one of the existing clean peers at stages 1 or 5 away from the shared host \(\xi\). The only possible other duplicated clean label is the \(h\)-clock when \(h\) is clean, but there its second peer is already stage 18 if one is present at stage 1 or 5. Thus stage 6 cannot be clean.

It is not \(d\)-active by the same exact \(d\)-inventory. Its \(v\)-clock differs from \(t,p\): the off-\(h\) raw cubic peers have distinct numerical labels, and the only possible repeated cubic label consists of the two \(h\)-active peers when \(\beta\ne0\), one of which is stage 18. Thus none of stages 3, 4, 6 can repeat a \(v\)-clock.

The actual degree-two and degree-three polynomial advances have the following pure parts:
\[
\begin{aligned}
 Ac^2-c^3/3&=(2\theta/3)d+\left(-2+\frac{4t}{3\theta}\right)v,\\
 Ac^3-c^4/4&=(\theta^2/2)d+
           \left(-2\theta+\frac{t}{\theta}(p-c)\right)\odot v .
\end{aligned}
\]
Calibrate the \(d\)-coefficients at stage 2. For the \(v\)-coefficients use \(A_{32}=t^2/(2\theta)\) from \((Ac)_3=t^2/2\), \(A_{42}=-2t^2/\theta\) from \(v_4=\theta t^2\), and \(A_{43}=4t\) from \((Av)_4=(t-p)v_4\). The two nonzero \(v\)-reads are at distinct clocks, so these calibrations uniquely fix the actual constant and affine coefficients.

The strict row 6 evaluation of \(AH_3(c)\) is just \(A_{62}\theta(\theta-t)(\theta-p)\), with \(A_{62}=v_6/d_2\) and \(d_2=-\theta^2/2\). Comparing it to the advances above, using \(d_6=0\), gives
\[
                \frac{r^2(r-p)^2}{4}+\frac{t}{\theta}(p-r)v_6=0.
\]
Since \(r\ne p\), this yields the claimed cubic read. It also rules out \(r=0\) because \(v_6\ne0\).

## 2. If stage 7 is clean, its read recovers the cubic clock

A clean stage 7 cannot repeat \(0,p\) by the same clean-count argument and cannot be at the shared host (all its clean peers are in the literal reverse tail). Define
\[
 Q(X)=X(X-p)((r-t)X-tr),\qquad
 z=Q(c)-\frac{4t}{\theta}(C-pI)v-\frac{Q(\theta)}{d_2}d .
\]
This is a genuine grade-four column with scalar model \(Q\). It vanishes at all six predecessors: the nonzero cubic checks at \(t,r\) use \(Q(t)=t^4\), \(Q(r)=r^2(r-p)^2\) and the actual \(v_3,v_6\); at \(p\) both marked summands vanish. Therefore \(Az\) vanishes at the two clean stages 5 and 7. Its grade-five pure correction on clean sites is a common multiple of \(w\). The exact relation is
\[
               JQ(q)\,J_5(p)=\frac43t^5J_5(q).
\]
Here \(w_5=J_5(p)\ne0,\ w_7=J_5(q)\) even if \(w_7=0\). Since \(Q=rH_3-tX^2(X-p)\), the formula determines \(r\) with coefficient \(q^2(q-p)^2/4\ne0\), so there is no lost clean-clock exception.

## 3. At a shared polynomial root there must be an actual raw peer

Suppose \(\beta=0\). Let \(D\) be the five physical raw \(v\)-peers with distinct numerical clocks, \(H_D\) their monic hull, and write \(N_1(X)=\kappa(X-\xi)\) with \(\kappa\ne0\). If a peer in \(D\) has clock \(\xi\), its marker \(F(\xi)=v_iM_3(\xi)\) forces \(M_3(\xi)=0\) (it is nonterminal with \(d_i=0\)). We prove the converse in contrapositive form and keep the exact residual.

Let \(R=gA^2\), a nonzero scalar multiple of the first breaking row from the literal-tail theorem. It is nonzero at stage 15 and zero at stages 16–19. At every raw peer in \(D\), it is nonzero by the complementary census and \(R\)'s nonzero coefficient in the fifth complement. There \(h_i=g_i=0\); in particular all \(R_i v_i\) are nonzero. The genuine column family \(vP_3\subset E_6\) gives their four zero moments. Thus their Cauchy transform is \(\Lambda/H_D\) with \(\Lambda\ne0\).

The grade-five column
\[
                          z_0=J_5(c)-w-\frac{J_5(\theta)}{d_2}d
\]
vanishes at all \(d\)-peers (their common \(w\)-read is zero) and at all nonterminal clean nonhost sites. Its two host reads at stages 15 and 16 cannot both vanish: their \(w\)-reads differ because otherwise their localized contrast would lie in \(\mathbb Rh\), while \(h_{18}\ne0\). Furthermore \(g z_0=0\): the pure terms vanish by grade and the polynomial term by the paid scalar \(g\)-moments. The only relevant clean \(g\)-reads are those of stages 15 and 16, since \(g_{18}=g_{19}=0\), and all nonclean sites are \(g\)-silent. The earlier host score \(g_{16}\ne0\) consequently rules out \(z_{0,15}=0\).

Now suppose no raw peer in \(D\) has clock \(\xi\). The actual marker gives \(z_{0,i}=v_iM_3(c_i)/N_1(c_i)\) on \(D\). Subtracting the degree-two polynomial quotient of \(M_3\) by \(X-\xi\) costs nothing when evaluating \(R\), since \(RvP_2=0\). The other \(R\)-contributions to \(Rz_0=0\) are only at stage 15. Using \(\sum_{i\in D}R_i v_i/(c_i-\xi)=-\Lambda/H_D(\xi)\) gives the exact identity
\[
 R_{15}\big[J_5(\xi)-w_{15}\big]
             =\frac{M_3(\xi)\Lambda}{\kappa H_D(\xi)}\ne0 .
\]
The left side is nonzero by the actual local rank and the earlier genuine \(g\)-score just used. So \(M_3(\xi)\ne0\) whenever there is no raw host peer. With the distinct raw labels, this proves the claimed dichotomy.

## Replay

Small exact SymPy check of the polynomial advances and the chosen causal input. The local-rank and signed-residue implications are proved above.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
