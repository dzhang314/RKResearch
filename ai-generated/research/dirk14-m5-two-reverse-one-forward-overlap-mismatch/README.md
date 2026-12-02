# Real DIRK14 width 19, \(M_5\): the actual local overlap requires an unmatched reverse fourth

**Scoped result.** Use the real ordinary order-14 width-19 \(C(2)\), literal-terminal-one full-\(E_{11}\) \(M_5\) chart with \(k=2,z_{\rm core}=1\), nonzero numerical \(q\)-pools, \(h\in U_f\), and an *actual* mask/head overlap \(hw\ne0\). Then \(f_4=2,f_5=3\), the mask clock \(\tau\) is a proper fixed Lobatto root, there is an active head outside the mask at the **same clock**, and \(M_4\ne U_r\). At exactly eight head clocks, \(w\) must in fact vary on those outside-mask rows, so \(hw\) is a genuine grade-nine escape from \(\operatorname{Ann}U_r\). This is a necessary flag/chronology condition, not an exclusion of the remaining overlap, the disjoint-mask branches, or unrestricted width 19.

## 1. Previously paid identity and nonidentity forks

The [local fourth reduction](../dirk14-m5-one-forward-local-fourth-reduction/README.md) gives a literal indicator \(H\) at one nonzero clock \(\tau\), \(h=\mu H\), \(\mu\ne0\), and \(v=(C-\tau)w\in F_4\). The actual \(w\) varies on \(H\), whose average \(w\) is zero by orthogonality. The genuine square and terminal read give
\[
 v^2=w(x-\tau)P_0(c),\qquad S=(x-\tau)S_0,\qquad u_s=-G(\tau)H ,
\]
where \(x\) denotes the scalar clock in the polynomial factors, \(\deg P_0\le4,\ \deg S_0\le3\). In particular \(v=P_0(c)\) on all off-\(\tau\) head support and
\(\Delta_0=G+S_0P_0\) vanishes at its labels. The same reduction already excludes the **identity** \(\Delta_0=0\) unless \(G(\tau)=0,\ P_0(\tau)\ne0\), and there is an outside-mask active head at \(\tau\). In that exceptional identity situation \(S_0(\tau)=0\); \(S\) has a double zero at \(\tau\). The new work pays the remaining assertion about the nonidentity and the reverse \(M_4\).

## 2. Nonidentity with no outside-mask head: exact affine-tap transfer

Assume \(\Delta_0\ne0\); there are exactly eight head labels and \(\Delta_0=\omega H_{\rm off}\) with \(\omega\ne0\), where \(H_{\rm off}\) is the monic hull of the seven off-\(\tau\) heads. Suppose first **all** active head entries at \(\tau\) are on \(H\). If \(G(\tau)\ne0\) this is automatic, since \(S(\tau)=0\), \(u_s=-G(\tau)H\), and the literal terminal is the only possible exception at \(\tau=1\); there \(w_s=0\).

Let \(H_*=(x-\tau)H_{\rm off}\). The true \(q\mathcal P_3\) and \(w\mathcal P_3\) moment budget is degrees zero through six, so \((qw)_{\rm pool}(r)=\eta/H_*'(r)\) on the eight labels. The same local terminal pairing as in the [nonlocal cubic proof](../dirk14-m5-two-reverse-one-forward-nonlocal-cubic/README.md) gives \(G(r)q_{\rm pool}(r)+S(r)(qw)_{\rm pool}(r)=0\). If \(\eta=0\), only the seven \(G\)-roots could have nonzero numerical \(q\) pools, against the required eleven. Thus \(\eta\ne0\). Now the actual \(hw=\mu\,\mathbf1_{c=\tau}w\) lies in numerical \(B_\infty=\operatorname{Ann}U_r\) by clock invariance, and its true grade is nine. Its \(q\)-read is \(\mu(qw)_{\rm pool}(\tau)\ne0\), with no collapse of the physical amplitudes on \(H\). Since \(M_4\subset U_r+\mathbb Rq\) annihilates this actual grade, the nonzero detector forces \(M_4=U_r\).

The actual \(bH\in U_r\) since \(h\) has grade three and \(M_3\subset U_r\). Also \(bw\in U_r\): its head polynomial from \(M_6=U_r+q\mathcal P_2\) vanishes at three nonzero numerical \(q\)-pools outside the eight head labels. Thus ordinary weight kills the trace on \(H\), including \(w\) on that block; on off-\(\tau\) heads \(w\) is a single nonzero amplitude \(P_0(r)/(r-\tau)\), so their ordinary class masses vanish. Off the mask and head the ordinary support lies on the eight fixed clean Lobatto clocks, and the true ordinary clean masses are positive, including a distinct clean class at \(\tau\) if \(G(\tau)=0\). No physical individual weight is signed.

The Cauchy numerator proof of the nonlocal packet is still valid with \(H_*\) and \(G\), including shared roots where \(S\) vanishes. Now its decomposition is
\[
 \mathcal C=-\frac{\eta S}{G H_*}
            =-\frac{\eta S_0}{G H_{\rm off}}
            =\frac{\eta}{P_0 H_{\rm off}}-\frac{\eta\omega}{P_0G}.
\]
Here \(P_0,G\) are coprime: a shared root off \(\tau\) would be an off-pole head with \(v=P_0=0\) despite \(v=w(r-\tau)\ne0\). At \(\tau\), if \(G(\tau)=0\) then \(\Delta_0(\tau)\ne0\) gives \(P_0(\tau)\ne0\). At each shared off-pole root the first fraction accounts exactly for its head-class residue via \(w=P_0/(r-\tau)\). At \(\tau\) itself the first fraction is regular, and the mask has \(q\)-sum zero since \(q(H)=0\); the literal terminal also is \(q\)-silent. Thus the ordinary clean \(G\)-classes have the exact signed residues \(-\eta\omega/[P_0(r)G'(r)]\), all nonzero.

The actual grade-four contrast \(\Theta=P_0(c)-v-P_0(\tau)H\) is now clean-only, with model \(P_0\), and agrees with it on all clean rows. The two proper clean diagonal refunds and quartic fit of the [fixed affine-tap proof](../dirk14-m5-two-reverse-zero-forward-exclusion/README.md), §2, use only these hypotheses; \(F_7\) is zero at clean and the same sole scalar \(F_8\) leak is paid.

For the reverse step, no two-amplitude assumption on \(H\) is needed. Off \(\tau\), \(B_\infty\) has simple clean/head class traces. At \(\tau\), since \(w\) is supported on \(H\), its trace splits into the two-dimensional \((1,w)\) on the mask and a possible separate clean class (or literal terminal); the latter is isolated by the complement of \(H\) on that clock. Work with the precise rightmost-pivot quotient in the [one-forward zero-pool transfer](../dirk14-m5-two-reverse-one-forward-zero-pool-exclusion/README.md), §3. On the mask choose independent trace columns from right to left in actual reverse chronology, expressing each earlier omitted coordinate as a combination of later selected coordinates. This quotients by \(U_r\), commutes with clocks, and yields a lower-triangular projected \(N'\). Its projected ordinary read is zero at mask coordinates since \(b\) kills their entire trace, and is the usual eight-node clean distribution elsewhere. The true degree-at-most-three scalar primitive discrepancies vanish in the quotient since \(M_4=U_r\). Its only correction line is \(\pi N U_r\subset W\mathcal P_1\), which has rank one (at most one since \(Nd_{\rm ref}\in U_r\), not zero by the first actual clean \(y,y^2\) reads). Degree four has the same affine head cap. Thus the very same three-point affine-tap test applies to these same fixed ordinary and reflected Lobatto operands. The two exact products \(29895,178144\) exclude the contrast and hence the nonidentity with no outside-mask head.

## 3. The remaining overlap must have literal \(M_4\ne U_r\)

By §§1–2 every surviving overlap now has an outside-mask active head at \(\tau\), so the terminal formula gives \(G(\tau)=0\). As \(\tau\ne0\), it is one of the six proper \(D\)-roots, not numerical 1. In the nonidentity case \(m=8\), \(\Delta_0(\tau)\ne0\) gives \(S_0(\tau)P_0(\tau)\ne0\); \(S\) has a simple zero there. The double-zero identity case is separate. In both cases the local numerical trace at that clock is \(\operatorname{span}(1,H,w)\).

Suppose \(M_4=U_r\). Then \(E_9=B_\infty\), so the very real grade-nine product \(hw\) lies in that local numerical trace. Writing \(Hw=a+bH+d w\), the varying \(w\) values on the literal mask force \(d=1\) and \(a+b=0\). On all outside-mask rows at \(\tau\), \(Hw=0\), hence \(w=-a\) is constant; the genuine outside active head makes it nonzero.

In this hypothetical equality case \(bw\in U_r\) for **any** head count. In fact \(bw=u_r+qB\) with \(\deg B\le2\), and multiplication by \(C-\tau\) gives \(bv\in M_4=U_r\). Clock invariance and nodewise orthogonality force \((x-\tau)B\) to vanish at all at least five raw \(q\)-labels, so it is zero. Consequently \(bw\) has zero local sum at \(\tau\). Since \(bH\in U_r\) annihilates both the unit and \(w\) on the mask, the ordinary sum outside it at \(\tau\) must also vanish (its common head value is nonzero). Thus the numerical ordinary weight vanishes at the proper Lobatto knot \(\tau\). Away from \(\tau\), each off-mask head has one nonzero amplitude and hence zero ordinary class weight by \(bw\in U_r\). All remaining ordinary weights are supported on the fixed Lobatto grid, which must have its positive standard mass at **every** knot. This is a contradiction. We conclude \(M_4\ne U_r\). By the actual lower-cap rule this entails local \(d_{\rm ref}\) and \(M_4\cap U_r=\mathbb R d_{\rm ref}\), not that the reflector and mask use the same clock.

When \(m=8\), \(bw\in U_r\) already follows directly from the eleven numerical \(q\)-pools, even without assuming \(M_4=U_r\). The same ordinary-sum contradiction forbids a constant nonzero outside-mask \(w\). Thus in that case there are at least two distinct outside-mask amplitudes as well as the two or more on the mask. It follows directly that \(Hw\notin \operatorname{span}(1,H,w)\); hence the true \(hw\in E_9\) is a genuine localized escape from numerical \(B_\infty\). At \(m\ge9\) this last escape is not proved solely by \(M_4\ne U_r\).

## Replay

~~~sh
python3 -B replay.py
lean -j1 OverlapMismatch.lean
sha256sum -c SHA256SUMS
~~~

The replay is the same byte-pinned fixed Lobatto cofactor arithmetic; the new contribution is the actual rightmost-pivot transfer and the distinct literal flag obstruction. The module verifies the local cleared trace identities, not the full real stage flags.
