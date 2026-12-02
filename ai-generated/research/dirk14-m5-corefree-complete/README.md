# Real DIRK14, width 19: exclusion of the reverse-core-free M₅ chart

There is no real width-19 ordinary DIRK tableau of order 14 in the literal terminal-one, C(2), full-E₁₁ chart with the actual stage ranks
\[
 (e_7,e_8,e_9,e_{10},e_{11})=(14,15,17,18,19)
\]
and the specified **reverse core-free** one-escape bands
\(M_6=q\mathcal P_4,\ M_7^0=q\mathcal P_5\), as in the [M₅ companion](../dirk14-m5-corefree-local-grade-nine-refund/README.md). All hypotheses of that companion, including the low forward strip and literal endpoints, are retained. This is a **complete exclusion of that chart only**. It is not an unrestricted width-19 theorem or an assumption that every M₅ candidate is reverse-core-free.

The [cubic hiding](../dirk14-m5-corefree-cubic-hiding/README.md), [low-rank exclusions](../dirk14-m5-corefree-hidden-rank-branches/README.md), and [actual affine-pole classification](../dirk14-m5-corefree-affine-pole-residual/README.md) reduce it to \(z=2,f_4=2,f_5=4\) and two specific physical pole pockets. Constant reverse factor and invariant \(F_4\) without a grade-nine local escape are already impossible. We exclude both remaining affine pockets using the same paid cuts and a new use of the old split-prime **linear** resultant. We do not reuse the rank-three first-three chronology on this rank-four face.

## 1. Bring both actual physical pole pockets to the same interface

The eventual common notation is \(P\mid D\) a monic quartic, \(\rho,a\) the two omitted distinct proper roots, \(Q=(x-\rho)P\), and \(G=xD\). Write \(S_0\) for the genuine terminal head polynomial (\(\deg S_0=3\)), and \(H=L_6+L_7\), \(T=J[xQ]\), \(S=J_1[(1-x)Q]\), where \(J\) is left primitive and \(J_1 f(x)=\int_x^1 f\). In both cases \(G+S_0P=0\). A clean physical row has \(w=0\) and all forward core values zero, and can only be on the fixed eight Lobatto labels.

**Noninvariant \(F_4\).** The affine-pole classification has already recovered this geometry, including \(w=P(c)\) on the head outside \(\rho\), the genuine \(v=w+u_v\in F_4\), the single-clock hidden cubic, and the grade-five clean contrast \(\Theta=(C-\rho)(P(c)-v-\alpha h)\) with model \(Q\). It has true support \(0,a,1\), exact corresponding ordinary weights \(\beta_i\), and \(q=0\) on these three clean rows. The only other exceptional clock is \(\rho\); its unique clean row has actual \(b=\beta_\rho\), \(q=g\ne0\), and its other rows have \(b=0\). All \(q\)-active hidden rows at \(\rho\) precede the clean row \(i_a\), which precedes the clean row at \(\rho\). The local sum \(q_0=\sum_{c_i=\rho}q_i\) is nonzero and \(\sum_{\rho}q_i w_i=P(\rho)q_0\). These conclusions precede the discarded rank-three prefix proof.

**Invariant \(F_4=U_f\) with genuine escaping mask.** The affine-pole classification gives exactly two \(F_4\) masks at distinct proper clocks, the lone \(h\)-axis and a two-row mask at \(\rho\) with \(b=0\), \(q=(p,-p)\), \(w=(u,-u)\) and \(pu\ne0\). The third row at \(\rho\) is clean with \(b=\beta_\rho\), \(q=g=2pu/P(\rho)\ne0\). Thus \(q_0=g\) and \(\sum_\rho q_i w_i=P(\rho)q_0\). The same scalar factorization \(G+S_0P=0\), \(P\mid G\), and \(w=P(c)\) on head support away from \(\rho\) was obtained there, including \(\rho\) a fixed interior root. With \(Q=(x-\rho)P\) we have \(Q\mid G\) and the true grade-five clean \(\Theta=Q(c)-(C-\rho)w-\alpha h\), where the last term clears the single \(h\)-axis. The \(\rho\) block is automatically zero. This is actual grade five since **both \(w,Cw\in F_5\)**. If \(Q(0)=0\), then the fixed support is two proper clean rows and the terminal, and exact scalar moments of model \(Q\) force both proper clean weights. At its first actual proper active row, \(K_A\Theta\in F_7\) refunds the diagonal, while \(A(C\Theta)\) is exact at that row and forces the forbidden \(J[xQ](a')=0\). The 720 fixed divisor contacts in the branch companion cover this case. Hence \(Q(0)\ne0\), \(P\mid D\), \(\rho,a\) are the two omitted distinct interior roots, and the same true \(\Theta\) support and \(b,q\) reads at \(0,a,1\) follow from the paid degree-seven shifts and the Lobatto moments.

Here is the missing signed chronology in the invariant case. As in the noninvariant case, \(C\Theta=aQ(a)e_{i_a}+Q(1)e_s\) is grade six. The actual \(A(C\Theta)\), with the true zero terminal column, gives its exact nonzero \(T(r)\) on **every** proper clean row; it follows that \(i_a\) is the first proper clean row and the clean \(\rho\) row is later. The true grade-six weighted reverse input \(b(1-c)\Theta\) gives a nonzero multiple of \(e_{i_a}^{\mathsf T}A\) (the literal origin has zero row), and its exact signed primitive is \(bS(c)+qR_5(c)\), \(\deg R_5\le5\). This is the actual integration-by-parts error in \(M_7^0\); the terminal error is zero because \(Ae_s=0\). The zero at the later clean \(\rho\) row therefore fixes
\[
                    R_5(\rho)=-\beta_\rho S(\rho)/g \ne0.
\]
The fixed reflected contact \(S(\rho)\ne0\) is checked by the same Lobatto reflection or by the exact resultant replay. Neither of the two \(b\)-zero, \(q\)-nonzero mask rows can be later than \(i_a\), since its actual reverse column would then be \(q_iR_5(\rho)\ne0\). Hence both have strictly earlier physical indices.

Finally \(bw=qB_2(c)\) with degree at most two in either case. In the noninvariant case this follows from actual \(bv\in M_4\subset q\mathcal P_2\) and all core weights zero pointwise. In the invariant case both \(bw,bCw\in M_5=q\mathcal P_3\); comparing the two polynomial fits on the at least seven \(q\)-supported labels cuts the degree to two. The multiplier vanishes at \(\rho\) in both cases. On that clock the local \(U_f\) has zero clean value and is killed by the whole \(q\)-row (hence also by its hidden-only restriction). In the invariant case this holds directly on the literal masks. No substitution of a pooled entry for a physical reverse primitive has been made.

## 2. Counts and exact simultaneous cuts with variable earlier head count

Let \(m\) count true distinct head labels including \(\rho\), \(P_T\) the monic hull of the actual clean labels at roots of \(P\), and \(P_U=P/P_T\). In both pockets full numerical \(B_{12}\) has local trace \(1,w,U_f\). Off the pole there is one physical row per active head label, possible separate clean or \(h\)-mask rows not counted as heads. The pole uses one clean row, one head label, and its extra core dimensions. Thus width 19 gives
\[
                    m+\deg P_T=13.
\]
The actual \(q\) pools have zero scalar moments through 11 and are supported on these thirteen labels (the forced \(0,a,1\) clean rows and the distinct \(h\)-axis have \(q=0\)); the pole pool is nonzero. Consequently all thirteen pools are nonzero and
\[
 q_{\rm pool}(\lambda)=\kappa/(P_T H_*)'(\lambda),\qquad \kappa\ne0,
\]
where \(H_*\) is the full monic head hull. Since \(B_2\) vanishes at the clean \(P_T\) labels as well as \(\rho\), the possible \(m\)'s are the same \(9,12,13\) of the [head-count proof](../dirk14-m4-rank-three-corefree-head-count/README.md). Indeed if \(\deg P_T\ge2\), then \(B_2=0\), all actual \(b\) lies on clean rows, and the exact ordinary moments fix the full Lobatto rule, giving \(m=9\). Otherwise \(m=12,13\). Put \(B_1=B_2/P_T\) (zero in the \(m=9\) case). The signed ordinary difference from Lobatto, after pooling by clock, is
\[
           \delta_\lambda=\kappa B_1(\lambda)/(P H_*)'(\lambda)
                \quad(\lambda\text{ a root of }P H_*).
\]
On off-pole head labels this follows literally from \(bw=qB_2\) and \(w=P\); at the pole both sides are zero by its exact clean weight and zero hidden weights. Both difference rows have zero moments through 13, the proposed one by the degree bound \(\deg B_1\le m-11\) or zero, so the remaining at most four \(P\)-root values agree by Vandermonde. In particular no \(b_i\) of a split or present \(P\)-root is presumed positive.

Write \(X\) for the set of true off-pole head labels before \(i_a\), \(j=|X|\), \(\Omega\) for their monic hull, and \(\Lambda\) for the remaining off-pole head hull. Thus \(H_*=(x-\rho)\Omega\Lambda\) and \(\deg\Lambda=m-1-j\). The same actual \(A(C\Theta)\) and \(K_A(C\Theta)\), with the latter normalized by its nonzero scalar leak at \(i_a\), yield
\[
       N=T+P U_3=\Omega A_*,\qquad
       M=H+P U_4=\Omega C_*,
       \quad\deg N\le7,\quad \deg M\le8 .
\]
These are the literal zeros on *earlier physical rows*; on off-pole head rows there is no core value. At the pole pair both actual arrays are also zero on every \(q\)-active hidden row by the just-proved chronology. The hidden-only \(q\)-row kills the local core, pairs with the unit by \(q_0-g\), and pairs with \(w\) by \(P(\rho)q_0\). Thus
\[
        q_0 N(\rho)=g T(\rho),\quad q_0 M(\rho)=g H(\rho).
\]
At the other four fixed roots, the \(P\)-roots, \(N=T\) and \(M=H\). No division by a hidden pool is needed. At all five fixed roots \(r\) of \(Q\),
\[
                  C_*(r)T(r)=A_*(r)H(r).
\]
Consequently \(j\le5\): if \(j\ge6\), then either \(N=0\) by degree (impossible at the \(P\)-roots), or \(A_*,C_*\) have degrees at most one and two. The existing [five-point determinant](../dirk14-m4-rank-three-corefree-exactly-five-heads/README.md) is nonzero for these exact data.

Use the same true reverse column at \(i_a\) from §1 (for the noninvariant case, proved by the identical grade-six weighted input). The error is \(qR_5\), so at every late off-pole head, its actual zero is \(b_i S(c_i)+q_i R_5(c_i)=0\). Multiplying by \(P_U/q_i\) and using \(w=P(c_i)\) shows that
\[
             R_* = B_1 S+P_U R_5=\Lambda B_*,
             \quad \deg R_*\le m-4,\quad \deg B_*\le j-3 .
\]
At a missing \(P\)-root \(r\), \(\delta_r=-\beta_r\) and \(P_U=0\); at a present \(P\)-root, its literal clean row is after \(i_a\), and \(R_5(r)=-b_r S(r)/q_r\). Subtracting its actual \(b_r\) from \(\delta_r\) gives the same fixed value in both cases:
\[
            R_*(r)=-\beta_r P'(r)H_*(r)S(r)/\kappa.
\]
At the exceptional pole \(R_*(\rho)=-P_U(\rho)\beta_\rho S(\rho)/g\), because \(B_1(\rho)=0\) and the actual clean row is later. Meanwhile \(q_0\Omega(\rho)A_*(\rho)=gT(\rho)\) and the full pooled barycentric value is \(q_0=\kappa/[P_T(\rho)\Omega(\rho)\Lambda(\rho)]\). These are all paid nonzero divisors. They give
\[
              \kappa A_*(r)B_*(r)=-\beta_r Q'(r)S(r)T(r)
                 \qquad(r\text{ a root of }Q).
\]
The two sides therefore identify the **same** fixed real quartic
\(\kappa A_* B_*=F_a\), using \(\deg A_*\le7-j,\ \deg B_*\le j-3\). Here \(F_a\) has degree exactly four, and all five of its listed values are nonzero, as checked in the earlier [quartic proof](../dirk14-m4-rank-three-corefree-two-core-exclusion/README.md). These cuts have kept both individual hidden rows and did not collapse the pole into a fictitious stage.

## 3. The new four-head exit replaces the missing rank-three early law

For any polynomial \(U_0\) of degree at most four and any \(\nu\), suppose \(U_0(0)=0\) and \(U_0(\xi)=\nu P(\xi)\) for every \(\xi\in X\). In the noninvariant pocket form the genuine grade-five input \(\Xi=(C-\rho)(U_0(c)-\nu v-\alpha h)\), clearing the separate \(h\)-mask if needed. In the invariant pocket use \(w\) in place of \(v\): the actual product \((C-\rho)w\) is grade five since both \(w,Cw\in F_5\). The entire \(\rho\)-block is killed, and every earlier off-pole physical stage has been cleared by its actual type. This includes any earlier active zero head (its \(X\)-condition is enforced) and any unmasked dormant origin at zero. An earlier proper clean row is impossible by the paid \(Ae_{i_a}\) column. Thus \(\Xi\) vanishes strictly before \(i_a\). Its literal grade-seven commutator has zero clean value; the diagonal at \(i_a\) is nonzero, so \(\Xi_{i_a}=0\). The true primitive and its first clock shift now give
\[
 U_0(a)=0,\quad J[(x-\rho)U_0](a)=0,\quad J[x(x-\rho)U_0](a)=0. \tag{*}
\]
Their genuine errors cost at most \(F_6,F_7\), respectively. This argument needs neither a rank-three \(F_5\) nor any third-label reduced equation.

These tests imply \(j\ge4\). For at most three earlier labels, if \(a\notin X\) use the hull of \(X\cup\{0\}\), with \(\nu=0\), to contradict \(U_0(a)=0\). If \(a\in X\) but \(0\notin X\), interpolate \(U_0(0)=0,U_0|_X=P|_X\), \(\nu=1\), also a contradiction. If both \(0,a\) are in \(X\), put \(V=\prod_{\xi\in X\setminus\{0,a\}}(x-\xi)\) and use \(U_0=x(x-a)V R\), \(\deg R\le4-j\), \(\nu=0\). Both primitives in (*) imply the vanishing integral with every extra multiplier of degree at most \(5-j\). This includes \((x-\rho)V\), since \(j\le3\); the resulting integral of \(x(x-a)((x-\rho)V)^2\) on \([0,a]\) is strictly negative. Thus \(j=4\) or \(5\).

If \(j=5\), then \(A_*,B_*\) are quadratic and \(C_*\) at most cubic. The previous fixed five-point ratio and quartic factor proof applies on exactly the same data: its cleared cubic Sylvester determinants are nonzero at both split primes. This rules out \(j=5\).

If \(j=4\), exact degree four forces \(B_*=\beta(x-u)\) linear, \(F_a(u)=0\), \(\beta\ne0\). Let \(K_u\) have degree at most three and interpolate
\[
      K_u(r)=\frac{(r-u)T(r)}{F_a(r)}
                   \qquad(r\text{ a root of the quartic }P).
\]
The earlier hull obeys
\[
                  \Omega=\mu K_u+\gamma P,\qquad \mu=\kappa\beta\ne0 .
\]
Indeed \(N(r)=T(r)\) at those four roots, and the degree-four difference is divisible by the monic \(P\). This argument uses only the four unexceptional contacts even if \(g/q_0\ne1\). Now use \(U_0=K_u-K_u(0)P/P(0)\) in (*). It is anchored and on every earlier head it is \(\nu P\) with the **same** \(\nu=-\gamma/\mu-K_u(0)/P(0)\), even if one of those heads shares clock zero. The only denominator \(P(0)\) is nonzero. We obtain
\[
                   P(0)K_u(a)-P(a)K_u(0)=0.
\]
This is precisely the fixed linear remainder test verified for all 30 ordered pairs \((a,\rho)\) by the [active-pole scalar replay](../dirk14-m4-rank-three-corefree-active-pole-exclusion/README.md) (the fixed polynomial may be rescaled by nonzero \(P(0)\)). Its resultant with \(F_a\) is nonzero, with products 77 and 1331 modulo 1237 and 1361 respectively in that normalization. No real \(u\) can satisfy it. This excludes \(j=4\) in both geometries.

The two possible local grade-nine affine escapes are therefore both impossible, as are the previously closed low-rank and constant/no-escape cases. This exhausts the stipulated reverse-core-free M₅ chart.

## Reproduction and proof scope

    bash replay.sh
    lean -j1 HullScalar.lean
    sha256sum -c SHA256SUMS

The decisive fixed arithmetic depends only on the specified Lobatto roots, exact scalar quadrature weights, and primitive values, never on modular specialization of unknown physical clocks or matrix entries. The replay checks the underlying receipts and the optional independent all-five-contact linear resultant in the invariant pocket. The stock Lean file checks the denominator-free prefix identity. The overall chart proof is mathematical; it is not an unrestricted or native width-19 exclusion.
