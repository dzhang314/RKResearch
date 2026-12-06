# Full-eleven M3-double: complete width-twenty rank-tuple exclusion

**Scoped theorem.** No real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen can have
\[
                (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,18,20).
\]
The preceding last two-mask packet excluded this tuple with zero reverse invariant core. We discharge every nonzero reverse invariant core by transferring the actual signed cubic-repair arguments having the same terminal-zero adjoint ranks. This transfer does not use the lower physical width, forward pure ranks, or \(C(2)\) of the earlier application. Other rank tuples remain separate, and no unrestricted width-twenty exclusion is asserted.

## 1. The actual terminal and adjoint ranks

Use grades equal to rooted tree order minus one, \(M_j=\operatorname{Ann}E_{13-j}\), and reversed physical chronology \(Y=I-C,\ N=A^{\mathsf T},\ v=b\) with indices reversed. The actual last ordinary weight is nonzero: a trailing zero-weight row could be literally trimmed to the previously excluded width nineteen. Full original \(E_{11}\) forces the true reflected \(D_1=D_2=0\). The literal terminal is therefore at \(c_s=1\), and the actual last column of \(A\) is zero; the first reverse physical row and clock are zero and \(v_1=b_s\ne0\).

The [width-independent saturated cubic obstruction](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank) proves \(\dim M_6^0\ge5\), with \(M_j^0\) the actual terminal-zero cut. Its hypotheses (true first two reflected defects zero, zero first reverse row/clock with nonzero scalar entry, actual marked advances, and exact scalar moments through twelve) are paid here. Since \(\dim M_6=20-e_7=5\), the whole \(M_6\) is terminal-zero and the terminal axis belongs to \(E_7\). The usual terminal separation in the [width-twenty rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives) gives \(e_s\notin E_6\) by the positive \((1-x)\)-weighted scalar Gram. Thus the genuine terminal-zero dimensions are exactly
\[
                 \dim(M_3,M_4,M_5,M_6,M_7^0)=(2,3,4,5,6).
\tag{1}
\]
The exact ordinary moments on \(v\) hold through thirteen. For degree at most six, the original primitive discrepancy \(N(vp(Y))-vJp(Y)\) lies in \(M_{\deg p+1}^0\), \(Jp(y)=\int_0^y p(t)\,dt\). The genuine \(N,Y\) advances are preserved through \(M_7^0\), since all starting physical terminal entries and the first reverse row are zero. In particular these are literally the signed hypotheses of the original lower-width \(M_3\) repair, not a claim about the numerical forward tree space.

## 2. Maximal invariant core and exact lower bands

Write \(U\) for the maximal \(Y\)-invariant subspace of \(M_6\). For every invariant subspace \(W\subset M_7^0\), eliminate its earliest pivots separately by numerical clock. This gives the clock-commuting projection \(\pi\), zero reinsertion \(E\), and omitted part \(Q=I-E\pi\) with range \(W\). Its physical quotient \(N'=\pi N E\) is lower triangular; its ordinary scalar base \(\beta=\pi v\) preserves all moments, since each local removed vector has sum zero by the genuine annihilator property and clock localization. The true reflected origin is unaltered. The exact correction is
\[
           N'\pi a-\pi N a=-\pi N Q a
\]
on any actual input vector \(a\).

For \(W=U\subset M_6\), the omitted primitive correction for scalar inputs of degree at most six lies in the projection of \(M_7^0\). The first three distinct nonzero retained weighted clocks \(a,b,c\) exist by the preserved scalar moments: otherwise the square of \(y\) times the hull of at most two nonzero labels would contradict the positive integral. Through the first physical weighted debut of the third of those clocks, every input \(\beta p\) for \(p=y(y-a)(y-b)(y-c)t,\ \deg t\le2\), is numerically zero. Hence their three primitive values \(Jp(a),Jp(b),Jp(c)\) are realized by the projected pure errors at those weighted positions (up to nonzero fixed scalar entries). This map has rank three, as its kernel would have four double roots at \(0,a,b,c\) in degree at most seven. Therefore \(\dim M_7^0-\dim U\ge3\), proving \(\dim U\le3\) and in particular noninvariance of \(M_6\).

Also \(M_7^0\) is not invariant: if it were, project along it and restrict the same three-dimensional polynomial family by the one linear constraint \(Q(vp)\in M_6\), costing at most one dimension. The projected primitive correction is then zero (the original discrepancy belongs to \(M_7^0\) and \(NQ(vp)\in M_7^0\)). Causality forces the same three scalar primitives zero on a nonzero polynomial in that family, impossible by the already-paid double-root rank. This argument uses only the true advances and distinct nonzero weighted debuts.

It follows that \(M_7^0=M_6+YM_6\) is a one-dimensional escape from \(M_6\). Apply the real-symmetric one-escape compression of the [earlier precise band proof](../dirk14-m4-cubic-hiding/README.md#1-reconstructing-the-single-head-local-core-in-this-chart), which requires precisely noninvariance, actual dimensions five and six, and real diagonal \(Y\). The proof here is identical: on the Euclidean complement to \(U\) inside \(M_6\), the compression of \(Y\) is symmetric; the one escaping row has a cyclic dual vector, since any orthogonal complement to its Krylov span would be invariant in \(M_6\). Choose \(q\ne0\) orthogonal to all but the final vector in that Krylov basis to obtain the independent successive \(Y\)-powers up through the escape. If \(k=\dim U\), this yields
\[
               M_6=U\oplus q\mathcal P_{4-k},\qquad
               M_7^0=U\oplus q\mathcal P_{5-k}.
\tag{2}
\]
The head is orthogonal to the invariant part node by node. It has at least \(7-k\) supported numerical labels, since otherwise the head polynomial band of (2) would be clock-invariant by interpolation, contrary to the proved noninvariance of \(M_7^0\). Comparing powers using the true lower \(Y\)-advances and those supported labels gives \(M_j\subset U\oplus q\mathcal P_{j-2-k}\) backwards for \(3\le j\le6\), where a negative polynomial degree denotes zero. The comparison uses only degree at most \(5-k\) at at least \(7-k\) labels. For \(k\le2\) these caps are all dimension equalities by (1); for \(k=3\) the needed equality is \(M_4=U\).

If \(k=3\), \(M_4=U\) is invariant. Project along \(U\) as above, now using scalar degree at most four. Both omitted corrections and actual primitive errors are in the projected \(M_5\), of dimension one. But for the first two distinct nonzero retained weighted labels \(a,b\), the two-dimensional input family \(y(y-a)(y-b)\mathcal P_1\) has zero numerical input through the second debut and independent two scalar primitive reads there (a kernel primitive has three double roots in degree at most five). This gives rank two in that one-dimensional error band. Thus \(k\le2\).

## 3. Transfer the two-axis and one-axis repair obstructions

Suppose \(k=2\). The paid bands are \(M_3=U,\ M_4=U+\mathbb Rq,\ M_5=U+q\mathcal P_1,\ M_6=U+q\mathcal P_2,\ M_7^0=U+q\mathcal P_3\). Project along \(U\) with the actual earliest local pivots, retaining \(\beta=\pi v,\ W=\pi q\). The retained origin has zero first row, zero clock, nonzero scalar entry and zero head. Summation preserves the exact moments of \(\beta\) and zero moments of \(W\) through at least degree two, since \(q\in M_4=\operatorname{Ann}E_9\). The projected \(NU\) lies in the constant line \(\mathbb R W\), with the true cubic residual in \(M_3=U\). Therefore the first two projected scalar errors are constant \(W\)-multiples. The [two-axis repair](../dirk14-m3-reverse-core-repair/README.md#2-two-local-axes-exact-repair-and-nine-read-contradiction) restores the first two exact primitives using only the retained origin and (if needed) first proper weighted row. Causality holds because the projected second error, when nonzero, forces \(W=0\) on the earlier strict prefix. Its nonzero repaired cubic is a constant multiple of \(W\). For \(j=3,4,5\) the genuine scalar caps before repair project into \(W\mathcal P_{j-3}\); for \(m=0,1,2\) the genuine head \(qY^m\in M_{4+m}\) advances to the projected \(W\mathcal P_{m+1}\), ending in true \(M_7^0\). Both corrections add only constants times \(W\). These are precisely the hypotheses of the signed nine-read cubic no-go invoked in that repair. Neither forward \(C(2)\) nor any lower physical width is used. This rules out \(k=2\).

Suppose instead \(k=1\). The actual bands are \(M_3=U+\mathbb Rq,\ M_j=U+q\mathcal P_{j-3}\) through \(M_7^0\). The single localized invariant direction \(u\) is at one reflected label \(\tau\). Use the same earliest-pivot projection and retained \(\beta,W\). As above the genuine origin remains unchanged, scalar moments through thirteen are preserved, and now \(W\) has zero moments through ten because \(q\in M_3=\operatorname{Ann}E_{10}\). Write \(H=\pi Nu\in W\mathcal P_1\) by the true grade-four band. The omitted component of \(vp\) is exactly \(\gamma p(\tau)u\), where \(\gamma=v_i/u_i\) at the actual omitted pivot. Thus the projected first two errors are \(-\gamma H,-\gamma\tau H\); the true cubic projects into \(\mathbb R W\).

Use the same two-moment causal repair \(H\ell\) as in the [affine-cubic closure](../dirk14-m3-affine-cubic-closure/README.md#2-exact-binding-to-the-sole-remaining-original-m_3-case): if \(\gamma\tau=0\), the retained origin alone suffices; otherwise take also the first proper weighted row at clock \(a\). The projected second scalar equation forces \(H=0\) strictly before that row, paying causality. Restoring the first two exact primitives gives the new cubic multiplier in \(W\mathcal P_1\), namely \(W\delta+\gamma\tau(a-\tau)H\) with \(\pi D_3=\delta W\). The scalar read \(j=3,4,5\) genuinely projects to \(W\mathcal P_{j-2}\) before correction; the omitted and repair contributions add only affine \(W\)-multiples. All four head reads \(qY^m\in M_{3+m},\ m=0,1,2,3\), advance into the genuine \(M_{4+m}\) with the last ending explicitly in terminal-zero \(M_7^0\); their projected bound is \(W\mathcal P_{m+1}\), unaltered by the same affine corrections. The retained scalar functional and the three head moments are precisely those checked above.

These pay every input of the standalone [signed affine-cubic bank impossibility](../dirk14-m3-affine-cubic-closure/README.md#1-standalone-signed-affine-cubic-repair), including the fourth marked head read \(m=3\), the third vanishing head moment, and the actual zero origin with nonzero scalar. That result permits arbitrary repeated clocks, arbitrary signs, and unweighted head rows. It applies verbatim to this repaired signed array, proving a contradiction for \(k=1\). We have not asserted that this projected array is a smaller order-fourteen RK method.

Together with the previous [zero-core complete count and rank dispatch](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-literal-rank-two-complete/README.md), all possible reverse cores are excluded. This closes precisely the original rank tuple in the theorem.

## Verification

This is a new exact rank and scope transfer of established signed-bank proofs. The shared verifier pins the width-twenty terminal ingress and normalization, one-escape compression, both lower-width causal repair endpoints, and the final core-free closure. No duplicate arithmetic script or new native Lean theorem is needed here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
