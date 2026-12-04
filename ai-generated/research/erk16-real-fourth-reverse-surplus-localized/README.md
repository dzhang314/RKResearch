# A fourth-grade reverse surplus localizes at the third distinct seed clock

Take a real original strictly explicit order-16 tableau at width 26, \(f_8=10\), zero first reverse seed and \(\dim L_6=7\), with \(n\ge6\) distinct numerical labels on the physical support of the actual quadratic reverse seed. Suppose the first surplus is at grade four, so \(\dim L_j=j\) through \(j=3\), and \(\dim L_j=j+1\) for \(j=4,5,6\). Then its entire extra reverse direction is localized at one nonzero reflected clock \(\xi\). This clock is already a genuine quadratic seed clock. There is a literal chronological event at \(\xi\) when exactly the first three distinct seed clocks have appeared in reverse physical order. At this event either two physical seed copies at \(\xi\) first acquire different normalized weights, or a true nonunit-weighted offseed site occurs. No claim excludes the whole fourth-grade surplus.

As usual \(N=A^{\mathsf T},\ Y=\operatorname{diag}(\mathbf y)\) with \(y_i=1-c_i\), and \(\mathbf d=2N(Y\mathbf b)-Y^2\mathbf b\). The actual marks \(D_j=\mathbf d\,\mathbb R[X]_{\le j-1}(\mathbf y)\) equal \(L_j\) through three. Thus \(ND_1\subset D_2,\ ND_2\subset D_3\), and the actual reverse discrepancies with input \(Y^{m+1}\mathbf b\) have polynomial normalized partners through \(m=2\), as in the [low-grade reverse argument](../erk16-real-reverse-surplus-by-grade-four/README.md). Let
\[
                           \mathbf g\coloneqq N(Y^2\mathbf d)\in L_4.
\]

## 1. The required physical event

If there is a genuinely weighted offseed site (\(d_j=0,\ y_jb_j\ne0\)), stop the reverse chronology just before the first such site \(j\); otherwise use the whole seed order. On the resulting seed segment put \(w_i=y_i b_i/d_i\) as in the cited reverse proof. Its first reflected clock \(a\) is nonzero and has \(w=-1/a\) by strictness at the last original nonzero \(Y\mathbf b\) row. Rescale the values by \(-a\) during the Newton calculation. The normalized partners \(R_0,R_1,R_2\) are exact on the segment because every possible later original offseed input of \(Y^{m+1}\mathbf b\) there is zero. The first differing normalized-weight duplicate cannot occur with only one or two distinct clocks: the first-difference interpolation gives a polynomial of degree at most one on all predecessor seed coordinates, and \(ND_2\subset D_3\) makes its two normalized advances equal at a repeated clock. Unit duplicates already have weight zero.

If there are four distinct seed clocks in this segment and no differing repeat before the fourth distinct clock, the proof of the two Newton modes applies unchanged. The only grade-four operation in that calculation is \(T\psi_2\) on the first four different reads; it can be interpolated on these four alone, and its first three values are zero by strictness. Thus its interpolant is a multiple of \(\psi_3\), even though \(T\psi_2\) is not globally polynomial. The polynomial \(TX\) does have degree at most two globally by \(ND_2\subset D_3\). The true \(R_1\) or \(R_2\) identity therefore propagates either mode to the end of the segment. If there is no \(j\), the ordinary second or third moment contradicts the signed first moment as before. If there is \(j\), the true offseed second or third input discrepancy contradicts \(N(Y\mathbf d)_j=0\), exactly as in the [latest offseed argument](../erk16-real-minimal-reverse-rank-six-excluded/README.md#1-work-to-the-first-genuinely-weighted-offseed-coordinate).

Hence there is either a first differing repeated seed before the fourth distinct seed clock, or a latest offseed stop with at most three preceding distinct seed clocks in reverse and no differing repeat so far. In the second case there cannot be only one or two distinct seed clocks: interpolate the normalized input through degree one and use \(ND_2\subset D_3\) at the offseed stop to contradict \(N(Y\mathbf b)_j=y_j^2 b_j/2\ne0\). In the first case the earlier duplicate argument also excludes one or two. Thus in both cases there are **exactly three** distinct predecessor seed clocks, say \(x_1=a,x_2=z,x_3=u\), and the event has some nonzero reflected clock \(x\). All involved input rows agree with their first copy sufficiently early to interpolate on these three original clocks.

## 2. Three original normalized reads force \(x=u\)

Use \(L_j(m),\alpha_j,\tau_j\) for the Newton calculation as in the support argument. In particular \(\alpha_0=1\). At the physical event, the degree-zero or degree-one part of an interpolated seed input contributes no normalized difference (for a duplicate) or zero literal offseed read. Its quadratic coefficient contributes respectively the difference of the two normalized \(\mathbf g/\mathbf d\) reads, or the actual \(g_j\). In the repeated case, subtract the two true primitive partners at the equal clock; in the offseed case, evaluate the true primitive partner on that original offseed axis. Thus in both cases
\[
 A_2\coloneqq L_2(0)\ne0,\qquad
 B_2\coloneqq L_2(1)=\tfrac23 x A_2,\qquad
 M_2\coloneqq L_2(2)=\tfrac12 x^2 A_2.
\tag{1}
\]
Indeed their actual right-hand sides are a common nonzero scalar times \(x^{m+1}/(m+2)\), or times \(x^{m+2}/(m+2)\) at an offseed site. The same \(\mathbf g\)-difference or read is nonzero in the two cases.

Put \(h_1=\alpha_1\) and \(\ell=1+z h_1=L_1(1)\). Elementary Newton multiplication gives \(B_2=h_1+u A_2\) and \(M_2=\ell+uB_2\). The original \(j=1,m=0,1\) Newton relations, on the first three distinct physical reads, give
\[
                       B_2=2\tau_1 h_1,\qquad
                       (3\tau_1-1)\ell=uB_2.
\]
Since \(B_2\ne0\), \(h_1\ne0\). Substituting (1) into these equations and multiplying by the nonzero \(h_1\) gives
\[
          (x/3+u)(x/2-2u/3)-(2u/3)(2x/3-u)
                            =x(x-u)/6=0 .
\]
Thus \(x=u=\xi\ne0\). Moreover \(\tau_1=-1\), \(h_1=2/(\xi-2z)\), and the actual leading coefficient \(\tau_0\) of \(T1\) is \(\xi/[2(\xi-2z)]\ne0\). None of these divisions use an individual matrix entry or an artificially merged tableau.

## 3. The actual extra is a localized signed row

The genuine event witnesses \(\mathbf g\notin D_5\), since any \(D_5\) row is seed-supported and uniform after normalization at equal labels. The two actual rows \(\mathbf g,Y\mathbf g\) lie in \(L_5\), and \(D_5\) has rank five in the rank-six \(L_5\). Consequently \((Y-\eta I)\mathbf g=\mathbf d P_4(\mathbf y)\) for some numerical \(\eta\) and polynomial \(\deg P_4\le4\). At the event the original offseed read or actual normalized discrepancy is nonzero, so necessarily \(\eta=x=\xi\). There is at least one physical seed at that clock (it was the third distinct), hence \(P_4(\xi)=0\). In particular
\[
 \mathbf h\coloneqq \mathbf g-\mathbf d\,\bigl(P_4/(X-\xi)\bigr)(\mathbf y),
 \qquad (Y-\xi I)\mathbf h=0,\qquad
                         L_j=D_j+\mathbb R\mathbf h\quad(4\le j\le6).
\]
The last equality uses the real ranks and \(n\ge6\), and the sum is direct: \(\mathbf h\) retains the nonzero event difference or offseed read. This \(\mathbf h\) is in the actual \(L_4\), thus in \(E_{10}^\perp\); in particular it has total sum zero. The proof does not require \(\mathbf h\) to be supported entirely offseed, and allows arbitrary multiplicities at \(\xi\).

There is also a useful exact formula for the coefficient of \(\mathbf h\) in \(N(\mathbf d P(\mathbf y))\) for every \(\deg P\le4\). It is the degree-two coefficient of the polynomial of degree at most two interpolating \(P\) at the three genuine suffix clocks \(a,z,\xi\). Indeed \(N(\mathbf d P(\mathbf y))\in L_{\deg P+2}\subseteq L_6\). At the original event, its actual predecessor input equals that of the interpolating polynomial. The offseed read or difference of normalized equal-clock copies annihilates every \(D_j\) row, and is nonzero on \(\mathbf h\). The contributions from the constant and linear coefficients of the interpolant similarly lie in \(D_3\); its quadratic contribution is \(\mathbf g\) whose event read equals that of \(\mathbf h\). In particular the actual \(N\)-images of \(\mathbf d H(\mathbf y)\) and \(\mathbf d\,(XH)(\mathbf y)\), where \(H(X)=(X-a)(X-z)(X-\xi)\), lie in \(D_5,D_6\) respectively. Strictness makes their normalized polynomials vanish at the first occurrences of all three clocks, so those actual outputs are multiples of \(\mathbf d H(\mathbf y)\) by polynomials of degree at most one and two, respectively.

## 4. Consequences at six, seven and eight labels

In this localized chart the actual invariant subspace \(U_n=D_n+\mathbb R\mathbf h\subseteq L_n\) has rank \(n+1\) and annihilates the constant. The original clock-block detector and [paid outgoing gain](../erk16-width25-eighth-nine-backward-census/README.md#3-zero-first-seed-and-dim-l_67) give
\(\dim L_{n+1}\ge n+1+\lfloor(n+2)/2\rfloor\) for \(n=6,7,8\): the true transpose row and primitives of input degree at most \(2\lfloor(n+2)/2\rfloor-1\le n+1\) lie in the actual target, and the ordinary reflected rule supplies at least seven nonzero clock blocks. Every actual \(L_{n+1}\) row is zero at the literal terminal; the [paid endpoint theorem](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean) excludes its axis from \(E_7\) and hence from \(E_{13-n}\). Thus the actual upper rank is \(26-1-\dim E_{13-n}=11+n-f_{13-n}\). At \(n=6\), this would require \(f_7\le6\), contrary to the real pure floor \(f_5\ge5\) and its strict two steps. So the localized \(\tau=4,\ n=6\) case is **excluded**. At \(n=7\) it forces \(f_6=6,f_5=5\); at \(n=8\) it forces \(f_5=5\).

This is solely a normal form with the stated six-label exclusion for the original \(\tau=4,\ n\ge6\) chart. It leaves \(\tau=2,3\), the low-label \(\tau=4\) shapes, and the stage-count interval unchanged.
