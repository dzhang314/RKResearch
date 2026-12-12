# A nonconstant intercepted terminal multiplier is incompatible with nonzero cubic coupling

**Theorem.** In the real nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=0,\ \lambda\mu\ne0\), the terminal multiplier \(N_1\) cannot be nonconstant affine with \(N_1(0)\ne0\). Both shared and unshared roots are excluded by the same degree-five subtraction. No sixth- or later-stage status or matched chronology is imposed. The constant and radial nonzero multipliers are not excluded here. The unrestricted real ERK12 interval remains **19–20**.

## 1. Interpolate the actual raw maximum-degree profile

By the [ordinary-silent census](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-ordinary-zero-marker-exit/README.md#1-the-original-nine-position-zero-weight-plane), \(d=d_2e_2\) and there are eight distinct raw nonzero-\(v\) sites. Their labels form the monic hull \(H_8\), with \(v=R_3(c)\) there. The row \(h\odot v\) is supported on these sites, with a nonzero scalar times the barycentric weights \(1/H_8'(c_i)\). Since both \(w\) and \(Cw\) lie in \(E_6\), this row annihilates them. Interpolate the raw \(w\) values by a polynomial of degree at most seven. The barycentric pairing extracts its coefficient in degree seven, so that coefficient is zero. The second pairing extracts the degree-six coefficient of the interpolant in exactly the same way, by multiplication by \(X\). Thus there is an actual scalar polynomial \(W_5\) of degree at most five with \(w_i=W_5(c_i)\) on all eight raw sites.

Put \(F(X)=X D_5(X)\). The true marker
\[
 F(c)-e_{19}=a d+v M_3(c)+w N_1(c)
\]
holds at these raw sites with both \(d,e_{19}\) zero. Because both sides have degree at most six and the eight labels are distinct, it implies the exact **polynomial** identity
\[
                         F=R_3 M_3+W_5 N_1 .
\]
Let \(\eta\ne0\) be the real root of \(N_1\) and divide \(M_3=N_1 P_2+m\), where \(\deg P_2\le2\), \(m=M_3(\eta)\). The actual stage column
\[
              u=w-W_5(c)-(R_3(c)-v)P_2(c)
\]
is of grade at most five. It is zero on every raw site, including any raw site at \(\eta\). The two exact marker identities subtract to
\[
                     N_1(c)u=m(R_3(c)-v)-e_{19}-a d .
\]

The [nonzero-marker geometry](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#3-the-original-origin-depending-on-the-intercept) applies at either value of the coupling: at an intercepted marker the origin is literal only, \(R_3(0)=0\), and the eight other living nonendpoint sites have distinct labels and individual nonzero \(Bw\). On each of them, \(v=0\) and the true \(h\)-row identity reads
\[
                   h_i R_3(c_i)=-(\lambda/\mu)(Bw)_i .
\]
Consequently both \(h_i\) and \(R_3(c_i)\) are nonzero there. Also \(h_2=h_{19}=0\), while \(u_1=0\) follows from the subtracted equation, \(R_3(0)=0\) and \(N_1(0)\ne0\).

## 2. The unshared root yields a nonzero pairing

If \(F(\eta)\ne0\), the polynomial identity gives \(R_3(\eta)m=F(\eta)\), so \(m\ne0\). No nonendpoint living site occurs at \(\eta\) by the true marker. At all eight such sites the subtracted identity gives \(u_i=mR_3(c_i)/N_1(c_i)\). No other site contributes to \(h u\), as above. But on writing \(N_1(X)=\nu(X-\eta)\) with \(\nu\ne0\), the [exact Cauchy row of \(Bw\)](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#1-earn-the-eight-living-labels-before-pooling) gives
\[
 h u=-(\lambda/\mu)m
            \sum_{\text{eight living }i}\frac{(Bw)_i}{N_1(c_i)}
     =\frac{\lambda m}{\mu\nu}\frac{\delta}{L_8(\eta)}
     \ne0,
\]
where \(\delta\ne0\). The sum never divides at a zero marker (even if a raw position or the literal terminal lies at \(\eta\)). This contradicts the genuine grade-five space being annihilated by \(h\).

## 3. The shared root forces the literal terminal below its minimum grade

If \(F(\eta)=0\), then \(\eta\ne0\) is an interior fixed root. The original nonzero-marker pole identity earns a living site at every such shared root; there is exactly one at \(\eta\) by distinctness. At this site \(R_3(\eta)\ne0\), hence the polynomial identity forces \(m=0\). The subtracted equation now shows that \(u\) is supported only at literal2, the unique living \(\eta\)-site and literal19. Subtract its second component using \(d/d_2\); this preserves grade at most five. The outcome belongs to \(E_5\subseteq\ker h\), and \(h\) is zero at literal19 but nonzero at the \(\eta\)-site, so its \(\eta\)-component is zero. Its literal19 component is \(-1/N_1(1)\ne0\), since \(\eta\) is interior. It follows that \(e_{19}\in E_5\). This is impossible: the [exact literal terminal scalar model](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) has degree exactly six, and there is no nonzero scalar alias through grade six that could change it to degree five.

This exhausts the real root of a nonconstant intercepted \(N_1\). The replay checks the exact subtraction as a polynomial identity; the exclusion itself is the two arguments above.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
