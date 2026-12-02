# Real DIRK14 \(M_5\) local overlap: the grade-nine escape at every head count

**Scoped addendum.** Retain the exact \((k,z_{\rm core})=(2,1)\) nonzero-pool, actual local-overlap survivor of the [literal mismatch packet](../dirk14-m5-two-reverse-one-forward-overlap-mismatch/README.md). This is the real width-19 order-14 \(C(2)\), literal-terminal-one full-\(E_{11}\) \(M_5\) chart. The ordinary head multiplier vanishes without assuming \(m=8\); therefore \(hw\) leaves the numerical pure band at all head counts. This removes the earlier need to assume exactly eight head clocks in this overlap argument. Neither the remaining overlap nor the whole width is excluded here.

## 1. The actual ordinary product and the true higher flags

Write \(h=\mu H\) for the literal forward mask at the proper fixed Lobatto root \(\tau\), \(\mu\ne0\). Its fourth head is \(v=(C-\tau)w\), by the previously paid localization. The actual \(bw\in M_6\) is \(u+qB(c)\), \(u\in U_r,\ \deg B\le2\). Here \(b\) and \(q\) are physical signed covectors, with coordinatewise products understood. Because \(bv\) is of the actual weighted grade four, \(bv\in M_4\subset U_r+\mathbb R q\). Comparing with \((C-\tau)(bw)\) gives
\[
                         q\big((c-\tau)B(c)-\lambda\big)\in U_r
\]
for one scalar \(\lambda\). By blockwise orthogonality of \(q\) to \(U_r\), the polynomial \((x-\tau)B(x)-\lambda\), of degree at most three, vanishes on at least five raw supported \(q\)-labels. It is a **polynomial identity**. Evaluating at \(\tau\) gives \(\lambda=0\), without any assumption that the numerical \(q\)-pool there is nonzero, then \(B=0\). Thus \(bw\in U_r\) in every overlap. Also \(bH\in M_3=\mathbb R d_{\rm ref}\).

If the outside-mask \(w\) at \(\tau\) were constant nonzero, the local ordinary \(bw\)-read and the zero ordinary mask reads on \(1,w\) would force its ordinary sum zero. Then \(b_{\rm pool}(\tau)=0\) even though all other ordinary support is fixed-grid clean: off \(\tau\), \(v=P_0(c)\) is one nonzero constant on each head class, so \(bw\in U_r\) kills each such class. This contradicts the paid positive standard Lobatto pool. The all-zero outside case was already excluded by the preceding packet. Thus \(w\) varies both on and outside \(H\), at the very same clock \(\tau\). Numerically the local trace of \(B_\infty=\operatorname{Ann}U_r\) is \(\operatorname{span}(1,H,w)\); \(Hw\) is not in this span by the two variation tests. The actual \(hw=\mu Hw\) has grade nine (not merely a numerical local product), and hence
\[
 E_9=B_9\oplus\mathbb R(hw),\qquad
 E_{10}=B_\infty\oplus\mathbb R(hw),
 \qquad B_9=E_8+C E_8 .
\]
Indeed \(\dim B_9=16,\dim E_9=17\) and \(B_9\subset B_\infty\); also \(B_\infty\subset E_{10}\) since \(d_{\rm ref}\in U_r\), and their dimensions are 17 and 18. No fully clock-invariant grade-nine model is asserted.

The local \(E_{10}\) trace at \(\tau\) is the direct sum of \((1,w)\) on \(H\) and \((1,w)\) on its complement. Each side has trace rank two. Some \(U_r\)-axis at \(\tau\) detects \(hw\), because it is outside \(B_\infty\) and supported there. If the local clock of \(d_{\rm ref}\) is \(\tau\), then this detecting axis and \(d_{\rm ref}\) are independent (the latter annihilates \(E_{10}\)), so the local \(U_r\)-dimension is two. The true \(B_\infty\) trace rank there is three, so there are exactly five physical rows at \(\tau\), split \(3+2\) between the two sides, and \(d_{\rm ref}\) annihilates \(1,w\) separately and is supported on the three-row side. Its third amplitude may repeat; the split counts physical rows. If the local clock of \(d_{\rm ref}\) differs from \(\tau\), exactly one invariant axis is at each of those two clocks; at \(\tau\) there are exactly four rows, split \(2+2\). In this latter case \(bH=0\) pointwise because \(bH\) is proportional to \(d_{\rm ref}\) yet has disjoint support.

## 2. An early actual chronology constraint

The first unmasked physical row \(i\) at numerical \(\tau\) cannot occur until **at least two distinct nonzero clocks other than \(\tau\)** have appeared. This conclusion counts physical rows; it is not obtained by sorting clock values.

Indeed all earlier \(\tau\) rows have \(h=\mu\). If no distinct nonzero clock has appeared, the true \(C(2)\) and cubic read forces \(h_i=\tau^3/6\ne0\), impossible for an outside-mask row. Suppose exactly one other nonzero clock \(a\ne\tau\) has appeared. Consider every preceding row of clock zero. The actual \(Ac,Ac^2\) values there are both zero (the row has \(h=0\)); the two Vandermonde equations at nonzero \(a,\tau\) give zero total tap to prior \(\tau\) rows. Hence \(Ah=v=0\) on those zero rows, without assuming \(P_0(0)=0\).

At any preceding row of clock \(a\), if \(v=0\) then its tap to the \(\tau\) rows sums to zero since \(Ah=v\) on that off-mask row. Its two actual primitives would force \(Ac^2=a\,Ac=a^3/2\), against \(Ac^2=a^3/3\). Thus all earlier \(a\)-rows have the same nonzero \(v=P_0(a)\). At \(i\), both \(h\) and \(v\) vanish, so \(Ah=0\) there. Also \(Av\in F_5=\mathbb R h+v\mathcal P_1\) vanishes there. The first read kills the total incoming tap to the earlier \(\tau\)-mask, the second kills the total tap to the \(a\)-rows because all earlier clock-zero rows have \(v=0\). No earlier outside-mask row at \(\tau\) is present. Thus the actual \(Ac,Ac^2\) at \(i\) use its diagonal alone and demand both \(\tau/2\) and \(\tau/3\), a contradiction. This proof uses only the original \(F_5\) and chronological primitive already paid in this branch.

## Replay

~~~sh
lean -j1 LocalEscape.lean
sha256sum -c SHA256SUMS
~~~

The module checks the scalar zero-multiplier substitution and the two-node ordinary tap identities. The exact grade-nine support and two-flag shape are mathematical. No new finite-root arithmetic or narrower general stage claim is made.
