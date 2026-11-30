# Real DIRK14 width 19, \(M_5\): one local forward cubic has no saturated fourth and a sharp overlap reduction

**Scoped result.** In the real ordinary order-14, width-19, \(C(2)\), literal-terminal-one full-\(E_{11}\) \(M_5\) chart, suppose \(z_{\rm core}=1,\ k=1\) or \(2\), with \(0\ne h\in U_f\). The case \(f_4=3\) is impossible. At \(f_4=2\) we distinguish actual mask/head overlap from a coincident numerical clock. Overlap requires \(f_5=3\) and a specific vanishing affine head factor; if there are at least nine head clocks, we rule it out unless the core clock is a proper fixed Lobatto root with an actual *outside-mask* head and a double terminal-head zero there. The disjoint-mask \(f_4=2\) branches and the residual overlap are not excluded here.

## 1. The literal mask and the affine fourth head

Use the [common true low bands and numerical closure](../dirk14-m5-reverse-core-zero-pools/README.md) before imposing zero pools. In particular
\[
 F_4\subset U_f+w\mathcal P_1,\quad F_5\subset U_f+w\mathcal P_2,\quad
 F_6=U_f+w\mathcal P_3,\quad F_7=U_f+w\mathcal P_4 .
\]
The \(m\) actual head labels number at least \(11-k-z_{\rm core}\ge8\). The terminal rule is \(e_s=G(c)+u_s+wS(c)\), \(G=xD\), \(\deg S\le4\). Both literal endpoints have \(h,w,U_f=0\).

The nonzero \(h\) lies at one clock \(\tau\), because \(U_f\) is one-dimensional and clock invariant. Its true localized square \(h^2\in F_6\) has no head component: a degree-at-most-three multiplier would vanish on the other at least seven head clocks. Thus \(h^2\) is proportional to \(h\). Over the reals \(h=\mu H\), where \(H\) is the literal indicator of the nonzero support of \(h\), \(\mu\ne0\). The first nonzero literal forward clock equals \(\tau\) by \(C(2)\) and its actual cubic, so \(\tau\ne0\). This is not the assertion that every row at \(\tau\) belongs to \(H\).

At the first distinct nonzero clock \(a\ne\tau\), the true degree-one and degree-two scalar primitive values are \(a^2/2,a^3/3\), since the actual cubic \(h\) vanishes there. Every earlier \(\tau\)-row has the same nonzero \(h=\tau^3/6\), since its actual prefix clocks are only 0 and \(\tau\). Subtract \(a\) times the first primitive from the second at the new row; its summed actual tap \(T\) to the earlier \(\tau\)-rows satisfies \(\tau(\tau-a)T=-a^3/6\). Hence \(Ah\) has a nonzero head and, after subtracting its \(U_f\) term, is \(v=wL(c)\) with \(0\ne L\in\mathcal P_1\).

For every \(f\in F_4\), \(hf\in F_7\) is localized and is in \(U_f\), by the same degree comparison (head degree at most four). This means \(f\) is constant on the actual mask. Also \(w\perp H\) on that block. If \(hw\not\equiv0\), then \(w\) takes at least two distinct values on the mask, so the \(v\)-identity forces \(L(\tau)=0\). In that case rescale to \(v=(C-\tau)w\). If \(f_5=4\), the saturated cap gives \(w\in F_5\) and \(hw\in F_8\). The terminal-zero \(F_8\) representation has no scalar part (its only scalar leak \(L_6+L_7\) is nonzero at the terminal) and head degree at most five. Localizing forces \(hw\in U_f\). It is orthogonal to \(U_f\) since \(h=\mu H\) and \(\sum_{i\in H} w_i=0\). Thus \(hw=0\). Consequently actual overlap is only at \(f_5=3\); the disjoint case still allows other rows at the same clock \(\tau\).

## 2. Saturated fourth \(f_4=3\)

The exact cap now gives \(w,Cw\in F_4\). Their genuine word grades are four here, not deduced by dividing a vector by its clock. The product \(hw\in F_7\) localizes to \(U_f\), so \(hw=0\) by orthogonality. Both true squares \(w^2,(Cw)^2\in F_8\) are zero at the endpoints and on the mask. In the canonical endpoint-zero band their \(U_f\) terms vanish by evaluating at the mask, and
\[
                     w^2=wP_5(c),\qquad (Cw)^2=w\widetilde P_5(c)
\]
with both multipliers of degree at most five. On all \(m\ge8\) exact head labels the degree-at-most-seven difference \(x^2P_5-\widetilde P_5\) vanishes, so it is an identity. Thus \(P_5=P\) has degree at most three, and \(w=P(c)\) on all active head rows, including any head outside the mask at numerical \(\tau\). The terminal equation \(G+SP=0\) holds at all \(m\) labels because \(U_f\) is zero there. Degree at most seven gives the polynomial identity, and coefficient bounds give \(\deg P=3,\ \deg S=4,\ P\mid G\).

The true grade-four contrast \(P(c)-w-P(\tau)H\) is zero on every nonclean row and equals \(P(c)\) on every clean row. Its supporting scalar labels lie in the fixed grid, at most five. It is excluded by the [cheap clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md), since \(4+5-1=8\). Thus no local \(f_4=3\) remains. This argument uses neither matching of lower reverse flags nor nonzero ordinary class masses before the clean gate.

## 3. A narrower true overlap residual when \(f_4=2\)

Now \(F_4=\mathbb Rh+\mathbb Rv\). At \(f_5=3\), \(F_5=\mathbb Rh+v\mathcal P_1\): \(v,Cv\) are genuinely independent modulo the mask because the nonzero affine \(L\) is active on at least seven distinct head clocks. At \(f_5=4\), the exact saturated cap applies instead. Suppose the mask overlaps an active head: \(hw\ne0\). Then \(f_5=3\) and \(v=(C-\tau)w\) after the declared normalization. Its genuine square is \(v^2=wP_5(c)+dH\) in terminal-zero \(F_8\). On the mask \(v=0\) and \(w\) varies, so \(P_5(\tau)=d=0\). The true terminal equation at the same mask likewise gives \(S(\tau)=0,\ u_s=-G(\tau)H\). These comparisons use two actual distinct amplitudes, not numeric pooling.

Write
\[
                   P_0=P_5/(x-\tau),\qquad S_0=S/(x-\tau).
\]
These are polynomial divisions after paid roots, with degrees at most four and three, respectively. On every off-pole head \(v=P_0(c)\), and \(G+S_0P_0=0\) there. If there are at least nine head labels then the at least eight off-pole zeros force the polynomial identity \(G+S_0P_0=0\), so \(\deg P_0=4,\ P_0\mid G\). This identity case may occur also at eight head labels; the nonzero residual remains separate.

The true grade-four contrast \(P_0(c)-v-P_0(\tau)H\) can differ from a clean-only array solely on nonterminal \(\tau\)-rows outside the mask with \(w\ne0\). If \(G(\tau)\ne0\), there are no nonterminal outside-mask rows at \(\tau\) by the literal terminal formula \(u_s=-G(\tau)H,\ S(\tau)=0\). If \(P_0(\tau)=0\), the contrast is zero on any such row anyway. If no outside-mask active head exists, the contrast is likewise clean. In each case it is excluded by the same cheap gate (now at most four scalar labels). The exceptional possibility \(\tau=1\) is harmless in the first case: the literal terminal is clean and separate.

Hence a surviving **identity-case** overlap must satisfy all of:
\[
 \tau\in D^{-1}(0),\quad P_0(\tau)\ne0,\quad
 S_0(\tau)=0,\quad u_s=0,\quad
 \text{there is a genuine outside-mask active head at }\tau.
\]
In particular \(S\) has at least a double zero at this proper knot. There is no pointwise vanishing of \(w\) at the other \(\tau\) rows. In the nonidentity case exactly eight head labels (seven off-pole) are necessary, and their vanishing is not equated to a polynomial identity. The result does not assume \(M_4=U_r\) in either continuation.

## Replay

~~~sh
python3 -B replay.py
lean -j1 LocalFourth.lean
sha256sum -c SHA256SUMS
~~~

The exact fixed replay is the byte-pinned cheap clean arithmetic. Lean checks the local amplitude comparison and cleared terminal identity; the physical grade and chronology arguments are mathematical. Nothing in this packet supplies an unrestricted width-19 exclusion.
