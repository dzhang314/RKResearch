# A single adjoint head requires a genuine seventh-grade advance in the late-surplus chart

**Theorem.** For a real strictly explicit nineteen-stage ordinary order-twelve tableau in the aligned full-spread (5,7) late-surplus chart, let $E_g,F_g,L_g$ be the actual numerical, pure and adjoint spaces of grade $g$ (rooted order minus one), $W=L_5=\operatorname{Ann}E_6$, and $K$ its maximal clock-invariant subspace. Suppose $\dim(W+WC)=6$ and $\dim(W/K)=1$. Then $KA\not\subset W$. In particular the numerical seventh rank must be 16, not 15, the pure seventh rank is 10, and
\[
 E_7=E_6+CE_6+AE_6,\qquad L_4=\operatorname{Ann}E_7=\{k\in K:kA\in W\}.
\]
No neutrality or hypothesis on the number of active second-adjoint labels is needed. This excludes a rank geometry in the remaining single-adjoint late-surplus chart, not every nineteen-stage tableau. The unrestricted interval remains 19–20.

## A numerical one-head contradiction independent of the actual fourth adjoint rank

Suppose $KA\subset W$. The proof of the [protected one-head constant-tail theorem](../erk12-nineteen-single-adjoint-constant-tail/README.md) can now be applied, with its only fourth-rank use replaced by this numerical inclusion. For clarity, the full relevant argument is as follows.

Write $Y=I-C$, $W=K+\mathbb R s$, and $\mathcal H=K^\perp$. The latter space is clock-invariant and contains the constant, hence every scalar clock polynomial. Retain the physical prefix-rank increments of $\mathcal H$. Let $\pi$ be restriction to those coordinates and $\iota$ the inverse fill onto $\mathcal H$. Any discarded coordinate is a linear combination of earlier retained ones, and clock invariance lets this interpolation be chosen within its own numerical clock fibre. Consequently $\iota$ commutes with the clock, sends the retained constant to the actual constant, and the comparison matrix $\bar A=\pi A\iota$ is strictly lower triangular. Indeed every filled strict predecessor only uses earlier retained reads. Let $\bar b=b\iota$, identified also by zero extension on the omitted coordinates when comparing original rows. It differs from $b$ by a row of $K$ and retains all scalar moments through degree eleven.

For every polynomial $P$ of degree at most four the true ordinary Fubini defect is
\[
 b P(Y)A-b(I_P)(Y)\in W,\qquad I_P(X)=\int_0^X P(t)\,dt .
\]
Clock invariance of $K$ puts the marked correction $(\bar b-b)P(Y)$ in $K$. Its advance lies in $W$ by the assumed inclusion $KA\subset W$, and its primitive correction is in $K$. Passing to the actual retained comparison therefore makes every defect
\[
            \bar bP(Y)\bar A-\bar b(I_P)(Y)
\]
a constant multiple of the same retained row $s\iota$. This does not assert a full-order shortened tableau, nor transport any unproved higher-grade feature.

There are at least two distinct nonzero reflected clocks among the nonzero retained ordinary weights. Otherwise the true scalar quadrature of $X$ (if none) or $X(X-u)^2$ (if only one, $u$) is zero despite its strictly positive integral on $[0,1]$. Let $i$ be the last retained physical index with nonzero score at a nonzero clock $u$, and $j<i$ the last index with a nonzero score at a different nonzero clock $v$. Put $P=X(X-u)$ and $Q=XP$. At both $i,j$ the strict marked advances of $P,Q$ are zero: every later nonzero score has reflected clock zero or $u$. At $i$ the defect of $P$ reads $-\bar b_iI_P(u)\ne0$, since $I_P(u)=-u^3/6$. Thus the common one-dimensional defect row is nonzero there. The defect of $Q-(u/2)P$ vanishes at $i$, because $I_Q(u)=-(u^4)/12=(u/2)I_P(u)$, so it must vanish identically. At $j$ this would force
\[
           I_Q(v)-(u/2)I_P(v)=v^2(v-u)^2/4=0,
\]
contradicting $u,v\ne0$ and $u\ne v$. Therefore the actual numerical inclusion $KA\subset W$ cannot hold.

## Consequences for the late seventh rank and actual kernel

The [late-surplus rank ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md) gives $\dim(E_6+CE_6)=15$, $\dim E_7\le16$, and
\[
 \operatorname{Ann}(E_6+CE_6)=\{r\in W:rC\in W\}=K
\]
for this single-length head, since the invariant $K$ already has the exact dimension four. Also $AE_6\subset E_7$ by the genuine rooted extension. If all these advances were in $E_6+CE_6=K^\perp$, they would force $KA\subset\operatorname{Ann}E_6=W$, just excluded. Thus a genuine seventh-grade advance leaves this clock spread. The exact rank cap then gives $\dim E_7=16$ and $E_7=(E_6+CE_6)+AE_6$. As the actual $L_4$ kills $E_7$ and has dimension three, it equals the numerical annihilator and hence the displayed kernel. The alias ledger yields $f_7=10$.

One useful special consequence in the four-active-second-adjoint case is worth recording. There $K=h\mathcal P_3(C)$ and $L_4=h\mathcal P_2(C)$, where $h$ is the genuine second adjoint supported at four distinct numerical clocks. Each nonzero localization $h^a$ to one of those clocks is outside $L_4$: a nonzero polynomial of degree at most two cannot vanish at the other three distinct labels. Consequently **each** localized row $h^a A$ is outside $W$. If $p\in E_7\setminus(E_6+CE_6)$, then all four numbers $h^a p$ are nonzero; they satisfy the three marked equations of degrees 0,1,2 from $L_4$, hence are proportional to the four-point barycentric coefficients. This is an actual new seventh-profile difference across every active localized row, not merely a count of distinct clocks.

The checker verifies the scalar tail identity and local four-point rank statement. The proof is written exact mathematics, not a native Lean certificate.
