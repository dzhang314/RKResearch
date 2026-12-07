# Exactly one of the first three nonzero clean abscissae is fixed

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, assume the quadratic stage defect is nonzero at more than one abscissa. **Exactly one** of the first three distinct nonzero clean abscissae is a fixed Lobatto abscissa. All three are mixed: they are the third, fourth and fifth dirty abscissae, respectively. Here we rule out the case that all three are nonfixed; the [preceding result](../erk12-late-surplus-one-adjoint-five-dirty-third-mixed-and-fixed-triple-exclusion/README.md) ruled out two or more fixed. This does not decide which of the three is fixed or change the unrestricted real ERK12 interval of 19–20.

## Two fixed-supported inputs and the first two fixed evaluations

Normalize the first nonzero clean abscissa to $1$, and write $1,t,v$ for the first three. Assume none is fixed. The five dirty labels, seven clean fixed labels and three clean nonfixed labels give fifteen distinct (label,status) pairs. This exhausts the [local dimension budget](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md): each feature through grade six is constant on each individual status. This remains true on a fixed label with an additional dirty status; its clean fixed evaluation of nonzero mass makes its clean stages individually truthful. There are no additional nonfixed clean labels.

Continue with the true inputs $\mathbf W,\mathbf S,\mathbf U=A\mathbf S,\mathbf T=(C-vI)\mathbf S$ of the [third mixed-stage proof](../erk12-late-surplus-one-adjoint-five-dirty-third-mixed-and-fixed-triple-exclusion/README.md), with corresponding scalar models $W,B,H=I_B,T=(X-v)B$. That result gives zero $U$ on the five first dirty representatives and on the first clean $0,1,t$. These values now extend to all their status repetitions. At every clean $v$,
\[
             U_v=\frac{v^2(v-1)^2(v-t)(t-1)}{2(2t-1)}.
\]
Also $W(v)=v(v-1)(v-t)P(v)\ne0$, since $v$ is a dirty abscissa and $v\ne0,1,t$. Introduce the genuine input $\mathbf G=\mathbf U-\eta\mathbf W$, where
\[
 \eta=\frac{U_v}{W(v)}
      =\frac{v(v-1)(t-1)}{2(2t-1)P(v)}\ne0,\qquad G=H-\eta W.
\]
Both $\mathbf G$ and $\mathbf T$ vanish on **every dirty stage** and all clean stages at $0,1,t,v$. On clean fixed stages their values equal their scalar models. All their nonzero support is therefore on positive clean fixed stages.

Let $Y,Z$ be the first occurrences of two different positive **clean fixed** labels in physical order, expressed in the normalized units. By applying $A$ to the two inputs at these genuine truthful stages we get
\[
 I_T(Y)=I_G(Y)=0,\qquad
 I_G(Z)T(Y)-I_T(Z)G(Y)=0.                                          \tag{1}
\]
The last equality does not divide by either input, and holds even with repeated clean stages at $Y$. Since all unscaled fixed positives are the five Lobatto interior nodes and the endpoint $1$, the ratio $Z/Y$ is among the thirty ordered ratios of different such nodes. Together with the previous polynomial condition $R(t,v)=0$, system (1) is inconsistent.

## Enumerating the first fixed-node possibilities over the rationals

Use $I_T(Y)=(Y-v)H(Y)-I_H(Y)$. We have $H(Y)\ne0$. Otherwise $I_H(Y)=0$, and then $I_G(Y)=0$, $\eta\ne0$ give $I_W(Y)=0$. The simultaneous equations $I_H=I_W=0$ force the quintic condition and rational value of $t$ in the [shared-fixed calculation](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md), which also checks $H(Y)\ne0$ at every algebraic root. Thus it is valid to reconstruct $v=N/D=Y-I_H(Y)/H(Y)$ with
\[
\begin{aligned}
 N&=Y[-24tY^2+45tY-20t+20Y^3-36Y^2+15Y],\\
 D&=-30tY^2+60tY-30t+24Y^3-45Y^2+20Y=120H(Y)/Y^2 .
\end{aligned}
\]
Write $k_0=2(2t-1)tP(v)$ and $k_1=tv(v-1)(t-1)$, so $k_1/k_0=\eta$ with $k_0\ne0$. After substituting $N/D$ for $v$, form the two polynomials in $t,Y$
\[
        D^2R(t,N/D),\qquad
        60D^2[k_0I_H(Y)-k_1I_W(Y)]_{v=N/D}/Y^3 .
\]
Only proven nonzero factors were cleared. Both have degree five in $t$, with respective $Y$ degrees eight and eleven. Their resultant in $t$ has degree 84 and the following rational irreducible factors, with multiplicities shown in parentheses:

* $Y$ (13) and $Y-1$ (2). Both contradict $Y\ne0,1$.
* $20Y^2-36Y+15$ (1). The linear subresultant forces $t=v=0$.
* $20Y^4-84Y^3+135Y^2-100Y+30$ (1) and $40Y^4-144Y^3+195Y^2-120Y+30$ (1). Neither has any real root, by exact Sturm counts.
* $24Y^4-120Y^3+225Y^2-180Y+50$ (4). The linear subresultant vanishes on this factor, so dividing by its leading coefficient would be wrong. The quadratic subresultant has nonzero leading coefficient and equals a scalar multiple of $(t-t_*)^2$, where $t_*=5+12Y^2-14Y-16Y^3/5$. This gives $D=0$, already excluded.
* $48Y^5-324Y^4+890Y^3-1245Y^2+880Y-250$ (2). The linear subresultant determines $t$ with $D\ne0$ but gives $v=Y$, impossible because $v$ was nonfixed.
* One irreducible degree-33 factor (1). It has three real roots. Each is only a **candidate** first fixed abscissa, not a tableau; the second fixed equation eliminates all of them at once.

All divisions used for the linear reconstructions are checked in the quotient fields. The resultant is used only as a necessary condition; no assertion is made that every enumerated factor is attained.

## The final test has no zero denominator and rejects every fixed-node pairing

The degree-33 factor has a simple image $Y=425645\pmod{10{,}000{,}019}$. Its degree is preserved at that prime. The linear subresultant has unit leading term there, giving $t=2086540$, and $D\ne0$ gives $v=4924820$. These three residues are distinct from each other and from $0,1$; $2t-1$ and $P(v)$ are units. The verifier recomputes $I_T(Y)=I_G(Y)=0$ in that residue field, before testing the other equation.

Choose the place of the irreducible degree-33 field sending $Y$ to the displayed simple root. On extending the place to the field containing the data of the three nodes, the fixed-node polynomial $132X^5-330X^4+300X^3-120X^2+20X-1$ splits into five distinct simple roots different from $0,1$. All distinct positive fixed-node pairs, including pairs with the endpoint, therefore reduce to the thirty ordered noncolliding pairs in this field. For each such pair, put $Z=Y$ times the associated ratio and evaluate the last cross product in (1). All **thirty** are nonzero. This is an algebraic contradiction for the whole irreducible factor, without having to reduce any unproved integral tableau entry. It completes the proof. The written argument and exact replay do not constitute a native Lean proof.
