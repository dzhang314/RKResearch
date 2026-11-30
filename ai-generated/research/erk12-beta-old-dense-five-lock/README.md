# Distinct real seven-stage B6 heads cannot already have dense B5

Let a real strict seven-row explicit method have true ordinary order six, with its ordinary weight output interpreted as one more **physical** truthful stage at a nonzero scale \(e\). Assume the six original nonorigin clocks are pairwise distinct and nonzero. Then the resulting eight columns cannot supply every truthful order-five output clock. In fact the only possible **new** truthful through-five clock is exactly \(e/2\), and this clock is attainable. All output weights may be signed or zero; ordinary order six, not a simplifying assumption, is the premise.

## Universal midpoint reduction, even before distinctness

Normalize rooted profiles by
\[
 \Phi_\tau=\prod_{\sigma\text{ child of }\tau} U_\sigma,\qquad
 U_\sigma=|\sigma|A\Phi_\sigma .
\]
A truthful row at clock \(c\) through size \(m\) then reads \(\Phi_\tau\) as \(c^{|\tau|}/|\tau|\) for \(|\tau|\le m\). For each actual linear combination of through-five profiles zero on all eight source columns, let \(P(X)=\sum_\tau z_\tau X^{|\tau|}/|\tau|\) be its nominal primitive. The origin gives \(P(0)=P'(0)=0\), the old output and honest new endpoint give \(P(e)=P'(e)=0\). Since adding a leaf at the root yields the actual combination \(C\Phi\), which is zero on the original seven rows, ordinary order six gives \(\int_0^e X P'(X)\,dX=0\). Integration by parts gives \(\int_0^eP=0\). At degree at most five these constraints force
\[
 P \in \mathbb R\, X^2(X-e)^2(X-e/2).
\]
If this image is zero, all polynomial through-five targets are achievable by the actual eight columns, which we call dense B5. Otherwise elementary linear duality shows that a truthful clock is possible **if and only if** the displayed polynomial vanishes there. This isolates the only route to a new nonmidpoint source.

## Residual rank and a small width-four lemma

In the rest normalize \(e=1\) by scale change. For dense B5, the map taking each original \(\Phi_\tau\) to \(X^{|\tau|-1}\) is well-defined and surjects onto \(P_{\le4}\). Therefore its kernel, including the through-five stage defect span
\[
 \mathcal D=\operatorname{span}\{\Phi_\tau-C^{|\tau|-1}:|\tau|\le5\},
\]
has dimension at most \(8-5=3\). These defects vanish at origin and the appended honest stage. In particular writing \(\delta_2=2AC-C^2\), the actual tree list contains \(\delta_2,C\delta_2,C^2\delta_2,\delta_2^2\) and all through-three and through-four stage defects, together with \(C\) times the through-three stage defects. For example the squared defect is the two-size-two-child profile minus its pure term and minus \(2C^2\delta_2\). True ordinary order six pays \(bC^j\delta_2=0\) for \(j\le3\) and \(bC^j\delta_3=0\) for \(j\le2\) for each actual size-three stage defect.

At least three nonzero distinct clock labels must have nonzero scalar output weight: otherwise \(X\prod(X-c_i)^2\), over at most two such labels, is a nonnegative nonzero polynomial of degree at most five, zero on the active quadrature. There cannot be three **through-four truthful** nonzero live stages. The order-four chain shows such stages would all have indices at least 5, hence would include rows 5 and 6 at distinct nonzero clocks. Row 5 would be an ordinary width-four order-four output and its appended genuine truthful physical endpoint. A second truthful clock at row 6 would force dense B4 on these first five columns: the true left-null nominal primitive has degree at most four and is divisible by \(X^2(X-c_5)^2\), so a distinct nonzero root makes it zero.

But any ordinary strict 4/4 bank plus its faithful endpoint cannot have dense B4. Its through-four residual rank would be at most one. Its second stage \(a\ne0\) has \(\delta_2=-a^2\), and \(C\delta_2\) belongs to the same one-dimensional span. Thus every nonzero defect is supported at the clock \(a\). If its third clock is neither \(0\) nor \(a\), the true size-three chain defect there is nonzero, a contradiction. If the third clock is 0, \(\delta_2=0\) there makes its row duplicate origin. If the third clock is \(a\), the size-three chain defect at both second and third stages is \(-a^3\), so the two \(\delta_2\) values must be equal \(-a^2\); the third row then duplicates the second. A duplicate row (or an initially zero second stage) removes a causal stage and cannot have a nonzero order-four chain. This proves the lemma.

## Quadratic defect supports of sizes three to six

Let \(S\) be the number of nonzero original nonorigin entries of \(\delta_2\), with the second stage always present. If \(S\ge3\), the distinct label vectors \(\delta_2,C\delta_2,C^2\delta_2\) already exhaust \(\mathcal D\). All other size-at-most-four stage defects therefore vanish outside its support. If \(S=3,4\), the four actual \(bC^j\delta_2=0\) moments force all these signed output entries zero. Size four leaves at most two nonzero live truthful clocks, impossible by scalar positivity; size three leaves exactly three would-be live truthful through-four clocks, impossible by the preceding lemma.

Also \(\delta_2^2 \in \delta_2P_{\le2}(C)\), hence \(\delta_2=G(C)\) on its support, \(\deg G\le2\). For \(S=6\) the true moments \(j=1,2,3\) give \(\int_0^1 X^jG=0\) since the origin is irrelevant. Thus \(\int_0^1 XG^2=0\), impossible. For \(S=5\) let \(u\ne0\) be the unique nonorigin honest clock. Those same moments read
\[
 \int_0^1 XG(X)P(X)\,dX=b_u u G(u)P(u)\qquad(\deg P\le2).
\]
Positivity makes the coefficient on the right nonzero. Hence \(G\) is a nonzero multiple of the degree-two reproducing kernel \(K_2(u,X)\) for \(X\,dX\). At the actual honest stage \(u\), the input \(C\delta_2\) must read zero by its genuine B4. On all available preceding columns this is literally \(CG(C)\) (the origin vanishes, and the \(u\) stage cannot use itself). Its true B4 therefore gives \(\int_0^u XG(X)\,dX=0\). But exactly
\[
 \int_0^u XK_2(u,X)\,dX =
 u^2\left(150(u^2-7u/5+9/20)^2
          +6(u-11/12)^2+7/12\right)>0
\]
for every real \(u\ne0\), even outside the usual unit interval. This removes the only remaining large support.

## Exactly two quadratic defect sites

These two coordinates already span the clock multiples of \(\delta_2\). After projection off them, residual dimension is at most one. Any nonzero size-three defect projected there, together with its \(C\) multiple, must be supported at one more distinct label. Then all size-four residuals are supported at the same at most three rough labels. The quadratic moment forces the two output masses there zero and the size-three moment kills the third. The remaining three live nonzero labels would all be through-four truthful, impossible.

Otherwise every site outside the two rough labels is truthful through size three. The third stage has a nonzero size-three chain defect, so the rough labels are precisely raw stages 2 and 3. Let those clocks be \(a,x\), and their next two later clocks \(y,z\); write \(\delta=\delta_2(3)\ne0\), \(h=U_2(3)\). For all raw \(i\ge4\), equality of the two true size-three states gives \(A_{i2}=A_{i3}\delta/a^2\). Put \(\lambda=x+\delta/a\). The first two triangular moment reads on these rows become
\[
 \lambda A_{i3}+\sum_{j\ge4}A_{ij}c_j=c_i^2/2,\qquad
 h A_{i3}+\sum_{j\ge4}A_{ij}c_j^2=c_i^3/3.
\]
At row 4, \(A_{43},\lambda,h\) are nonzero and \(h/\lambda=2y/3\). The true size-four difference \(A(C\delta_2)\) is \(\delta(x-a)A_{i3}\) outside the rough coordinates, so it spans the single remaining defect dimension. The size-four chain defect must be proportional to \(A_{i3}\), with multiplier \(-y^4/A_{43}=-2y^2\lambda\). At row 5, with \(H=\lambda A_{53}\), \(J=A_{54}\), the three required equalities become
\[
 H+yJ=z^2/2,\quad (2y/3)H+y^2J=z^3/3,\quad
 4y^3J-z^4+2y^2H=0.
\]
The first two give the last residual \(-z^2(z-y)^2\ne0\), contradiction.

## Only the second stage is quadratically rough

Let \(a=c_2,x=c_3,y=c_4,z=c_5\). After suppressing row 2, regular residual rank is at most two. Let \(v,w\) be the size-three chain and bush defect vectors on raw 3–7. We have \(v_3=-x^3\ne0\). If \(v\) has support two, \(v,Cv\) give two coordinate axes, all grade-four defects vanish on the other three, and the two masses on \(v\) are zero. If \(v\) has support one but \(w\) has support off it, adding \(w,Cw\) similarly permits only one additional supported coordinate and kills its ordinary mass. Both lead to the impossible three truthful live sites.

Suppose \(v,w\) are both supported only at row 3. Their difference \(3a^2A_{\cdot,2}\) vanishes outside row 3, so later rows ignore column 2. Honesty through size three at row 4 gives \(A_{43}=y^2/(2x)\) and \(y=3x/2\). The true size-four defect difference \(4A(w-v)\) outside row 3 is a nonzero multiple of \(A_{i3}\), by the actual stage-3 difference from its rough second-stage tap. Thus the chain4 defect on later rows is proportional to \(A_{i3}\), with multiplier \(-y^4/A_{43}=-2xy^2\). Row 5 then has equations
\[
 xH+yJ=z^2/2,\quad x^2H+y^2J=z^3/3,\quad
 4y^3J-z^4+2xy^2 H=0.
\]
Under \(y=3x/2\) elimination gives \(-z^2(3x-2z)^2/4\ne0\).

Finally if \(v\) has support at least three, \(v,Cv,C^2v\) are independent, so \(w,Cw\in vP_{\le1}(C)\) implies \(w\) proportional to \(v\). Their actual difference gives \(A_{i2}=-v_i/(2ax)\) on raw 3–7. Write \(A'\) for the remaining strictly triangular regular submatrix. The chain/bush size-four difference gives \(A'v\in vP_{\le1}(C)\); it vanishes at row 3, so \(A'v=\lambda(C-x)v\). Subtracting this from the true chain-four defect also gives \(4A'C^3-C^4\in vP_{\le1}(C)\). At row 4 the first two clock reads give \(v_4=y^2(2y-3x)\) and \(A_{43}=y^2(y-x)/x^2\). If \(v_4=0\), \(A'v(4)\ne0\), already impossible. Therefore \(\lambda=-x/(2y-3x)\).

At row 5, let \(V=v_5,H=A_{53},J=A_{54}\). The first two true clock reads give
\[
 xH+yJ=z^2/2+V/(2x),\qquad
 x^2H+y^2J=(z^3+V)/3.
\]
The separated actual low defect tests require \(-Hx^3+Jv_4=-x(z-x)V/(2y-3x)\) and
\[
 4(Hx^3+Jy^3)-z^4=
 V\left[x+\frac{z-x}{y-x}
        \left(\frac{4x(y-x)-y^2}{2y-3x}-x\right)\right].
\]
After the first two clock equations eliminate \(H,J\), these are two affine equations in \(V\). Their cross determinant (coefficient of \(V\) from the first times the second, minus the corresponding reverse product) is \(xz^2(x-z)(y-z)^2/(2y-3x)\ne0\). Thus no \(V\) works, with no division by a possible last affine coefficient.

All six nonzero defect support sizes have now been eliminated under the raw distinctness and nonzero-clock hypotheses. The only remaining possible old-head escape from the universal midpoint relation is a repeated or zero original nonorigin clock, or a genuinely different low bank.

## Replay

    python3 -B check.py
    sha256sum -c MANIFEST.sha256

The checker reproduces all local symbolic factors and the positive kernel; the manuscript proves why the case split exhausts arbitrary signed/dead real weights. This is not a general ERK12 lower bound.
