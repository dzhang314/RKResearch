# The live four-head late adjoint excludes all five-head noncore quadratic cases

**Theorem.** No real strict nineteen-stage ordinary ERK12 tableau with alignment, actual full-spread \((f_5,f_6)=(5,7)\), late fifth-adjoint single escape, and \((r,q)=(5,4)\) can satisfy both \(h\notin K\) and \(d=Ac-c^2/2\notin U\). This excludes every ordinary coupling in the live-many-clock, noncore quadratic chart, not merely neutrality. The solitary \(d\in U\) and one-clock \(h\in K\) alternatives are separate. The unrestricted real ERK12 interval remains 19–20.

The key is a degree-three polynomial with four genuine distinct reverse measurement roots. No old fourth-adjoint rank-four assumption is used.

## 1. The actual scalar quadratic

Use the [late-surplus forward heads](../erk12-nineteen-late-surplus-forward-heads/README.md) and [forced seventh](../erk12-nineteen-late-surplus-four-adjoint-forced-seventh/README.md) theorems. Here grades are rooted size minus one, \(C=\operatorname{diag}(c),Y=I-C,\beta=bY,h=2\beta A-\beta Y,\ B=\operatorname{diag}(b)\). In the live \(q=4\) alternative
\[
 \begin{gathered}
 W=\operatorname{Ann}E_6=K+h\mathcal P_3(C),\quad \dim K=1,\quad
 \operatorname{Ann}E_7=h\mathcal P_2(C),\quad
 \operatorname{Ann}E_9=\mathbb Rh,\\
 F_6=U+w\mathcal P_4(C),\quad\dim U=2,\quad
 F(c)=e_{19}+U_0+wQ(c),\quad\deg Q\le4.
 \end{gathered}
\]
There are at least six effective primal head labels, and at least six distinct active h-labels. The genuine fixed marker is
\(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), with \(F(1)=1\). The original literal terminal has zero pure reads and \(h e_{19}=0\).

Because \(d\notin U\), its head coefficient modulo U is nonzero. It must be constant: all its four further genuine marks through \(C^4d\) lie in \(F_6\) (grades at most six), so any nonconstant coefficient would have a first overflow of degree five, impossible on at least six effective labels against a degree-at-most-four polynomial. Hence rescale/change the lift to take \(w=d\), absorbing its U-part in the marker. The same argument as the noncore section of the [protected five/four proof](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-noncore/README.md) now gives \(\dim F_4=3\) and \(F_4=d\mathcal P_2(C)\): the three independent true marks already span the actual rank three. Consequently the true grade-four square satisfies \(d^{\odot2}=dP(c)\) for some nonzero polynomial \(P\) of degree at most two (\(d_2\ne0\) by nonduplicate origin).

The genuine weighted product \(h\odot d\) has cost four and kills \(E_7\) (total grade eleven). By the actual forced seventh rank there is \(H\in\mathcal P_2\) with
\[
                         h_i d_i=h_i H(c_i)
\]
on every original coordinate. At each of the at least six distinct active h-labels, the square then gives \(H(X)[H(X)-P(X)]=0\). This degree-at-most-four polynomial vanishes on more than four distinct real numbers, so is identically zero. Either \(H=0\) or \(H=P\).

The former is impossible. To see this let \(S_a=h\mathbf1^a\), \(M_a=hd^a\) for actual clock localizations. If \(H=0\), all \(M_a=0\). The marker paired fibrewise with h, killing localized U and the literal terminal, gives \(F(a)S_a=Q(a)M_a=0\). The true moments of \(S_a\) through degree nine vanish by \(h\mathcal P_3(C)\subset W\) against \(\mathcal P_6(c)\). On at most the six fixed root labels the Vandermonde forces all \(S_a=0\). Each local \(h^a\) then kills constants, U and d on its fibre, hence all of \(E_6=\mathcal P_6(c)+F_6\). Each local row belongs to W and spans an invariant line, so belongs to its maximal invariant K. Summing gives \(h\in K\), contradictory. Thus \(H=P\).

Now on every active h-coordinate \(d=P(c)\), so \(M_a=P(a)S_a\) and the marker implies \((F-PQ)(a)S_a=0\). Again \(S\) cannot be identically zero, since then \(M=0\) and the same localized argument gives \(h\in K\). Its nine vanishing moments force at least eleven distinct nonzero pooled sites. Because \(\deg(F-PQ)\le6\), we conclude
\[
                              F=PQ .
\]
In particular \(P\) has degree exactly two and \(P(1)\ne0\).

## 2. Four distinct roots in degree at most three

The genuine product \(Bd=b\odot d\) kills \(E_9\) by total grade \(2+9=11\). Thus \(Bd=\gamma h\) for some real scalar \(\gamma\), including possibly zero. For the original four nonhost measurements \(t,u,a,b_*\) of the forced-seventh theorem, use their reflected label x. Each has nonzero h, and wherever \(x\ne0\) its paid exact ratio is
\[
                  \frac{\beta_i}{h_i}
                       =-\frac{4q_0(x)}{x(x-p)}
\]
with affine \(q_0\ne0,\ q_0(p)\ne0\), and all four measured labels distinct and different from the measured host p. At an actual nonzero-h coordinate (including these measurements), \(d_i=P(1-x)\), and \(Bd=\gamma h\) gives \(d_i\,\beta_i/h_i=\gamma x\). Combining the two, without dividing by d or P, gives a root of
\[
              G(X)=4q_0(X)P(1-X)+\gamma X^2(X-p)
\]
at every nonzero measured label. If the initial second label is \(u=0\), the paid separate unit case has \(q_0(0)=0\), so it is also a root of G. Thus there are four distinct roots of a degree-at-most-three polynomial. It is identically zero. But then \(X^2\) divides \(q_0(X)P(1-X)\). Since \(P(1)\ne0\), this would force \(X^2\mid q_0\), impossible for the nonzero affine correction. This is the desired contradiction.

All uses of annihilators are at genuine paid grades in the actual late-surplus forced-seventh geometry, not inherited protected ranks. The proof uses only exact polynomial and degree arguments, no new arithmetic certificate. It leaves the other named width-nineteen flags and the unrestricted real stage interval unchanged.
