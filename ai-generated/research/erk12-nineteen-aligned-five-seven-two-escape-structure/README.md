# The full-spread two-escape geometry of an aligned real ERK12

**Theorem.** Retain a real strict nineteen-stage ordinary order-twelve tableau, actual alignment \(bA=b(I-C)\), true pure ranks \((f_5,f_6)=(5,7)\), and the full sixth clock spread \(F_6=F_5+CF_5\). Put \(W=L_5=\operatorname{Ann}E_6\), and suppose the actual two-escape alternative \(\dim(W+WC)=7\). Then:
* The actual numerical ranks at grades \(7,8,9,10,11\) are \(16,17,18,19,19\), and the corresponding pure ranks are \(10,12,14,16,17\). All the numerical grades through nine are already consecutive clock spreads of \(E_6\).
* The maximal clock-invariant subspace \(K\) of \(W\) is zero if the genuine second adjoint \(h=2b(I-C)A-b(I-C)^2\) has more than one active clock. Otherwise \(K=\mathbb Rh\). The exact row forms are given in §1.
* The maximal clock-invariant subspace \(U\) of \(F_6\) has dimension at most three. The genuine quadratic \(d=Ac-c^{\odot2}/2\) either has at most three active clocks, in which case \(d\in U\), or has at least six active clocks, in which case the genuine two-head forward flag and a uniform dirty quadratic fit are forced (§2). Four and five active clocks are impossible.

For multiclock \(h\) there are two further exact consequences:
* In the noncore quadratic case, if \(Bd=h\odot d=0\), then there are exactly six nonorigin physical coordinates with both \(b_i=h_i=0\). These are exactly the nonzero \(d\)-coordinates and have six distinct clocks. Here \(B=\operatorname{diag}(b)\).
* If \(Bd\ne0\), the only possibilities are \(\dim BF_5=5\), with **all nineteen ordinary weights nonzero** and a genuine fifth-grade endpoint-contrast marker, or \(\dim BF_5=4\), with eleven living \(h\)-active singleton clocks, five living \(h\)-silent rows at fixed Lobatto labels, and three raw \(h\)-silent rows at distinct clocks. In the latter case the nonzero dirty fit is a quadratic factor of the fixed \(D_5\) up to scale; the first actual nonzero clean clock where the fit does not vanish is a raw nonfixed clock in an explicit two-root algebraic set. At least two of the three raw physical positions must precede the first nonzero living clean stage.

These are genuine original-coordinate necessities, not a width-nineteen exclusion. The chart with a nonzero second-adjoint quadratic product when \(Bd=0\), the one-clock \(h\) chronology, and the remaining cases within the displayed alternatives require separate work. The unrestricted real ERK12 interval remains **19–20**. This is a written exact proof, not a native Lean certificate.

Use true grade equal to rooted size minus one, \(Y=I-C\), \(P_j=\mathbb R[X]_{\le j}\), \(B=\operatorname{diag}(b)\), and primitive \(Jp(X)=\int_0^X p(T)\,dT\). An active clock of a column or row means at least one individual nonzero entry there, not a nonzero pooled sum. \(F_g\) is the genuine zero-scalar-model pure space and \(E_g\) the genuine numerical space.

## 1. The entire clock filtration of the backward flag

The [actual late-surplus ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md) gives \(\dim E_6=14,\ (\dim L_2,\dim L_3,\dim L_4,\dim L_5)=(1,2,3,5)\), \(L_2=\mathbb Rh\), and true noninvariance of \(L_3,L_4\). It also gives
\[
 E_7=E_6+CE_6=\operatorname{Ann}L_4,\qquad
 \dim(F_6+CF_6)=9,\qquad
 F_7=(F_6+CF_6)+\mathbb R (JF)(c),
\]
where \(F(X)=XD_5(X)\) and
\[
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
The literal stage 19 has \(c_{19}=1,\ b_{19}=1/42\); every true \(F_6\) column is zero there, and \(F(c)-e_{19}\in F_6\). The final pure \((JF)(c)\) has nonzero terminal read.

Define \(W_j=\{\rho\in W:\rho Y^i\in W,\ 0\le i\le j\}\). These are actual numerical spaces. \(W_1=L_4\) by its rank three and the true clock inclusion. Recursively \(W_{j+1}=\{\rho\in W_j:\rho Y\in W_j\}\). The genuine \(L_3\) lies in \(W_2\), and the noninvariance of \(L_4=W_1\) gives \(\dim W_2<3\); hence \(W_2=L_3\). Likewise \(W_3=L_2\) since \(L_3\) is noninvariant and \(L_2\subset W_3\).

If \(h\) has more than one active clock, the line \(W_3=\mathbb Rh\) is noninvariant, giving \(W_4=0\) and \(K=0\). The first four marks \(hP_3(Y)\) are genuine in \(W\). If \(h\) had at most four active clocks, interpolation would make this a nonzero invariant subspace, impossible. Thus it has at least five active clocks,
\[
 W=hP_3(Y)\oplus\mathbb R s,\quad L_4=hP_2(Y),\quad L_3=hP_1(Y).
\]
Moreover \(s,sY\) are independent modulo \(hP_4(Y)\): the latter is five-dimensional and their total span is the seven-dimensional \(W+WY\).

For one-clock \(h\) the line \(W_3\) is invariant, hence \(K=\mathbb Rh\). The [actual single-clock resonance theorem](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md#what-the-one-extra-grade-must-accomplish) supplies independence of \(g=hA\) and \(h\) from the true earlier reverse calculations (before its application to one-escape ranks). Therefore \(L_3=\langle h,g\rangle\) and its noninvariance forces \(L_4=\langle h,g,gY\rangle\). Noninvariance of \(L_4\) next gives independence of \(h,g,gY,gY^2\) and consequently
\[
 W=\mathbb Rh\oplus gP_2(Y)\oplus\mathbb R s .
\]
The effective clock labels for \(g\) modulo \(K\) number at least four: with at most three, interpolation on the invariant diagonal quotient would make \(\langle h,g,gY,gY^2\rangle\) an invariant subspace of \(W\) strictly beyond \(K\). In particular no additional numerical localized row may belong to \(W\). These statements do not assume that \(s\) is localized; generally it is not.

The annihilator of \(E_6+CE_6+\cdots+C^jE_6\) is \(W_j\). Genuine \(L_{5-j}\) annihilates \(E_{6+j}\) for \(j=1,2,3\); the equality just proved makes these actual numerical grades precisely the consecutive clock spreads. Thus \(E_8=\operatorname{Ann}L_3\) and \(E_9=\operatorname{Ann}h\). In the multiclock case \(W_4=0\) implies \(E_{10}\) is already full. In the single-clock case \(g=hA\notin\mathbb Rh=\operatorname{Ann}E_9\); hence the true \(AE_9\subset E_{10}\) cannot be annihilated by \(h\). This again makes \(E_{10}\) full. Nesting gives full \(E_{11}\). The [exact terminal alias ranks](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) then give the stated pure ranks via \(\dim E_j=f_j+13-j\). This proof of the high numerical flags does not use the forward rank or product conclusions below.

## 2. Local rank and the two possible genuine quadratic flags

The kernel of the actual clock-increment map from \(F_6\) to \((F_6+CF_6)/F_6\) has dimension \(7-2=5\), contains \(F_5\), and thus is exactly \(F_5\):
\[
                  F_5=\{v\in F_6:Cv\in F_6\}.                 \tag{1}
\]
In particular \(U\subset F_5\). If \(\dim U\ge4\), then the image of \(F_5\) in the clock-invariant quotient by \(U\) would have dimension at most one; its full clock spread could grow by at most one dimension, contrary to \(f_6-f_5=2\). Thus \(\dim U\le3\).

For a numerical clock \(a\), use \(v^a\) for the full actual physical localization of a vector. The local annihilator of the \(a\)-fibre projection of \(E_6\) is exactly the space of \(W\)-rows supported on that fibre. Their sum is \(K\). In particular for multiclock \(h\), **every** physical clock fibre has full local \(E_6\) rank, even if the clock is repeated. This does not assert full global numerical rank of \(E_6\). Because \(F_6=F_5+CF_5\), the local feature spaces of \(E_5\) and \(E_6\) coincide: at one clock all scalar marks are proportional to the constant and the \(F_6\) local reads are those of \(F_5\).

The quadratic \(d\) is nonzero: \(d_2=-c_2^2/2\ne0\), since otherwise the literal second row would be a removable copy of the first, contradicting the established real width-eighteen floor. Its first four clock marks lie in \(F_6\). With at most five distinct active labels those genuine marks interpolate every \(d^a\), giving their invariant span in \(U\). By the bound on \(\dim U\), at most three labels are possible in this case.

Otherwise \(d\) has at least six labels and its first four marks in \(F_5\) are independent. Choose any genuine \(w\in F_5\setminus dP_3(C)\); the actual flags and full spread give
\[
 \begin{split}
 F_5&=dP_3(C)\oplus\mathbb R w,\\
 F_6&=dP_4(C)\oplus wP_1(C),\\
 F_6+CF_6&=dP_5(C)\oplus wP_2(C).                             \tag{2}
 \end{split}
\]
Here the independence in the second and third lines follows from their true dimensions seven and nine, not from an assumption about the numerical \(w\)-clocks. The first two lines show that the kernel of a single clock increment from \(F_5\) modulo itself is exactly \(dP_2(C)\): the coefficient of \(C^4d\) and that of \(Cw\) must each be zero. The true \(F_4\) lies in that kernel and contains the three independent \(d\)-marks. Likewise the kernel of marking \(F_4\) modulo itself is \(dP_1(C)\), which contains \(F_3\) and is contained in it. Hence
\[
                 F_3=dP_1(C),\qquad F_4=dP_2(C).
\]
The true square \(d^{\odot2}\in F_4\) gives the exact uniform fit
\[
                d_i\ne0\ \Longrightarrow\ d_i=P(c_i),
                   \qquad P\in P_2,\quad P\ne0 .              \tag{3}
\]
Every dirty peer at a given clock therefore has the same nonzero \(d\)-value, without asserting the same of a clean peer.

In (3) we must have \(P(0)\ne0\). Otherwise \(u=P(c)-d\) has nonzero scalar model \(P\), is genuine through grade two, and is nonzero by scalar separation. At the first physical nonzero read of \(u\), the clock \(x\ne0\), and \(d=0\). The inputs \(u,Cu\) vanish on all strict predecessors there. Their genuine advances have scalar models \(JP,J(XP)\), and their pure errors in \(F_3,F_4\) vanish at this clean receiver. Thus both primitives are zero at \(x\). Write \(P=XR\), \(\deg R\le1\). Their linear combination gives
\[
                   \int_0^x X R(X)^2\,dX
                  =x^2\int_0^1 tR(xt)^2\,dt=0,
\]
impossible for real \(x\ne0\). This also works for a negative clock. The possibility of a nonzero constant \(P\) is excluded by the same reasoning with the single genuine input \(C(P(c)-d)\) of scalar model \(XP\): at its first nonzero read one gets \(P x^2/2=0\). Thus the fit has degree one or two and nonzero constant coefficient.

## 3. True ordinary and second-adjoint products

For any localized \(u\in U\), the true pure product \(5+6=11\) puts \(Bu\) in \(W\). Its clock-locality gives \(Bu\in K\). Localization of \(U\) proves \(BU\subset K\). Further, if \(u\) is localized and genuinely belongs to \(F_4\), then \(h\odot u\) annihilates \(E_5\) by \(2+4+5=11\). It is localized, and the local \(E_5,E_6\) feature spaces coincide by §2, so \(h\odot u\in K\). For the core quadratic case, all the at most three \(d^a\) are already genuine through grade four (only two clock marks of \(d\) are needed for interpolation). Thus \(Bd,h\odot d\in K\); for multiclock \(h\) both products are identically zero.

In every case, original total-order tests and the high numerical flags give
\[
           Bd\in\operatorname{Ann}E_9=\mathbb Rh,\qquad
           h\odot d\in\operatorname{Ann}E_7=L_4.                \tag{4}
\]
We identify a diagonal-weighted column with its transpose here. In the multiclock case the second product is precisely \(hG(c)\) with \(G\in P_2\), so \(d_i=G(c_i)\) at every individual \(h_i\ne0\). There is no exceptional host in this identity.

If \(Bd=\lambda h\) with \(\lambda\ne0\), every \(h\)-active coordinate is living and dirty. In particular the multiclock case \(\lambda\ne0\) is necessarily the noncore flag (2). The ratio \(\beta_i/h_i=\lambda Y_i/P(c_i)\), with \(\beta=bY\), is identical on all \(h\)-active peers of one clock; all its displayed denominators are nonzero. By the [paid reverse comparison](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#2-a-forced-matched-inlet-then-the-spectral-veto), its first forced matched inlet cannot be an unequal-ratio \(h\)-active repeat. It must be a quiet scored coordinate with the same nonunit clock as its first actual active successor in the comparison. This is only a necessary comparison chronology, not a full-order quotient or a localized-accessory conclusion.

## 4. Six raw quiet slots when the noncore quadratic misses both detectors

Assume multiclock \(h\), noncore \(d\), and \(Bd=h\odot d=0\). Let \(Z\) be the coordinate plane of all nonorigin physical sites with \(b_i=h_i=0\), and let \(z=\dim Z\). It contains all localizations of \(d\) and therefore \(z\ge6\).

For clarity, any original \(v\in E_6\cap Z\) is genuinely pure: its scalar model has degree at most six and is zero at zero by its actual physical-origin read. Its ordinary scalar moments through degree five vanish by \(Bv=0\). Writing the model as \(XR\) and testing against \(R\in P_5\) gives \(\int_0^1 XR(X)^2dX=0\), so its model is zero. Consequently \(E_6\cap Z=F_6\cap Z\).

In the row form \(W=hP_3+\mathbb Rs\), the restriction to \(Z\) is precisely the \(s\)-row line. It is nonzero. In fact at least one scalar \(s d^a\) is nonzero, for otherwise every \(d^a\) would be in \(E_6\cap Z=F_6\cap Z\) and its clock invariance would give \(d\in U\). The five true pairings of \(s\) with \(dP_4(C)\) now force at least six distinct nonzero pools \(s d^a\) by Vandermonde. In particular \(s|_Z\) and \(sC|_Z\) are independent.

We have \(\dim(F_6\cap Z)=z-1\). By (1) and invariance of \(Z\), \(\dim(F_5\cap Z)=z-2\). If \(z>7\), the latter exceeds five; if \(z=7\), then \(F_5\subset Z\) and its full sixth spread is contained in \(Z\), contrary to the dimension \(z-1=6\). Therefore \(z=6\). All these six physical positions are occupied by \(d\), with six distinct clocks, and the six scalar \(s_i d_i\) are individually nonzero. Also \(U\cap Z=0\), since any nonzero localized column of this core in \(Z\) would be a nonzero multiple of a coordinate axis, which cannot annihilate \(s|_Z\). No assertion is made about a zero-weight origin.

## 5. Multiclock nonzero \(Bd\): the five-dimensional ordinary image

Retain \(\lambda\ne0\) in (4). The rank of \(BF_5\) is at least four by its true \(dP_3(C)\) marks. Suppose first it is five. Then \(BF_5=W\), and commutation with \(C\) and genuine full spread give \(BF_6=W+WC\), dimension seven. Thus \(B\) is injective on \(F_6\). Any zero-weight nonorigin coordinate \(i\) would have zero read by every row of \(W=BF_5\), giving \(e_i\in E_6\). As it is origin-zero and ordinary-silent, the same anchored Gram argument as in §4 puts \(e_i\in F_6\), contradicting injectivity.

Even the literal origin is living. Every \(BF_5\) member is zero at physical 1 by purity of \(F_5\), so \(e_1\in E_6\). Write its actual scalar model \(P_0\), of degree at most six, with \(P_0(0)=1\). The true terminal-zero \(F_6\) gives \(P_0(1)=0\). Since \(Ce_1=0\), the polynomial \(XP_0\) is a genuine grade-seven alias. The [exact alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) says this alias space is spanned by \((1-X)F,JF\). Evaluate at one: \(JF(1)=1/42\ne0\) and \(P_0(1)=0\) remove the second coefficient. Evaluate the resulting degree-six model at zero using \(D_5(0)=-1\). It follows that
\[
 P_0(X)=-(1-X)D_5(X),\qquad b_1=\int_0^1P_0=1/42 .
\]
The integral identity also follows by \(D_5(1-X)=-D_5(X)\) from the terminal value. This proves all nineteen weights nonzero.

A stronger genuine low marker follows. Set \(m=D_5(c)+e_1-e_{19}\). The identity \(F-P_0=D_5\) makes \(m=(F(c)-e_{19})-(P_0(c)-e_1)\in F_6\). Moreover \(Cm=F(c)-e_{19}\in F_6\). By (1),
\[
                     D_5(c)+e_1-e_{19}\in F_5.                \tag{5}
\]
The model here is a genuine pure column; equivalently \(e_{19}-e_1\) is an actual grade-five numerical combination with scalar model \(D_5\). This is not a grade-four assertion.

## 6. Multiclock nonzero \(Bd\): the four-dimensional ordinary image

Now \(\dim BF_5=4\). Subtract a \(dP_3(C)\) combination from the actual \(w\) in (2) to arrange \(Bw=0\), retaining all three flags. Then \(BF_6=hP_4(C)\) has rank five. Let \(H\) be the \(h\)-active physical sites and \(S\) its complement. Each \(H\)-site is living, \(d=P(c)\ne0\), \(w=0\). Two \(H\)-peers at the same numerical clock would have identical \(E_6\)-reads because its local features are \(1,d,w\). The difference of their axes would be a nonzero localized row in \(W\), forbidden by \(K=0\). Therefore all \(H\)-clocks are distinct. The true scalar moments \(h c^{\odot j}=0\), \(0\le j\le9\), force at least eleven by Vandermonde.

The exact \(E_7=E_6+CE_6=P_7(c)+dP_5(C)+wP_2(C)\) projects to the space \(P_7(c)|_H\), since \(\deg P\le2\) and \(w=0\) there. Its rank on \(H\) is eight by the distinct labels. But \(E_7=\operatorname{Ann}(hP_2)\) has exactly rank \(|H|-3\) on \(H\) (all three annihilator rows are supported there and independent). Thus \(|H|=11,\ |S|=8\).

Represent the actual terminal marker as
\[
     F(c)=e_{19}+d R(c)+w Q(c),\quad \deg R\le4,\quad\deg Q\le1 .
\]
At each of the eleven \(H\)-clocks it gives \(F=P R\). Both sides have degree at most six, so this is a polynomial identity. The nonzero constant term of \(P\) proved in §2 makes \(P\) a divisor of \(D_5\). Put \(q=\deg P\), equal to one or two.

At any living \(S\)-row, \(d=w=0\). Thus except for the literal terminal its clock is a zero of \(F\). None of these living rows has \(P(c)=0\). Indeed the genuine \(E_7\) vectors with zero \(H\)-projection have the exact form
\[
                  (P(c)-d)P_5(C)+wP_2(C),                  \tag{6}
\]
because a scalar combination \(p(c)+d r(c)+w t(c)\) zero on \(H\) implies \(p+Pr=0\) identically by the eleven labels and degree at most seven. Conversely all the expressions in (6) are genuine and supported in \(S\). By the annihilator description of \(E_7\), (6) is the full \(S\)-coordinate plane. At a living \(S\)-site with \(P(c)=0\) it would have zero value (also \(d=w=0\)), contradicting the presence of its literal axis. Moreover two living \(S\)-peers at a common clock would have identical \(E_6\)-reads and violate the local rank test.

The original quadrature of \(P\,dX\) is therefore realized entirely on the distinct living \(S\)-labels:
\[
        \sum_{i\in S} b_i P(c_i)p(c_i)
                    =\int_0^1P(X)p(X)dX,\quad p\in P_9.       \tag{7}
\]
Indeed the removed \(H\)-sum equals \(\lambda h p(c)=0\); the left full scalar test has total grade at most eleven. The seven fixed Lobatto labels \(\{0,1\}\cup Z(D_5)\) carry an exact rule through degree eleven, with all weights positive. Here is a direct reason: \(D_5\) is orthogonal to \(P_4\) for \(X(1-X)dX\), with five distinct roots in \((0,1)\), so dividing a degree-eleven polynomial by \(X(1-X)D_5\) gives an integral-zero quotient term and a degree-six interpolation remainder. For positivity at an interior node \(a\), test the nonnegative polynomial \(X(1-X)(D_5/(X-a))^2\); for each endpoint use \((1-X)D_5^2\) or \(X D_5^2\). Each is zero at all other nodes and positive at its selected node. Thus every weight is positive.

The living \(S\)-labels are a subset of the \(7-q\) fixed nodes not roots of \(P\). The fixed rule on this entire list also gives (7); since the moments through degree nine uniquely determine all the weighted pools on at most six nodes, each is present and the ordinary weights coincide with the positive fixed weights. The literal origin is quiet (\(d_1=0,\ Bd=\lambda h\)); it must be the unique living quiet zero-clock row, since a different living quiet zero row would have \(d=w=0\) there and form a forbidden same-clock local duplicate of physical 1. Thus all raw slots are nonorigin and quiet, with count \(8-(7-q)=1+q\).

If \(q=1\), there are exactly two raw slots. The actual raw subspace of \(F_6\) has dimension two, with basis \(w,Cw\) by (2) and \(\operatorname{rank}BF_6=5\). It is then the whole two-slot coordinate plane, which is clock invariant. This would put \(w,Cw\) in \(U\subset F_5\), although \(Cw\notin F_5\) by the independence of the second line of (2). Contradiction.

Consequently \(q=2\): precisely five quiet living rows and three raw quiet physical slots remain. Write \(Z\) for this three-slot coordinate plane. Again \(F_6\cap Z=\langle w,Cw\rangle\) and \(F_5\cap Z=\mathbb Rw\). The row restriction \(W|_Z=\mathbb Rs|_Z\) cannot be zero or all \(Z=E_6\cap Z\) would be pure by the origin-zero Gram test. If an individual \(s_i\) on \(Z\) were zero, its axis would belong to \(E_6\cap Z=F_6\cap Z\), and being clock-local would belong to \(U\subset F_5\). It would thus span \(\mathbb Rw\), contrary to independence of \(w,Cw\). So all three \(s_i\) are nonzero. Also \(w_i\ne0\) on every raw row: otherwise the two-dimensional kernel of \(s|_Z\), which equals \(\langle w,Cw\rangle\), would vanish on that coordinate, impossible when another \(s_j\ne0\). The three raw clocks must be distinct; with at most two such labels the two independent marks \(w,Cw\) would already span an invariant space, contrary to \(Cw\notin F_5\).

The nonzero fit \(P\) is a scalar multiple of \((X-u)(X-v)\) for two distinct roots \(u,v\) of \(D_5\). Take the genuine input \(C(P(c)-d)\), which is nonzero by scalar separation through grade three. At its first physical nonzero read \(x\ne0\) it is clean (\(d=0\)), \(P(x)\ne0\), and all strict predecessors have zero input. Its advance has true model \(J(XP)\) and pure part in \(F_4=dP_2(C)\), giving \(J(XP)(x)=0\). The exact fixed-root gate below shows that this clock cannot be any eligible nonzero living quiet label, or any root of \(D_5\) or 1 with \(P(x)\ne0\). Thus that first clean receiver is a raw nonfixed row, and
\[
                      3x^2-4(u+v)x+6uv=0 .                 \tag{8}
\]
Indeed this is the nonzero-clock zero of the primitive after its common scalar factor is removed. At the next-mark input \(C^2(P(c)-d)\), the advance at this same first support is also zero by strictness. Its pure part in \(F_5=dP_3+\mathbb Rw\) must have a genuinely nonzero \(w\)-coefficient, since \(J(X^2P)(x)\ne0\) by the second fixed-root gate. In particular this conclusion is not an assumption of honest raw coordinates.

Finally at the first nonzero quiet living stage \(y\), the first input's true advance is \(J(XP)(y)\ne0\). Earlier quiet living stages have zero input (clock zero); earlier \(H\)-rows are dirty and give zero input as well. Thus some earlier raw coordinate must have a nonzero contribution. The true \(Aw\in F_6\) is zero at this actual living quiet receiver, and \(w\) is nonzero on all three raw rows and zero elsewhere. If there were only one preceding raw row, its tap would necessarily be zero to give \(Aw=0\), contradiction. Thus at least two of the three raw sites precede this first living receiver. This is a genuine physical chronology irrespective of numerical clock order.

## 7. Exact scalar gates

The checker verifies the two endpoint integrals, the fixed polynomial orthogonality, and the following fixed-root facts:

1. For \(P\) any monic factor of \(D_5\) of degree one or two and \(x\in Z(D_5)\cup\{1\}\) with \(P(x)\ne0\), \(J(XP)(x)\ne0\). At the split prime 181 the five roots are \(52,81,91,101,130\), all distinct and different from 0 or 1; the 65 values scaled by 12 have total product \(142\bmod181\).
2. For two distinct \(u,v\in Z(D_5)\), \(5(u+v)^2-24uv\ne0\); the ten pair product is \(108\bmod181\). This excludes simultaneous nonzero-clock zeros of \(J(XP)\) and \(J(X^2P)\) for \(P=(X-u)(X-v)\). The two vanished integrals would force \(u+v=6x/5,\ uv=3x^2/10\), and hence exactly the excluded relation.

The leading coefficient 132 and the fixed primitive denominators are 181-units. In the splitting field at any place over 181, the five algebraic roots are integral by monic normalization and reduce to all five distinct listed roots in some permutation. Thus the nonzero complete products prove every required gate in characteristic zero, not just a real numerical specialization. The checker also verifies the reduction of the two primitive equations to the displayed relation, and the literal dimension/grade budgets. Its exact finite arithmetic is separate from the written general rank proof.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
