# A single five-point obstruction for the saturated hard DIRK14 case

**Result.** The three remaining positions 11, 12 and 13 of the first proper clean stage are impossible for the same reason: preserving a polynomial relation on an initial segment of the stages under application of the lower triangular matrix \(A\) leaves too few degrees of freedom. Position 11 is impossible by degree alone. The other two would force the same fixed nonzero determinant to vanish.

The scope is precisely the saturated hard case of the original real, 20-stage, order-14 DIRK problem: \((e_6,\ldots,e_{11})=(13,15,17,18,19,20)\), one invariant reverse direction, live numerical \(q\)-pools, visible reflected cubic, \(U_f\subset F_4\), nonzero quartic profile, an actual grade-eight model origin, the three distinct nonstandard weighted amplitudes at the exceptional abscissa, and \(z=\dim U_f=3\). No exclusion of width 20 in general is claimed.

## Inputs and the fixed determinant

Use the original proof's inclusive stage window. The earlier off-core stages with nonzero signed head have \(n=5,6,7\) distinct abscissae \(x_j\), respectively. Besides these, the initial segment ending at the clean stage with abscissa \(r\) contains exactly three coordinate axes spanning \(U_f\), the clean origin, that clean stage, and one earlier exceptional stage at \(\tau\). At the last three named stages, respectively, the quartic vector \(\mathbf f\) takes values \(0,0,f_1\), with \(f_1\ne0,P(\tau)\). At the \(n\) signed stages it takes values \(P(x_j)\). The \(x_j\) may include zero or \(r\), but not \(\tau\). Define
\[
 D\coloneqq L_7'/56,\quad H\coloneqq XD,\quad
 P\coloneqq \kappa D/[(X-r)(X-\tau)],\quad
 N\coloneqq\prod_{j=1}^{n}(X-x_j),\qquad\kappa\ne0.\tag{1}
\]
Here \(L_7\) is shifted Legendre on \([0,1]\), normalized at one, and \(r,\tau\) are distinct roots of \(D\). Write
\[
 Ju(X)\coloneqq\int_0^X u(t)\,dt,\quad
 h\coloneqq H'(r),\quad K\coloneqq H/[(X-r)h],\quad
 G\coloneqq JK,\quad g\coloneqq G(r),\quad I_0\coloneqq JG(r).\tag{2}
\]
The five roots \(y\ne r\) of \(D\) satisfy
\[
 g I_0\ne0,\qquad G(y)\ne0,\qquad
 \det\big[1,\ y,\ y^2,\ JG(y)/G(y),\ yJG(y)/G(y)\big]_{y\ne r}\ne0.\tag{3}
\]
The arithmetic proof is below. Thus even a quadratic numerator over a nonzero affine denominator cannot interpolate these five ratios, including after cross-multiplication at a zero of the denominator.

The following are the only filtered-space facts we need. Grades are rooted order minus one. A pure defect is a linear combination represented with zero scalar model. Applying \(A\) to an input with scalar model \(R\) produces \(JR\) plus a defect one grade higher.
* At grades \(j=4,5,6,7\), the defects are precisely sums of elements of \(U_f\) and \(B(C)\mathbf f\) with \(\deg B\le j-4\). Indeed \(\mathbf f\) is a nonzero constant multiple of the escaping generator at \(z=3\); the upper caps and actual clock multiplications give equality. These defects vanish at the clean origin and \(r\).
* The actual \(A\mathbf e_r\) has model \(G\) plus a grade-seven defect, since the clean cardinal has model \(K\) modulo the literal terminal axis killed by \(A\). In particular \(A_{rr}=g\), indexing the stage by its role.
* A grade-eight defect vanishing at \(r\) equals \(B(C)\mathbf f\) plus an element of \(U_f\) and a vector supported at \(\tau\), with \(\deg B\le4\). Indeed the only potential scalar term is proportional to \(L_6+L_7\), nonzero at \(r\) since its value there is \(2rL_7(r)\). The localized grade-eight vector cannot be dropped at \(\tau\).

## A relation and its integral

Our goal is a relation valid on the entire initial segment, so applying \(A\) preserves its vanishing. Choose polynomials \(L,R\) with
\[
 \deg L\le n-4,\quad R=LP-N,\quad
 R(0)=R(r)=0,\quad R(\tau)=L(\tau)f_1.\tag{4}
\]
For \(n=6,7\), simply interpolate \(L\) at \(0,r,\tau\) with values \(N(0)/P(0),N(r)/P(r),N(\tau)/(P(\tau)-f_1)\).

For \(n=5\), the grade-five span is not full on the initial segment. To see this, restrict the matrices there and let \(\boldsymbol\gamma^\top\) be the last row of \(A\). This row integrates genuine inputs of grade at most six up to \(r\) because the grade-seven defects vanish there. Thus \(\boldsymbol\gamma^\top\![A-(rI-C)]\) kills the grade-five span by interchanging two integrations, but its last entry is \(g^2\ne0\). The three coordinate axes independently fill their own positions. On the eight other positions the six scalar powers through degree five and \(\mathbf f,C\mathbf f\) are therefore dependent. Take a nontrivial relation \(R(C)\mathbf1=L(C)\mathbf f\) there, \(\deg R\le5,\deg L\le1\). Then \(LP-R\) is a scalar multiple of \(N\); zero multiple would force \(L(0)=L(r)=L(\tau)=0\), hence \(L=R=0\). Normalize the multiple to one. No distinctness between \(x_j\) and the endpoints was used.

In every case \(R(\tau)\ne0\) since \(N(\tau)\ne0\) and \(f_1\ne0,P(\tau)\). For \(n=7\), add a multiple of \(H/P\) to \(L\), changing \(R\) by the same multiple of \(H\), to arrange \(JR(r)=0\). This preserves (4) since \(H/P\) is a cubic vanishing at all three specified abscissae. It is possible because \(JH=h[(X-r)G-JG]\), so \(JH(r)=-hI_0\ne0\).

Add a vector \(\mathbf u\in U_f\) to \(R(C)\mathbf1-L(C)\mathbf f\) to cancel its three axis coordinates. This has not altered the scalar model \(R\), since \(U_f\subset F_4\). The vector now vanishes on the whole initial segment by (4); its image under \(A\) does too by triangularity. If \(n\le6\) this already gives \(JR(r)=0\) by the defect vanishing there. If \(n=7\), the normalization gives zero defect at \(r\), so the grade-eight conclusion applies.

Consequently on the \(n\) signed positions the image is evaluated by \(JR+PB\), with \(\deg B\le n-3\), and
\[
 JR+PB=NV,\qquad \deg V\le1.\tag{5}
\]
At the four roots of \(P\), (4) and (5) give \(JR=-VR\). For \(n\le6\), this also holds at \(\tau\): the earlier physical row gives \(JR(\tau)+f_1B(\tau)=0\), whence \(N(\tau)V(\tau)=JR(\tau)(1-P(\tau)/f_1)\); use (4) and cancel \(P(\tau)-f_1\ne0\). Write \(\ell\) for the negative of \(V\). The difference \(JR-\ell R\) vanishes at all five other roots of \(D\), and at zero and \(r\), when \(n\le6\). Hence
\[
 JR=\ell R+dH,\qquad d=0\ \text{if }n=5.\tag{6}
\]
But \(d=0\) is impossible: at zero and at \(r\), each root of \(R\) of multiplicity \(m\) is a root of \(JR\) of multiplicity \(m+1\). The affine polynomial \(\ell\) would vanish at both points, contrary to \(R\ne0\). This settles \(n=5\).

## The last two positions

The actual column \(A\mathbf e_r\) is zero strictly before its own stage. Its polynomial on the signed positions is therefore \(G+PB_r=Nw\), with \(\deg B_r\le3,\ \deg w\le7-n\). The same earlier exceptional row gives \(G(\tau)+f_1 B_r(\tau)=0\), so the cancellation in (5) now gives \(wR=-G\) on all five other roots of \(D\), including \(\tau\). In particular \(w\ne0\). Since \(wR+G\) also vanishes at zero and has degree at most seven, it is \(tK\) for an affine \(t\), with \(t(r)=g\). Integrating this polynomial identity gives
\[
 (1+t')JG=tG-wJR+w'J^2R.\tag{7}
\]

**Seven earlier signed stages.** Here \(w\) is constant. At \(r\), (7) gives \((1+t')I_0=g^2\ne0\). At the four roots of \(P\), it gives \((1+t')JG=(t+\ell)G\). Multiply by \(X-\tau\) to obtain a relation also valid at the omitted fifth point, contradicting (3). This step uses no eighth-grade fit at \(\tau\).

**Six earlier signed stages.** Integrate (6) to obtain \(a J^2R=\ell JR+dJH\), where \(a\) denotes \(1+\ell'\). At \(r\), \(dJH(r)\ne0\) gives \(a\ne0\). Multiply (7) by \(a\) and substitute this identity and the formula for \(JH\):
\[
 \rho JG=U G+V_* JR,\qquad
 \begin{aligned}
 \rho&\coloneqq a(1+t')+w'dh,\\
 U&\coloneqq at+w'dh(X-r),\\
 V_*&\coloneqq w'\ell-aw .
 \end{aligned}\tag{8}
\]
At \(r\), \(\rho I_0=ag^2\ne0\). At the five other roots of \(D\), (6) gives \(JR=\ell R\); hence \(\rho w JG=(Uw-V_*\ell)G\) there. The two factors have degrees at most one and two, and \(\rho w\ne0\), again contradicting (3).

## Exact check of (3)

The polynomial \(64D((1+Z)/2)=429Z^6-495Z^4+135Z^2-5\) has reciprocal Eisenstein at 3. Thus \(D\) is irreducible over the rationals. At 1361 its six distinct roots reduce to \(228,425,610,752,937,1134\). Choose a place of the splitting field over that prime taking \(r\) to 228; such a place exists by transitivity on single roots. The leading coefficient 429 and all integration denominators are units, all six roots reduce distinctly, and the other five roots may appear in any order. No change of the unknown real tableau or joint transitivity on pairs is used.

At that place \(h=437, hg=1133, h I_0=627\) modulo 1361. In the displayed order of the other five residues the ratios are \(20,777,361,417,1274\), giving determinant \(486\bmod1361\). The companion Python script checks the prime, the Legendre coefficients, the roots, and each needed denominator, evaluates both primitives by synthetic division and direct divided differences, and expands the determinant. This is exact arithmetic supporting a written proof, not a Lean certificate.
