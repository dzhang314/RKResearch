# General one-hidden-stage compression and simple harmonic inlet model spaces

This packet gives two structural results that remove unnecessary polynomial fitting from the [five-site middle-block obstruction](../erk12-nineteen-aligned-five-seven-two-escape-full-image-harmonic-middle-block-complete/README.md). The compression criterion is valid in arbitrary size with one hidden middle coordinate. The scalar-model calculation also applies to the still-open independent fifth-head endpoint-marker chart, including its possible repeated seventh clock.

**Scope.** These are exact conditional obstructions and new necessary equations in the independent-marker chart. They do not exclude the entire independent-marker chart or change the unrestricted real ERK12 interval **19--20**. Written proofs and symbolic identity replay; no native Lean.

## 1. One hidden middle stage: a general bilinear obstruction

Let \(k\ge2\). Consider a strict lower triangular real \((k+1)\times(k+1)\) middle block \(A_M\), a diagonal \(C_M\), and two matrices \(U,V\) of \(k\) middle-restricted input/output columns. Let \(B_M\) be the invertible ordinary diagonal pairing. Suppose the three actual paired matrices
\[
G_0=V^{\mathsf T}B_M U,\qquad
G_A=V^{\mathsf T}B_M A_M U,\qquad
G_C=V^{\mathsf T}B_M C_M U
\]
are known and \(G_0,G_A\) invertible. In particular \(A_M\) has rank \(k\). Strictness forces every subdiagonal entry nonzero, so each kernel of \(A_M^j\) is the span of the final \(j\) coordinate axes and is preserved by \(C_M\).

Use the columns of \(U\) and a nonzero hidden vector annihilated by \(V^{\mathsf T}B_M\) as a basis. Set \(T=G_0^{-1}G_A,\ S=G_0^{-1}G_C\). In this basis the actual blocks have forms
\[
\mathcal A=\begin{pmatrix}T&\mathbf a\\\mathbf b^{\mathsf T}&\alpha\end{pmatrix},
\qquad
\mathcal C=\begin{pmatrix}S&*\\ *&*\end{pmatrix}.
\]
Any additional actual extension identities \(A_M U\mathbf x\in\operatorname{im}U\) give \(\mathbf b^{\mathsf T}\mathbf x=0\). Likewise adjoint extension identities on the output columns give linear restrictions on \(\mathbf a\). Denote the resulting known linear subspaces of allowed couplings by \(\mathcal U,\mathcal V\), of dimensions \(r,s\). If either is zero the argument below already excludes the block.

Our goal is to eliminate the hidden coefficients without guessing their values or their numerical field.

### 1.1 The nilpotent moments are automatically nondegenerate

Let \(\chi(Z)=Z^k+c_{k-1}Z^{k-1}+\cdots+c_0\) be the characteristic polynomial of \(T\). Invertibility of \(T\) gives \(c_0\ne0\). Nilpotence gives \(\alpha=c_{k-1}\) and
\[
\mathbf b^{\mathsf T}\operatorname{adj}(ZI-T)\mathbf a
=m(Z),\qquad m(Z)=(Z-c_{k-1})\chi(Z)-Z^{k+1}.
\]
The right side has degree at most \(k-1\). Triangular coefficient comparison determines
\(s_j=\mathbf b^{\mathsf T}T^j\mathbf a\), \(0\le j<k\), and the characteristic recurrence determines the further \(s_j\). Equivalently, \(m(Z)/\chi(Z)\) has formal Laurent coefficients \(s_j\) at \(Z^{-j-1}\).

The fixed Hankel matrix \(K=(s_{i+j})_{0\le i,j<k}\) is invertible. Here this assertion needs no separate computational determinant: \(m,\chi\) are coprime since \(m\equiv-Z^{k+1}\pmod\chi\) and \(\chi(0)\ne0\). For completeness, let \(T_*\) be the companion matrix with first \(k-1\) columns \(e_2,\ldots,e_k\) and final column \(-(c_0,\ldots,c_{k-1})^{\mathsf T}\); let \(\sigma=(s_0,\ldots,s_{k-1})\). The rows \(\sigma T_*^i\) form \(K\) by the recurrence. If \(K\) had a nonzero kernel, that kernel would be \(T_*\)-invariant by Cayley--Hamilton. The rational function
\(\sigma(ZI-T_*)^{-1}e_1=m(Z)/\chi(Z)\) could then be represented on the smaller quotient space (the output row descends to it). By the adjugate formula its reduced denominator would have degree less than \(k\), contrary to coprimality. This proves invertibility.

Now
\[
H=[\mathbf a,T\mathbf a,\ldots,T^{k-1}\mathbf a],\qquad
L=\begin{pmatrix}\mathbf b^{\mathsf T}\\ \mathbf b^{\mathsf T}T\\\vdots\\\mathbf b^{\mathsf T}T^{k-1}\end{pmatrix}
\]
satisfy \(LH=K\). Thus both couplings are nonzero and \(H^{-1}=K^{-1}L\). For any \(j_0\) with \(s_{j_0}\ne0\) the necessary homogeneous equations are
\[
s_{j_0}\mathbf b^{\mathsf T}T^j\mathbf a-s_j\mathbf b^{\mathsf T}T^{j_0}\mathbf a=0
\quad (0\le j<k,\ j\ne j_0).
\]
There are \(k-1\) such bilinear equations.

### 1.2 The flag-projection rank is exact in characteristic zero

Changing top coordinates by \(H\) gives the fixed regular nilpotent matrix
\[
A_*=\begin{pmatrix}T_*&e_1\\ \sigma&c_{k-1}\end{pmatrix}.
\]
The hidden vector \(e_{k+1}\) is cyclic: its first \(k\) successive nonzero advances have top-coordinate leading vectors \(e_1,\ldots,e_k\). Therefore \(Q=[q_0,\ldots,q_k]\), \(q_i=A_*^i e_{k+1}\), is an invertible matrix putting \(A_*\) into the strict shift form. The transformed \(\mathcal C\) preserves its kernel flag and is in the matrix space \(Q(\text{lower triangular matrices})Q^{-1}\).

Project this space onto its top-left \(k\times k\) block. Its kernel has dimension **exactly two**. To verify the upper bound as well as the two independent kernel examples, any original matrix with zero top-left block is of the form \(e_{k+1}r^{\mathsf T}+u e_{k+1}^{\mathsf T}\). In the cyclic basis \(Q\) this has form \(e_1\tilde r^{\mathsf T}+\tilde u\ell^{\mathsf T}\), where \(\ell^{\mathsf T}=e_{k+1}^{\mathsf T}Q\). The last component of \(\ell\) is nonzero: the hidden diagonal entry of the resolvent of \(A_*\) is the cofactor ratio
\[
e_{k+1}^{\mathsf T}(ZI-A_*)^{-1}e_{k+1}=\frac{\chi(Z)}{Z^{k+1}},
\]
so its coefficient of \(Z^{-(k+1)}\) is \(e_{k+1}^{\mathsf T}A_*^k e_{k+1}=c_0\ne0\). Lower triangularity now forces each component \(\tilde u_i\) with \(2\le i\le k\) to vanish (read the last column). Its first row outside the first coordinate must also vanish, and this determines the corresponding entries of \(\tilde r\). Thus precisely two independent matrices remain: a multiple of the first coordinate projection, and a multiple of \(e_{k+1}\ell^{\mathsf T}\). Returning to original coordinates these are the projection onto the hidden line along the other cyclic basis vectors, and \(q_k e_{k+1}^{\mathsf T}\). Both have zero top-left block and preserve the flag.

Hence the projection rank equals
\[
\frac{(k+1)(k+2)}2-2.
\]
There are precisely \((k-1)(k-2)/2\) independent linear annihilator functionals \(\nu_i\) on the flattened top-left block. The transformed actual clock's top-left block is \(H^{-1} S H=K^{-1}L S H\), so each gives a homogeneous bilinear equation
\[
\nu_i\bigl(\operatorname{vec}(K^{-1}L S H)\bigr)=0.
\]
There are \(k(k-1)/2\) bilinear equations in total, including the nilpotent moments.

Use coordinates \(\mathbf x\in\mathbb R^r,\mathbf y\in\mathbb R^s\) for the allowed coupling subspaces. Both vectors must be nonzero. For any positive integers \(d,e\), form the coefficient matrix of all products of the above equations by monomials of bidegree \((d-1,e-1)\). If its column rank is the full number
\[
\binom{r+d-1}{d}\binom{s+e-1}{e},
\]
no such middle block exists: all bidegree-\((d,e)\) monomials would vanish at the actual couplings, including a nonzero \(x_i^d y_j^e\).

This is a sufficient obstruction over the characteristic-zero coefficient field of the paired matrices, not an assertion that lack of full rank establishes a realization. A fixed-field nonzero maximal minor, with unit denominators of the known linear systems, proves the characteristic-zero rank without any reduction of unknown couplings. The exact projection rank above makes such annihilator lifts particularly straightforward. In the harmonic ERK12 application \(k=4,\ r=s=3,\ d=e=2\), giving the six equations and \(54\times36\) matrix.

## 2. Fresh harmonic inlets have a particularly simple scalar model

Use the actual normalized harmonic features through stage seven in one direction from the middle-block theorem. Suppose the two new harmonic receivers have distinct normalized labels \(z,y\notin\{0,1,2\}\). The grade-five prefix-zero scalar models \(\pi\) were characterized there by \(\pi(0)=0\) and existence of a quadratic \(R\) such that
\[
\pi(x)+V_x R(x)+3W_x R(2)=0\quad (x=1,2,z,y).
\]
At \(x=2\) use \(V_x=-4,W_x=0\); elsewhere use \(V_x=x^2(2-x),W_x=x^2(x-1)(3x-7)/3\). Define
\[
F_R(X)=(2-X)R(X)+(X-1)(3X-7)R(2).
\]
At all four labels the condition is precisely \(\pi(x)+x^2F_R(x)=0\), including \(x=2\) because \(F_R(2)=-R(2)\).

The map \(R\mapsto F_R\) from quadratics is injective: a zero \(F_R\) first forces \(R(2)=0\), then \(R=0\). Its image is exactly the three-dimensional space of cubics with \(F_R'(2)+F_R(2)=0\), by the identity at \(2\). Interpolate \(-\pi(X)/X^2\) at the four distinct nonzero labels. Put
\[
\rho=\frac{(2-z)(2-y)}{zy},\quad
H_4=(X-1)(X-2)(X-z)(X-y),\quad h=1/z+1/y.
\]
The cubic interpolant of \(1/X\) at these labels is
\[
I_1(X)=\frac{1-H_4(X)/(2zy)}{X}.
\]
It is a polynomial by the exact zero numerator at zero, and \((I_1'+I_1)(2)=(1-\rho)/4\). Writing \(\pi=\pi'(0)X+X^2 Q_3\), the interpolant of \(\pi/X^2\) is \(Q_3+\pi'(0)I_1\). Its derivative plus value at \(2\) is \((\pi'(2)-\rho\pi'(0))/4\). Thus **exactly**
\[
\mathcal P=\{\pi\in P_5:\pi(0)=0,\ \pi'(2)=\rho\pi'(0)\}.
\]
This proof also gives the unique recovering \(R\), independently of the actual fifth amplitude or quadratic-support clock.

In physical coordinates \(p=2t\), the derivative condition is \(f'(p)=\rho f'(0)\). A basis is
\[
X^2(X-p)^2,\qquad J[X^2(X-p)^2],\qquad X^3(X-p)^2,\qquad
X+\frac{\rho-1}{2p}X^2 .
\]
The first three are independent with zero derivative at zero, and the fourth has derivative one there. Hence the compressed middle gate depends in this fresh case only on \(p,\rho\), and analogously on \(q,\bar\rho\) for the reflected inlet, not individually on the two new clocks. This basis was independently checked against the previous four-point kernel code at all 180 fixed lower-marker components.

## 3. Independent endpoint marker: the fresh and repeated seventh clock

Retain the independent fifth-head endpoint-marker chart of the [endpoint-head census](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-head-census/README.md):
\[
m=D_5(c)+e_1-e_{19}\notin\mathbb Rd+vP_2,\quad
F_5=\mathbb Rd+vP_2+\mathbb Rm.
\]
The only quadratic peers are physical 2 and 18. On nondirty nonliteral-endpoint sites of one clock the local features are \(1,v\), so there are at most two such peers and differing peers have different \(v\). In the original genuine normalized forward head \(W\) there is a nonzero marker coefficient \(\gamma\), giving on nondirty nonendpoints
\[
W=\gamma D_5(t x)+V S_2(x)
\]
for a quadratic \(S_2\). At the genuine first pair, physical 4 and 5, their common clock is \(x=2\), their \(V\)-reads are \(-4,\beta\) with \(\beta+4\ne0\), and \(W\)-reads \(0,-(\beta+4)/3\). Therefore
\[
S_2(2)=-1/3,\qquad \gamma D_5(p)=-4/3,
\]
so \(p\) is not a fixed root. The counterpart holds in the reflected order for \(q\). The two paired clocks are distinct, because a same-clock four-peer nondirty group is forbidden by the local rank.

The compensated primitive calculation of the central first-seven theorem applies through physical six. That receiver cannot have \(x=2\) (both allowed peers used), and consequently has \(V=f(x),W=k(x)\). It cannot have \(x=0\), because then both heads vanish but its marker read is \(\gamma D_5(0)\ne0\); nor can \(x=1\), since it would repeat the same \(v\)-read as physical three. Thus its normalized clock \(z\notin\{0,1,2\}\) is new and harmonic. The same calibration gives the genuine fourth primitive and prefix inputs \(K_1,K_2\) of the earlier theorem, now with both inputs zero through physical six. Their two advances at physical seven are zero and obey
\[
15 A_0 K_1=(3x^2+3x-14)V+12W+3x^5-15x^4+20x^3,\quad
A_0K_1+4A_0K_2=(x-z)(x-2)(V-f(x)).
\]
The seventh clock cannot be 2 by the local rank. If it differs from \(z\), the last identity forces it harmonic, and the same zero and old-clock arguments exclude 0 and 1. This is precisely the fresh model of §2. The only alternative is a genuine repeat \(x=z\) with different \(V\).

In this repeat case the two zero \(K_1\)-advance equations, or the harmonic equation at the sixth site and the paid seventh advance, give by subtraction
\[
S_2(z)=\frac{14-3z^2-3z}{12},\qquad
\gamma D_5(tz)=-\frac{z^3(3z^2-15z+20)}{12}.
\]
In particular
\[
\frac{D_5(tz)}{D_5(p)}=M(z),\qquad M(z)=\frac{z^3(3z^2-15z+20)}{16}.       \tag{4}
\]
This ratio is nonzero over the reals since \(z\ne0\) and the quadratic in its numerator has negative discriminant and positive leading coefficient.

For grade-five prefix-zero columns, the first paired equations still give \(\gamma_{\rm col}=3R(2)\) (this column coefficient is separate from the marker coefficient above). At the repeated \(z\), subtracting the two reads imposes \(R(z)+3R(2)S_2(z)=0\). The first three distinct evaluations \(R(1),R(2),R(z)\) now determine \(R\). The remaining equation for the scalar model is exactly
\[
\pi(z)=M(z)\pi(2).
\]
Indeed \(F_R(z)=-(z(3z^2-15z+20)/4)R(2)\) under the subtraction condition and \(F_R(2)=-R(2)\), giving the formula by the zero reads. Conversely these scalar conditions recover all actual zero reads. Thus the repeated model space is exactly
\[
\mathcal P=\{\pi\in P_5:\pi(0)=0,\ \pi(z)=M(z)\pi(2)\},
\]
also dimension four. Here the grade-four prefix-zero seed is the compensated scalar hull \(x(x-1)(x-2)(x-z)\) (subtract its value at the quadratic clock times \(D\)). It vanishes through all seven stages, unlike \(K_1\) at the unequal repeat. Its extension and clock mark again furnish the first three model basis elements. The integral identity \(J[x(x-1)(x-2)(x-z)](z)=M(z)J[x(x-1)(x-2)(x-z)](2)\) is exact, as also follows from the genuine extension. These three models are independent: the seed has degree four, and the integrated seed is not a multiple of its clock mark plus the seed since the seed has nonzero simple roots at \(1,2,z\), while the integral at 2 is nonzero. In physical units the repeated model condition is \(f(tz)=M(z)f(p)\).

Everything above applies to the genuine reflected order as well. Consequently in every independent-marker chart the first-seven model spaces at both ends have dimension four and one genuine grade-four extension seed, with these two explicit fresh/repeat alternatives. Whenever the two fixed pairing matrices \(G_0,G_A\) are nonsingular, the general criterion of §1 applies to their five middle stages.

## 4. Independent fresh harmonic clocks are determined by two inlet parameters

In the independent-marker fresh alternative, the actual relation \(W=\gamma D_5(tX)+V S_2(X)\) at \(1,z,y\), and the true paired values at \(2\), give
\[
\gamma D_5(tx)+x^2 L_3(x)=0\quad (x=1,2,z,y),
\qquad
L_3(X)=(2-X)S_2(X)-(X-1)(3X-7)/3.
\]
The calibrated \(S_2(2)=-1/3\) implies \(L_3'(2)+L_3(2)=0\). Thus the cubic interpolant of \(D_5(tX)/X^2\) at these four labels meets the same derivative-plus-value condition, after dividing by the nonzero \(\gamma\).

To include the nonzero constant term, the cubic interpolant of \(1/X^2\) at these labels is
\[
I_2(X)=\frac{1-H_4(X)(1+\Sigma X)/(2zy)}{X^2},
\qquad \Sigma=3/2+1/z+1/y.
\]
The numerator has a double zero at zero because \(H_4'(0)/H_4(0)=-\Sigma\). Its derivative plus value at 2 is \(-\rho(1+2\Sigma)/8\). In general, for a polynomial \(P\) of degree at most five, the cubic interpolant of \(P/X^2\) is \(Q_3+P'(0) I_1+P(0)I_2\), with \(Q_3=(P-P(0)-P'(0)X)/X^2\). Its derivative-plus-value condition becomes
\[
P'(2)=\rho\{P'(0)+P(0)(1+2\Sigma)/2\}.
\]
Apply it to \(P(X)=D_5(tX)\), which has constant \(-1\) and linear coefficient \(20t\). This gives
\[
tD_5'(p)=\rho(20t-2-h),\qquad h=1/z+1/y.                  \tag{5}
\]
Here \(\rho\ne0\) because neither harmonic label is 0 or 2. Therefore the reciprocal sum and product of the two fresh harmonic labels are determined by \(t,\rho\):
\[
h=20t-2-\frac{tD_5'(2t)}{\rho},\qquad
1/(zy)=(\rho-1+2h)/4 .
\]
The two unordered distinct real labels are the reciprocals of the two roots of the monic quadratic with these sum and product. Necessarily \((h-1)^2-\rho>0\), and neither reciprocal is zero or \(1,1/2\). This is an exact two-parameter form of every fresh independent-marker inlet. Reflection gives the identical formulas with \(\bar t=(1-q)/2\), since \(D_5(1-X)=-D_5(X)\) and the nonzero marker coefficient absorbs that sign. The repeated inlet instead satisfies exactly the scalar model condition of §3 and the marker equation (4). These are necessary parameter reductions, not sufficiency for an actual tableau.

## 5. Further restrictions in the uniform cubic independent-marker branch

If the square coefficient is identically zero, the prior census gives ten nonzero \(v\)-sites at distinct active clocks, and five nondirty nonliteral-endpoint inactive sites \(S_0\) at distinct clocks with \(R_3(c_i)D_5(c_i)\ne0\). Every active read is \(v_i=R_3(c_i)\).

First, in either fresh harmonic direction, the normalized polynomial \(R(X)=R_3(tX)/v_3\) has \(R(1)=1,\ R(2)=-4\), and \(R(z)=f(z),R(y)=f(y)\). Thus its genuine difference cubic is exactly
\[
R(X)-f(X)=-4\frac{(X-1)(X-z)(X-y)}{(2-z)(2-y)} .
\]
In particular \(R_3(0)\ne0\), and
\[
\rho=4/R(0)=-R_3(p)/R_3(0),\qquad
h=-1-tR_3'(0)/R_3(0).
\]
Inserting these in (5) gives the exact additional equation
\[
D_5'(p)R_3(0)^2=
-R_3(p)\{(20-1/t)R_3(0)+R_3'(0)\}.                       \tag{6}
\]
For the reflected fresh direction apply the same equation to \(R_3(1-X)\) and \(1-q\). The usual first paired value condition is still \(R_3(p)=-4R_3(t)\), and its reflection. A repeated seventh clock in this uniform case necessarily has \(v_7=0\), because the first nonzero read at that clock is already \(R_3(tz)\) and the local peer values differ.

Second, the uniform branch has a separate exact weighted-quadrature identity at the five inactive sites, independent of either inlet chronology. Every scalar \(R_3 p\) with \(\deg p\le8\) is paid. The active \(v\)-row has zero ordinary moments through degree eight. The two quadratic peers have equal clock with opposite weights, and literal endpoint weights equal the fixed Lobatto weights. Subtract the exact fixed seven-node Lobatto quadrature (which integrates degrees through eleven). For every \(p\in P_8\) this leaves
\[
\sum_{i\in S_0} b_i R_3(c_i) p(c_i)
=\sum_{\xi:\,D_5(\xi)=0}\omega(\xi) R_3(\xi)p(\xi).
\]
The five left-hand sites have nonzero coefficients, distinct labels avoiding the five fixed interior roots. The resulting nonzero measure has nine zero moments; Vandermonde requires at least ten nonzero distinct pools. Hence **every one** of the fixed weights \(R_3(\xi)\omega(\xi)\) is nonzero, so \(R_3\) has no common root with \(D_5\). If \(H_5=\prod_{i\in S_0}(X-c_i)\) is the monic inactive hull, the exact Cauchy transform of the difference is
\[
\frac{\nu}{(D_5/132)H_5},\qquad \nu\ne0 .
\]
In particular its fixed-root residues give the common constant
\[
\omega(\xi) R_3(\xi)(D_5/132)'(\xi)H_5(\xi)=-\nu .
\]
This is a new strong restriction on the inactive hull, known to include the two fixed-by-pairing clocks \(p,q\) of this chart (which themselves are not Lobatto roots). It is not a full uniform-branch exclusion.

The standalone symbolic replay checks the interpolation and repeated-seed polynomial identities and the uniform cubic formulas. All other statements are algebraic proofs as above.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
