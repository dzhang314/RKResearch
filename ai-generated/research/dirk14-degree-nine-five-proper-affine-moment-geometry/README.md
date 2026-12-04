# Five proper sites for the freely scaled degree-nine polynomial model

**Result.** Let \(I p(x)=\int_0^x p(t)\,dt\), and put
\[
\begin{aligned}
h(x)&=x(1-20x+120x^2-300x^3+330x^4-132x^5),\\
j(x)&=x(1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6),\\
V&=\operatorname{span}_{\mathbb R}\{h,j,xj\}.
\end{aligned}
\]
There exist an old scale \(s\) with \(j(s)\ne0\) and five pairwise distinct proper sites \(z_1,\ldots,z_5\), all in \((0,1)\), none equal to \(s\), with the following property. For **each** choice of the first three entries \(T_{11},T_{21},T_{22}\), there is a lower triangular real \(5\times5\) matrix \(T\) such that, for every polynomial \(p\) of degree at most seven satisfying \(p(0)=p(s)=0\), there is \(M_p\in V\) with
\[
Ip(s)=M_p(s),\qquad
Ip(z_i)-\sum_{k=1}^i T_{ik}\,p(z_k)=M_p(z_i)\quad(1\le i\le5).
\]
The \(M_p\) depend linearly on \(p\). For the geometry exhibited here, \(T_{55}=0\) for every early-row choice. The clocks in chronological order, not increasing clock order, are approximately
\[
(s,z_1,z_2,z_3,z_4,z_5)
=(.923665,.223293,.469935,.735131,.069256,.641396).
\]
The origin is an additional automatic evaluation. In particular, the earlier three-proper-site obstruction which assumed \(j(s)=0\) does *not* extend to this freely scaled model. This is a **polynomial integration theorem only**, not an actual nine-profile DIRK donor or a twenty-stage order-fourteen tableau. In particular it does not attach the three grade-eight inputs of the neighboring five-stage/three-pilot construction.

## Which geometric conditions suffice?

Set \(z_0=s\). The three evaluations at \(s,z_1,z_2\) are independent on \(V\) (checked below). Therefore \(M_p\) is uniquely determined by the old anchor and the first two rows, for *any* three prescribed early taps. At each subsequent row \(i\), the required functional \(p\mapsto Ip(z_i)-M_p(z_i)\) is represented by the evaluations at \(z_1,\ldots,z_i\) precisely if it vanishes on their common kernel within \(x(x-s){\mathbb R}[x]_{\le5}\). Those \(i\) evaluations are independent by interpolation. For \(p\) in that kernel, the early three taps make no contribution, hence \(M_p\) interpolates \(Ip\) at \(z_0,z_1,z_2\). A basis of the kernel is
\[
x\prod_{l=0}^i(x-z_l)\ x^m,\qquad 0\le m\le5-i.
\]
Thus it suffices to fit these primitives by members of \(V\) on \(z_0,\ldots,z_i\): three primitives at \(i=3\), two at \(i=4\), and one at \(i=5\). Equivalently, this is also necessary, since each such polynomial vanishes at all the earlier taps. No fourth-or-fifth-row interpolation is assumed in deriving this test.

## Constructing an exact solution without assuming a nearly double root is real

Put \(Y=1-x,\ P=x\prod_{l=0}^4(x-z_l)\), and \(m_i=\int_0^1Y^{i+1}P(x)\,dx\). Impose the following six polynomial equations with rational coefficients:
\[
(1-(k+2)b)m_{k+1}=(k+2)a\,m_k,\qquad 0\le k\le5 .
\]
For \(P_0=x\prod_{l=0}^3(x-z_l)\), impose a seventh equation:
\[
\det[\,h(z_l),\,j(z_l),\,z_lj(z_l),\,I P_0(z_l)\,]_{l=0}^3=0 .
\]
In the replay each row is divided by its certified nonzero \(z_l\). These seven equations in \(z_0,\ldots,z_4,a,b\) have a simultaneous real zero: the replay evaluates their actual polynomial Jacobian on a seven-dimensional ball box with outward rounding, checks a contraction of the box into its own interior, and verifies separation and invertibility. Here \(a\simeq-.143181\), \(b\simeq.399272\). This is not an inference from small numerical residuals.

To see why the six moment equations work, observe that \(V\) is the space of degree-at-most-eight polynomials zero at 0 and orthogonal, under ordinary integration on \([0,1]\), to \(Y,Y^2,\ldots,Y^5\). The three displayed polynomials have distinct degrees and satisfy all five constraints by exact rational integration. The five constraints are independent on the eight-dimensional space \(x{\mathbb R}[x]_{\le7}\), by positivity of the Gram form \(\int_0^1 x(1-x)f^2\,dx\) on \({\mathbb R}[x]_{\le4}\).

Define
\[
D_0(Y)=a+bY,\qquad
D_1(Y)=\frac{a^2+a(1+b)Y+bY^2}{1-b}.
\]
Then \(M_0=IP-D_0P\) and \(M_1=I(YP)-D_1P\) belong to \(V\). Indeed they have the required degrees and vanish at 0. Fubini gives \(\int_0^1Y^{k+1}IP=m_{k+1}/(k+2)\) and \(\int_0^1Y^{k+1}I(YP)=m_{k+2}/(k+2)\). The six equations give orthogonality for the first expression and for the second by applying consecutive recurrences at \(k,k+1\). Explicitly, writing \(n=k+2\) and \(u_n=na/(1-nb)\), one has
\[
(1-b)u_nu_{n+1}/n
 =a^2+a(1+b)u_n+b u_nu_{n+1}.
\]
All divisors used are checked nonzero. Finally,
\[
 D_1(Y)-Y D_0(Y)=D_0(Y)^2/(1-b).
\]
At \(z_5=1+a/b\) both \(D_0,D_1\) vanish. At all six nonzero clocks, therefore, \(M_0\) agrees with \(IP\), and \(M_1\) with \(I(YP)\): at the first five \(P=0\), and at the sixth the two multipliers vanish. This fits all relevant primitives of \(P\) and \(xP\), in particular \(I((x-z_5)P)\). At the first four clocks, the seventh equation fits \(IP_0\) as well. Since \(xP_0=P+z_4P_0\) and \(x^2P_0=xP+z_4P+z_4^2P_0\), these are exactly the three sets of basis tests above. Also \(P(z_5)\ne0\) and \(P(z_1)=\cdots=P(z_4)=0\), so the equality for \(P\) forces \(T_{55}=0\).

## Replay

Run python replay.py with python-flint (tested with 0.9.0); compare stdout to expected.txt. Besides certifying the seven-equation zero with a strict uniform contraction, the replay checks the Jacobi orthogonality by rational arithmetic, reconstructs two triangular matrices with distinct prescribed early rows, and evaluates them on all six anchored monomials with outward balls. The exact geometric equalities follow from the finite polynomial system and the preceding argument, not from interval containment alone. No other research packet is required. No Lean verification is claimed.
