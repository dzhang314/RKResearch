# The four-dirty ERK12 head with nonzero debut

**Result.** In the [actual aligned invariant-third inlet](ERK12-ZERO-DEBUT-PIVOTS.md#the-actual-reverse-inlet),
the real strict width-nineteen chart of ordinary order twelve with
\((f_4,f_5,f_6)=(3,5,7),\ \dim U=4\) and four numerical dirty labels is impossible
if the normalized reflected debut \(v\ne0\). No condition is placed
on the numerical \(Bw\)-pools. The separate pooled-zero proof still
applies at every debut. The zero-debut live-pool and single-dirty
cases are not settled here; the unrestricted real interval is **19–20**.
This is a written proof with [exact scalar checks](erk12-fixed-suffix-clock-pool/four_dirty_terminal.py),
not a Lean certificate.

## The actual sixth trace and seven early clean clocks

Use the donor and paid ranks of the shared inlet. Write \(a=a_*\),
\(\delta=1-a\), \(T=e_{19}\), and \(Q=P+\lambda T\in E_5\), with
model \(p_{\rm phys}(X)=\delta\lambda X R_a(X)\), where
\[
 R_a(X)=\frac{D_5(X)-D_5(a)}{X-a}.
\]
This is a polynomial divided difference, \(a\) is a proper
\(D_5\)-root, and \(R_a(0)=1/a\). Use the genuine
\(w=Q-p_{\rm phys}(c)\) and \(G=AQ/\delta\). Because \(v\ne0\),
only retained row 19 is at shifted clock one on the support of
\(G\). The paid shifted pool there is \(bP/12\), and the literal
\(\bar b_{19}=b_{19}=1/42\) gives \(G_{19}=7bP/2\).

The pure \(g=G-Jp_{\rm phys}(c)/\delta\in F_6\) is nonzero at 19.
Indeed \(bP=\lambda I(a)\) by pairing \(Q\) with \(1-X\), with
\(I(a)=\int_0^1 X(1-X)R_a(X)\,dX\), and
\(Jp_{\rm phys}(1)=bP+\lambda/42\). If \(g_{19}=0\) then
\(21(5-7a)I(a)-1=0\). Its five residues at the split \(D_5\)-roots
modulo 43 are \(12,32,10,11,39\), all nonzero. A pure \(F_5\) column
vanishes at 19 by pairing it with the true grade-six \(T\) and
using \(b_{19}\ne0\); the same holds for \(CF_5\). Thus
\[
 F_6=U+wP_1(C)+\mathbb Rg .
\]
Here \(F_5=U+\mathbb R w\) uses the paid nonzero marker modulo
\(U\). Through row 11 both \(Q\) and \(G\) vanish, so the exact
rank-eleven \(E_6\) restriction is \(P_6(c)+U\). By the
[shared four-dirty forward inlet](ERK12-ZERO-DEBUT-PIVOTS.md#shared-four-dirty-forward-inlet),
\(U\) is spanned by the four literal dirty-part indicators.
Its restriction must have rank four. Two physical rows with
the same clock and dirty/clean status would give the same
\(E_6\) read, impossible in eleven full reads. There are
therefore exactly four dirty rows and seven distinct clean
clocks through 11, including the literal origin.

Use the first nonzero clean clock \(x\ne0\) as scale, and the
normalized clean clocks \(0,1,r,z,q,s,t/x\) in physical order.
Scale \(A\) by \(1/x\) as well, so \(J\) is the scalar primitive
in the normalized variable. On these clean reads the true
sixth pure trace is contained in \(pP_1+\mathbb R Jp\), with
\(p\) any fixed nonzero scaling of \(X R_a(xX)\).

## The common four-read equations

The shared first-seven proof gives \(x=c_5,\ xr=c_7\) with
\(p(1)\ne0\), and hence the paid ratio
\[
 \mathcal F=\frac{R_a(rx)-r^2\tau R_a(x)}{r-1}=0,
 \qquad \tau=6r^2-15r+10 .
\]
The division by \(r-1\) is exact polynomial division. In the
notation \(D,H_2,k\) of
[its true fourth inputs](erk12-three-layer-uniform-first-eight/README.md#the-same-two-inputs-place-both-7-and-8),
the combination with scalar part \(kP_1-rP_2\) equals
\(-(2kr-4k+r)X(X-1)(X-r)(X-1/2)\), with nonzero prefactor.
The two actual corrected inputs vanish through row 6; their
combination also vanishes on clean 7 by that factorization.
The four dirty rows have already appeared, so its true fifth
advance is zero through the third nonzero clean, at row 8.
Its defect there and at the earlier clean reads is in
\(U+\mathbb Rw\). Thus, on choosing \(p(1)=-1/120\),
\[
 U_0=J[X(X-1)(X-r)(X-1/2)],\qquad
 p=U_0+H(\alpha X+\beta),\qquad
 H=X(X-1)(X-r)(X-z).
\]
Here \(U_0(1)=-1/120\). In particular the residual quadratic
\(d=d_2 X^2+d_1 X+d_0\) from \((p-U_0)/(X(X-1)(X-r))\),
up to its fixed nonzero scale, satisfies \(d(z)=0\), and
\[
 \begin{split}
 p_0&=R_a(x),\quad L=132x^4-6p_0,\\
 d_2&=132x^4+24p_0,\qquad
 d_1=(132a-330)x^3+132(1+r)x^4-(6r+21)p_0,\qquad
 r d_0=R_a(0).
 \end{split}
\]

The genuine \(E_5\) inputs of models \(H,XH\) can be corrected
by \(U\) on all four dirty rows. Their other predecessors are
the clean zeros \(0,1,r,z\), so their actual strict advances
are zero through the fourth nonzero clean \(q\). Therefore
the four-read evaluations of \(JH,J(XH)\) are in the true
sixth trace, and so is \(JU_0=Jp-\alpha J(XH)-\beta JH\).
Also \((X-q)U_0=(X-q)p\) on those four reads. Divide each
evaluation row by the squared clock and reduce the polynomial
columns modulo the monic hull of \(1,r,z,q\). For the first
columns \(JU_0,JH,J(XH)\) and last column \(U_0\), the coefficient
determinant is
\[
 r(2z-1)\mathcal R/172800,\qquad
 \mathcal R=(q-r)(z-r)+r\tau(q-1)(z-1).
\]
For last column \((X-q)U_0\) it has the additional factor \(z-q\).
The latter determinant vanishes by the trace, and \(z\ne q\);
hence \(\mathcal R=0\) whenever \(z\ne1/2\).

The first-three minor of \(JU_0,JH,J(XH)\), with the same
row normalization, is \(zc_*K(r,z)\), where
\[
 \begin{split}
 c_*&=-r(z-r)(r-1)(z-1)/43200,\\
 K(r,z)&=12(r-1)^2z^3+(-18r^3+15r^2+25r-23)z^2\\
 &\quad +(36r^3-65r^2+21r+10)z-r(18r^2-37r+20).
 \end{split}
\]
If it is nonzero, \(U_0\) is in the trace by the first displayed
four-read determinant: it vanishes also at \(z=1/2\). The prior
three reads then determine this trace, so \(p(q)=U_0(q)\).
The two distinct roots \(z,q\) force \(d_2\ne0\) by \(d_0\ne0\).
Substituting their sum and product into \(\mathcal R=0\) in the
regular case gives
\[
 \Gamma=(1+r\tau)R_a(0)+r^2\bigl((\tau+1)d_1+(\tau+r)d_2\bigr)=0 .
\]

## Leading coefficient zero: an earlier exit

If \(L=0\), write \(R_j=[X^j]R_a\). Direct reduction gives
\[
 B=x^3(R_3+330x),\quad F_L=Br^2-(R_0+xR_1)r-R_0=0,\quad
 d_2=660x^4,\quad d_1=x^3(R_3-330x).
\]
In the monic \(D_5/132\) algebra over \(\mathbb Z_{(43)}\), adjoin
\(x\) by \(L/(-660)\); its constant is a unit since \(aR_0=1\).
The norm of \(B\) is a unit, so adjoin \(r\) by \(F_L/B\), again
with a unit constant. The half case requires
\(H_{1/2}=r(d_2+2d_1)+4R_0=0\); prior rank loss requires
\(\operatorname{Res}_Z(r d(Z),K(r,Z))=0\); otherwise \(\Gamma=0\).
The products of the five monic-\(L\) norms modulo 43, for \(B\)
and the \(r\)-resultants of \(F_L\) with those three tests, are
\(37,38,35,31\). The leading multipliers \(B\) and \(r d_2\)
are units, so these are the corresponding free-algebra unit
tests, up to unit powers. This rules out \(L=0\) with no
terminal fit or trace-rank assumption.

## The two locators for the terminal test

For the regular \(z\ne1/2,\ L\ne0\) case it remains to handle
\(K=0\). Put \(A_0=1+r\tau,\ B_0=-r(\tau+1),\ D_0=r(\tau+r)\).
The equation \(\mathcal R=0\) gives
\(q=-(B_0z+D_0)/(A_0z+B_0)\), since
\(B_0^2-A_0D_0=-r(r-1)^2\tau\ne0\).
Use the trace determinant of \(p,Xp,JH,J(XH)\).
Replacing its second column by \((X-q)U_0\) leaves the
constant determinant of \(U_0,XU_0,JH,J(XH)\) and the
fourth-read difference \(p(q)-U_0(q)\) times a cofactor.
The constant has coefficient determinant
\(-r(2z-1)\mathcal R/172800=0\) under the same normalization.
The cofactor divided by \(c_*\) is a polynomial \(\mathcal C\)
linear in \(q\). After the displayed substitution, put
\(\widetilde{\mathcal C}=(A_0z+B_0)\mathcal C\). The exact resultant
with \(K\) in \(z\) is
\[
 -54000r^2(r-1)^{14}\tau^3 P_3(r)P_4(r),\qquad
 P_3(r)=18r^3-39r^2+25r-3,\quad
 P_4(r)=24r^4-83r^3+102r^2-51r+10.
\]
The quartic is \(24(r^2-83r/48+1/2)^2+(599/96)r^2-19r/2+4>0\)
over the reals. Modulo the irreducible \(P_3\) over \(\mathbb Q\),
the monic gcd in \(z\) is \(z-1/2\). At a real root of \(P_3\)
this transfers by field embedding, not by reducing a moving
clock. Thus the cofactor is nonzero if \(K=0\), and \(p(q)=U_0(q)\)
also in this case. All regular solutions satisfy \(\mathcal F=\Gamma=0\).

The exact universal division is
\(\operatorname{Res}_r(\mathcal F,\Gamma)=x^3L^2m(a,x)\),
with \(\deg_x m=12\); \(x,L\) are nonzero. The first linear
subresultant \(s_1r+s_0\) gives \(r=-s_0/s_1\). Both leading
coefficients in \(r\) (\(L,6L\)) are preserved on this bank.

If \(z=1/2\), the third read is
\(-R_a(x/2)/(240p_0)=-(30r-7)/1920\). Thus \(r=N/D\) for
\(N=7p_0+8R_a(x/2)\), \(D=30p_0\ne0\). Here the exact
division is \(D^3\mathcal F(a,x,N/D)=864x C_3 m_h(a,x)\),
where \(C_3=(D-2N)/(12x)\) is an integer cubic in \(x\);
it cannot vanish as \(r\ne z\). The degree of \(m_h\) is twelve.
The five mod-181 components below pay the nonzero \(P_3(r)\)
norm on this bank, so \(4K(r,1/2)=-P_3(r)\ne0\). This supplies
\(d(z)=d(q)=0\) from the full trace without using \(\mathcal R\).

## One fifth fit and one residual moment determinant

On either bank take
\(H_5=X(X-1)(X-r)d(X)/d_2\). Its actual \(E_5\) input corrected
by \(U\) is zero before the fifth nonzero clean \(s\). Thus
\(JH_5\) fits the true trace \(pP_1+\mathbb R Jp\) on the
first five nonzero clean reads. Reduce the four polynomials
\(JH_5,p,Xp,Jp\) modulo \(H_5/X\), and use coefficient rows
\(0,1,3\) for the three Cramer coefficients. A true fit uses
these coefficients. Its residual is divisible by \(H_5\)
(the four prior roots and the origin), and the affine quotient
has nonzero slope, so \(s\) is its root. The computation uses
only monic division and works without adjoining \(z,q\).

In the physical scalar variable form the degree-nine hull
\[
 H_0(X)=x^5H_5(X/x)(X-xs)(X-a)
          \bigl((X-a)(X-1)+(1-a)^2/5\bigr).
\]
It kills the six known early clean clocks and the donor and two
subinterval score clocks. Since \(BU\subset K\) in the actual
adjoint notation of the shared inlet, each dirty numerical
pool is zero. Each localized clean indicator is copied by
the clock-local reconstruction \(S_R\), so an ordinary pool is
the sum of the retained **clean** projected weights there.
A fresh nonzero debut has \(\bar b_{14}=0\) by the reverse
comparison; a repeat already belongs to a score clock.
The retained terminal column is literally \(T\), with
\(\bar b_{19}=b_{19}=1/42\). Subtract that coordinate, not the
whole unit pool. The genuine scalar moments through degree
eleven now give, for \(j=0,1,2\),
\[
 J_j=\int_0^1 X^j H_0(X)\,dX-\frac{H_0(1)}{42}
     =\bar b_{\text{last early clean}} H_0(t)t^j.
\]
Every retained nonterminal clean term except that one has
been masked. Thus \(\Delta=J_0J_2-J_1^2=0\), with no division
by \(t,\,t-1\), or a signed weight, even if a clock repeats
one of the known labels.

For each of \(m,m_h\), the five simple \(a\)-residues modulo
181 are \(52,81,91,101,130\). The leading coefficients in \(x\)
are units there, so the monic norm algebra over
\(\mathbb Z_{(181)}\) has rank sixty. The replay asserts all
inversion guards, including \(s_1\) or \(D\), \(r,d_2\),
the fixed Cramer minor and the fifth slope. In the five
degree-twelve components the regular \(\Delta\)-norms are
\(142,48,56,116,65\), and the half-bank norms are
\(53,19,23,148,123\). The nonzero reductions make \(\Delta\)
a unit in either common algebra, contradicting its required
zero at every actual solution. No tableau data are reduced.
Run `python3 -B erk12-fixed-suffix-clock-pool/four_dirty_terminal.py`
from this research directory with SymPy.
