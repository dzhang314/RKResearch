# The four-dirty ERK12 head is impossible

**Result.** In the [actual aligned invariant-third inlet](ERK12-ZERO-DEBUT-PIVOTS.md#the-actual-reverse-inlet),
no real strict width-nineteen tableau of ordinary order twelve has
\((f_4,f_5,f_6)=(3,5,7),\ \dim U=4\) and four numerical dirty labels.
This holds at every reflected debut, with no condition on the \(Bw\) pools.
The single-dirty case and other outer flags are separate; the unrestricted
real interval remains **19–20**. This is a written proof with
[exact scalar checks](erk12-fixed-suffix-clock-pool/four_dirty_terminal.py),
not a Lean certificate.

## The actual early clean trace

Use the donor, ranks and [four-dirty forward inlet](ERK12-ZERO-DEBUT-PIVOTS.md#shared-four-dirty-forward-inlet)
of the shared proof. Write \(a=a_*\), \(\delta=1-a\), \(T=e_{19}\),
\(Q=P+\lambda T\in E_5\), \(G=AQ/\delta\), and
\[
 p_{\rm phys}(X)=\delta\lambda X R_a(X),\qquad
 R_a(X)=\frac{D_5(X)-D_5(a)}{X-a},\qquad F(X)=X D_5(X).
\]
Here \(a\) is a proper \(D_5\)-root, \(R_a(0)=1/a\), and \(T\) has
model \(F\). The [paid marker](ERK12-ZERO-DEBUT-PIVOTS.md#the-paid-cyclic-head-and-marker)
\(w=Q-p_{\rm phys}(c)\) gives \(F_5=U+\mathbb Rw\). The genuine pure \(g=G-Jp_{\rm phys}(c)/\delta\) is in \(F_6\).

Through row 11 the \(E_5\) restriction is \(P_5(c)+U\), of rank ten,
since \(Q=0\) there. The four literal dirty-phase indicators of \(U\)
can erase every scalar dirty read, including repeated representatives
of a phase. Hence there are at least six distinct early clean clocks,
including the literal origin. Scale the nonzero first clean clock
\(x=c_5\) to one, using \(A/x\) for the normalized advance. Write
\(0,1,r,z,q,s\) for the first six distinct early clean clocks in this
scale and \(p\) for a nonzero rescaling of \(X R_a(xX)\).

On these clean reads the trace of \(F_6\) has dimension at most three:
\(V=F_5+CF_5=U+wP_1(C)\) has clean trace \(pP_1\), and \(F_6/V\)
has dimension one. The trace contains \(Jp\) since \(G=0\) through
row 11. At this point those three polynomial columns need not be
independent, and no premise on \(g\) or the debut is used.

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
All four dirty phases already appeared by row 6, so no later dirty
repeat changes these corrected reads. The seventh predecessor column
in the [first-seven calculation](erk12-three-layer-uniform-first-eight/README.md#the-same-two-inputs-place-both-7-and-8),
together with the first six independent columns there, has rank seven
on rows 1–7. Their actual advances are in \(E_5\). Since
\(E_5|_{1:11}=P_5(c)+U\), if row 8 repeated an earlier phase (same
clock and same dirty/clean status), these advances would have identical
reads, so its incoming row would repeat.
The real width-eighteen exclusion forbids that, and there is no new
dirty phase, so physical row 8 is the third distinct nonzero clean
read \(z\). The true fifth advance of the displayed combination is
zero through that read.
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
by \(U\) on all four dirty phases. Their other predecessors are
at clean labels \(0,1,r,z\), including any repeats before the
first occurrence of \(q\). Thus their actual strict advances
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

## The rank consequence and fifth fit

For each bank the existing three-column minor below is a unit. In
particular \(p,Xp,Jp\) are independent on the first four nonzero clean
reads, since remainder coefficients modulo the hull of their four
*distinct* clocks determine those evaluations. If \(g\in V\), then
\(Jp\) would be affine times \(p\) on the early clean reads, which this
minor forbids. Thus \(F_6=U+wP_1(C)+\mathbb Rg\), the actual clean trace
is \(pP_1+\mathbb RJp\), and the rank-eleven \(E_6\) restriction through
row 11 is \(P_6(c)+U\) because \(Q,G\) both vanish there. There must be
exactly four dirty physical rows and seven distinct clean clocks in
that prefix; any duplicate phase would give equal \(E_6\) reads.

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

## The seventh suffix model veto

The genuine \(E_7=\operatorname{Ann}(L_4)\) has rank fifteen. Its
subspace supported on physical 12–19 has dimension four because its
prefix restriction already contains all eleven \(E_6\) prefix reads.
Its basis is \(P,T,G,CG\): \(P_{12}\ne0\) while \(G\) starts at 13,
and \(G\) has a nonzero read at 13 and at another clock distinct from
\(a,1\) by the true shifted pools. The literal terminal gives the
remaining independent read. These are original supported columns,
including any causal omitted-clock copies.

In the physical scalar variable their model choices in order are
\(p_{\rm phys}-\lambda F,F,Jp_{\rm phys}/\delta,XJp_{\rm phys}/\delta\).
The two independent zero numerical grade-seven models are
\((X-1)F\) from \((C-I)T=0\) and \(JF\) from \(AT=0\). They are
independent by \(JF(1)=1/42\). There can be no others: a model of a numerically zero combination
is anchored at 0 and has its five moments against \(P_4\) zero
at genuine grade \(7+4=11\). The five tests are independent on the
anchored degree-seven polynomials, as their restriction to \(XP_4\)
is the positive \(X\)-Gram. Using \(F=(X-a)p_{\rm phys}/(\delta\lambda)\)
and rescaling to the first clean clock, the four basis models and
two aliases thus give the following necessary model space for any
actual supported \(E_7\) column:
\[
                  pP_2+(Jp)P_1+\mathbb R J(Xp).
\]
This is a statement about its whole polynomial model, not its fit on
a few clocks or a direct scalar/pure split in grade seven.

Take \(H_6=H_5(X-s)\) and correct its genuine scalar \(E_6\) column
by \(U\) on the four dirty phases. The corrected column is zero on
every strict predecessor of the sixth nonzero clean read (physical
11), so its actual normalized advance by \(A/x\) is supported on
12–19 and has grade-seven model \(JH_6\). In the quotient of anchored
polynomials through degree seven by \(pP_2\), represent a column
\(f\) by the four coefficients of \(\operatorname{rem}(f/X,p/X)\).
The preceding supported model space requires the determinant of the
four columns \(Jp,XJp,J(Xp),JH_6\) in this quotient to vanish.

The exact check uses the existing monic banks and Cramer rows. It
checks every inversion (including the leading coefficient of \(p/X\)
and the fifth slope). For the regular bank split off the exact
rational factor \(a=1/2\) of \(D_5\), so that the other four factors
modulo 181 have residues \(52,81,101,130\). The four regular norms
there are \(93,93,119,127\). At the rational factor use the same regular
bank at \(a=1/2\) in \(\mathbb Z_{(43)}\), where \(a\equiv22\);
its norm is \(21\). For the half-third bank the five
\(a\)-residues modulo 181 are \(52,81,91,101,130\), and the
norms are \(45,149,65,118,33\). All these norms are nonzero. Monic
leading coefficients and the localization guards make the tests
units in the corresponding characteristic-zero algebras, not
reductions of any tableau data. This contradicts the required zero
for every actual root in either bank.

Run `python3 -B erk12-fixed-suffix-clock-pool/four_dirty_terminal.py`
from this research directory with SymPy. The earlier
[nonzero-debut terminal-moment proof](https://github.com/dzhang314/RKResearch/blob/af18901660dd7501da0abdc3759f168f6ea0d08c/ai-generated/research/ERK12-FOUR-DIRTY-TERMINAL.md#one-fifth-fit-and-one-residual-moment-determinant)
remains available with its corresponding replay.
