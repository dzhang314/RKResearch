# The four-dirty ERK12 head is impossible

**Result.** In the [actual aligned invariant-third inlet](ERK12-ZERO-DEBUT-PIVOTS.md#the-actual-reverse-inlet),
no real strict width-nineteen tableau of ordinary order twelve has
\((f_4,f_5,f_6)=(3,5,7),\ \dim U=4\) and four numerical dirty labels.
This holds at every reflected debut, with no condition on the \(Bw\) pools.
The [single-dirty supplement](#the-single-dirty-supplement) excludes one dirty
label in the same inlet, also for every debut and pool pattern. The
unrestricted real interval remains **19–20**. This is a written proof with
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

## The single-dirty supplement

Keep the real strict aligned invariant-third width-nineteen inlet,
\((f_4,f_5,f_6)=(3,5,7)\) and \(\dim U=4\), but suppose there is
one quadratic dirty clock \(\theta=c_2\). We use the same veto with
supported scalar reads in place of literal clean stages; no square,
pool, debut, or omitted-alias restriction is needed.

Identical padded rows could be merged, contradicting the real width
floor. Thus \(\theta\ne0\), \(d_2=-\theta^2/2\). If \(f_3=3\) then
\(F_3=F_4\) is invariant, forbidden by the invariant-intermediate debit
at \(n=4\). If \(d^2\) and \(d\) were independent, either
\(F_3=\langle d,d^2\rangle\) or \(F_4=F_3+\mathbb R d^2\) would be
invariant, again impossible. Thus \(d=d_2\) on its support. Row 3
cannot be dirty or clean at zero without repeating row 2 or 1. With
\(\sigma=c_3\ne0\), \(u=Ad\) has \(u_3=-\theta\sigma^2/4\ne0\). Hence
\(F_3=\langle d,u\rangle\), \(F_4=\mathbb R d+uP_1(C)\), and
\(U=\mathbb R d+uP_2(C)\): the debit forbids invariant \(F_4\), and
if \(F_4\not\subset U\) then \(F_4+U=F_5\) would be invariant. The
cyclic rank-three quotient by \(d\) gives exactly three \(u\)-labels;
any nonzero \(u_\theta\) is independent of \(d\) by row 2. Also
\(du\in F_5\) is clock-local, so belongs to \(U\); its second read
leaves only a multiple of \(u_\theta\). If \(du\ne0\), no \(d\)-clean
row at \(\theta\) has nonzero \(u\).

The [literal first-five calculation](erk12-fixed-suffix-clock-pool/README.md#the-first-two-nonzero-core-clean-clocks)
through the repeated clock uses just these facts and the low primitive
identities, not the square. Dirty row 4 and dirty row 5 with zero
\(u\) duplicate row 2. Dirty row 5 with nonzero \(u\) forces
\(\theta=c_4=2\sigma\), contrary to the \(d\)-clean nonzero \(u_4\)
there. Thus \(x=c_4=c_5=2\sigma\), \(d_4=d_5=0\),
\(u_4=-4u_3\ne0\), \(u_5\ne u_4\), and \(Au=(\sigma I-C)u\).

### The first three scalar failures

A failure at a clock in a physical prefix means its constant read
cannot be matched by the clock-local \(U\) restriction. A detector is
a row supported on that partial fibre killing \(U\) and reading the
constant as one. It evaluates scalar polynomials at its clock. The
origin fails at 1; the first nonzero failure is at 5, where the two
\(d\)-clean amplitudes at \(x\) differ. The earlier dirty and first
\(u\)-reads are matchable even at a clock coincidence by the separate
\(d\)-read. Since \(E_5|_{1:11}=P_5(c)+U\) has rank ten, there are at
least six distinct failures including origin: on all other fibres one
can subtract the scalar value times a local constant fit in \(U\).
These true grade-five lifts can be chosen independently and summed.

Write \(X=c/\sigma\), advancing by \(A/\sigma\). Correct a model \(f\)
by \(\widetilde f=f(X)-f(\theta/\sigma)d/d_2+f(1)(X-2)u/u_3\).
Before the first nonzero read at the third \(u\)-label, a first further
nonzero failure would have only origin, dirty \(\theta\), old-amplitude
clean \(\sigma\), and arbitrary clean \(x\) predecessors. A new nonzero
clock outside these, a changed clean amplitude at \(\sigma\), or a
first clean read at a distinct previously only-dirty \(\theta\) would
itself fail. The dirty predecessors have \(u=0\), by the available
clean nonzero read if \(\theta\) overlaps \(\sigma,x\), and otherwise
by the third-label timing. For \(f=X(X-2)\) and \(Xf\), both corrected
inputs vanish on all those predecessors. Their zero advances have
true defects in \(U+\mathbb Rw\); apply the two detectors at 5 and the
proposed failure. Since \(Jf(2)=J(Xf)(2)=-4/3\), their proportionality
coefficients to \(p_{\rm phys}\) agree. But
\(J(Xf)-Jf=X^2(X-2)^2/4\) cannot vanish at a distinct nonzero clock.

At the first read of the new \(u\)-label \(y\), aggregate actual taps
across these same four predecessor classes (dirty and clean separately
at coincident clocks). Let \(R=y/\sigma\), \(W=u_j/u_3\ne0\),
\(D=d_j/\sigma^2\), \(Y=\sum_{\sigma,\,d_i=0} A_{ji}/\sigma\), and
\(Z=2\sum_{x,\,d_i=0} A_{ji}/\sigma\). The dirty taps contribute
\(\theta\sum_{d_i\ne0}A_{ji}/\sigma^2=W/2\) by \(u=Ad\). The
[original primitive equations](erk12-nineteen-nonneutral-four-three-first-six/README.md#3-a-pure-fifth-grade-accessory-and-the-sixth-row-advance)
therefore give
\[
 Y+Z=R^2/2+D-W/2,\quad
 Y+2Z=R^3/3+2(\theta/\sigma)D/3-W/3,\quad
 Y+4Z=R^4/4+(\theta/\sigma)^2D/2+W(R-2)/4.
\]
For a dirty receiver \(R=\theta/\sigma\), \(D=-R^2/2\), so
\(W(R-2)=0\), impossible at a new label. For a clean receiver,
\((R-2)(W+R^2(R-2))=0\) yields \(W=R^2(2-R)\) and
\(R\notin\{0,1,2\}\). All three \(u\)-labels now have clean nonzero
reads, so \(du=0\). Since \(y\ne0\), any earlier \(d\)-clean read there
would have failed before the first nonzero \(u\)-read at \(y\), already
excluded. This first \(y\)-read is matchable even with a dirty peer.

Before the second nonzero failure, \(y\) is the only additional clean
clock, its clean reads all use the first amplitude, and \(x\)-peers
may still have arbitrary amplitudes. Use the same correction on
\(P_1=X(X-2)(X-1)(X-R)\) and \(P_2=X(X-2)[R-(R-1)X]\).
Both inputs vanish on the strict predecessors, including the first
\(y\)-amplitude by \(W=R^2(2-R)\). Their two detector reads at the
zero advances use \(JP_2(2)=-4/3\) and
\(JP_2(2)JP_1(X)-JP_1(2)JP_2(X)=4X^2(X-2)^2(R-X)/15\).
Thus the second failure is at \(y\), and in the \(x\)-scale
\(p(r)=r^3(6r^2-15r+10)p(1)\), \(r=y/x\), with \(p(1)\ne0\).

For the third nonzero failure \(xz\), the same corrected \(P_1\)
has no \(u\)-correction and vanishes on all \(\sigma,x,y\) phases,
origin and dirty \(\theta\). Any clean read at a distinct dormant
\(\theta\), or a read off these clocks, would itself be the third
failure. Its advance is therefore zero through the third detector,
and its scalar density in the \(x\)-scale is proportional to
\(X(X-1)(X-r)(X-1/2)\). The three detector values yield exactly the
fit \(p=U_0+H(\alpha X+\beta)\) above when \(p(1)=-1/120\).

### The same model veto

Clear \(H,XH\) with true \(U\)-lifts on every strict predecessor of
the fourth nonzero failure \(xq\): at its earlier failure labels they
vanish, and elsewhere the constant is matchable. Their zero advances
put \(JH,J(XH)\) in the four-read trace. That trace also contains
\(p,Xp,Jp\) by \(w,Cw,g\), and has rank at most three. These are
exactly the inputs to the [same four-read equations](#the-common-four-read-equations);
the existing unit minor makes \(p,Xp,Jp\) independent and \(g\notin V\).
Then \(E_6|_{1:11}=P_6(c)+U\) has rank eleven, so there are seven
failures including origin: the scalar quotient needs seven and the
disjoint supported detector rows annihilate the rank-four \(U\) prefix.

All four \(U\) directions were visible by the first \(y\)-read, before
the second nonzero failure. Since the sum of the local \(U+\mathbb R1\)
ranks is eleven at row 11 and grows by at most one per row, the sixth
nonzero failure is physical 11. Through the fifth nonzero failure the
actual corrected \(H_5\) gives the same Cramer fit for \(s\). Finally
\(H_6=H_5(X-s)\) is zero at every failure through row 10; clear all
other predecessors by true \(U\)-lifts. The genuine grade-seven
advance is supported on 12–19, so its whole model \(JH_6\) is excluded
by the [same seventh-suffix test](#the-seventh-suffix-model-veto).
No new scalar bank or replay is needed. The earlier [separate square
and zero-pool proofs](https://github.com/dzhang314/RKResearch/blob/d7edcd558ea1005ba0ee409b6a812789cf574fe5/ai-generated/research/ERK12-FOUR-DIRTY-TERMINAL.md#the-single-dirty-supplement)
remain available with their original guards.
