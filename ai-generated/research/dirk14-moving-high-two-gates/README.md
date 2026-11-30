# Exact moving first and second high reverse gates for the DIRK14 repeated-pair chart

This pays the two earliest high chronological rows on a moving
regular chart, not just the frozen \(r,z,w\) tower of the
[eleven-row prefix](../dirk14-paid-high-reverse-eleven/README.md).
Their affine first clock and monic second quadratic are the
published fixed ones on specialization. The third high clock
still requires the true two-column determinant and its guarded
radical. No width-20 tableau or global exhaustion of first
high branches is asserted.

Run with SymPy and python-flint:

    python3 -B replay.py

The optional research directory argument selects the predecessor
modules. Four independent rational tests and the original full
physical algebraic tower replay the identities. The proof below
is symbolic, independent of the examples and any approximate
square recognition.

## Guarded ingress and a shifted basis

Keep the first eight actual reverse rows of the regular
[8+12 chart](../dirk14-twenty-repeated-pair-gates/README.md),
with the six initial rows and
[moving fifth proper contact](../dirk13-14-moving-fifth-square/README.md),
and its ordinary sixth proper quadratic. Assume the regular
low-read, node-gap and nonzero-amplitude guards. Let \(M=YL_6\)
be the monic hull of the seven distinct early labels, and \(p\)
the degree-six interpolant of \(h+\kappa g\) on these labels,
where \(\kappa=-h_{\rm second}/(g_{\rm second}-g_{\rm first})\)
removes the repeat discrepancy. Thus \(p(0)=0\), \(M'(0)\ne0\),
and \(p\) is nonzero at all six proper early labels. Use \(J\)
for the zero-constant primitive in \(Y\).

Assume \(n=[Y^6]p\ne0\). Put \(m=[Y^6]\operatorname{rem}_M(Yp)/n\),
\(d=Y-m\), \(f=nM-dp\), and \(\ell=[Y^5]f\). Here \(\deg f\le5\);
require \(\ell\ne0\). The shifted polynomial division
\(d^j p=M q_j+r_j\) for \(j=0,1,2,3\) gives
\[
 q=(0,n,nd,nd^2-\ell),\qquad
 r=(p,-f,-df,-d^2 f+\ell M).
\]
The four quotient feature coordinates of the original proof
may be changed to this shifted basis: this is an invertible
triangular transformation of the four \(h\)-power tests
and also transforms all quotient vectors.

Write \(L_j\) for the unique polynomials of degree at most five
with \(pL_j=Jr_j\) at the six proper early sites; then
\(pL_j-Jr_j=MB_j\) exactly, as both sides vanish at zero too.
These are precisely the original affine-numerator lengths at
\(\mu=0\): the literal paid reads give the equalities at each
singleton, and the two equal signed shares of the pair cancel
the \(g\) term. At the pair \(p(1)\) is its actual pooled \(h\).
In particular \(C=L_1\) has degree at most three. Indeed the
shifted marked response is \(R_{\rm low}-mQ_{\rm low}\), of
degree at most three, and its pool correction is
\(\kappa(1-m)-\mathcal T(-f)\). The coefficient map
\(\mathcal T\) uses its already-paid degree-\(\le3\) low part
here since \(\deg f\le5\). Assume \(c_3=[Y^3]C\ne0\).

For any slope \(\mu\), use \(U=1+\mu Y\), \(\delta_j=-[Y^5]L_j\),
\[
 L_j^\mu=UL_j+\mu L_6\delta_j,\qquad
 B_j^\mu=UB_j+\mu(p/Y)\delta_j.
\]
These pay the same early interpolants with numerator degree
at most five. For each prospective clock \(y\) off the early
hull, set \(h=p(y)+\eta M(y)\) and write
\[
 E_j=d(y)^j\eta+q_j(y),\qquad
 V_j=(B_j^\mu(y)+\eta L_j^\mu(y))/U(y).
\]
On the available new rows the literal twelve readings exist
if and only if the new \(V\) belongs to the span of
chronologically available \(E\)'s. The first eight physical
columns have the unchanged Vandermonde plus pair-separator
pivot; this is the actual quotient from the
[original 3+2+1 tests](../dirk14-twenty-repeated-pair-gates/README.md#exact-chronological-quotient).

## The exact dependency that pays the first high row

From \(pC+Jf=MB_1\) and \(dp=nM-f\) obtain
\[
 fC-dJf=\alpha(Y-t)M,\quad
 dB_1=nC-\alpha(Y-t),\qquad \alpha=\ell c_3 .
\]
Indeed the first quotient is linear with leading coefficient
\(\alpha\); its root defines \(t\). Guard \(t\ne0\), \(t\ne m\),
\(M(t)\ne0\), and \(f(t)\ne0\). Choose
\(\eta_*=-n/(t-m)\). Substitution at \(m\) in the second
identity gives \(\eta_* C(m)=\alpha\), **without** dividing by
\(M(m)\). Write \(k=\ell/\eta_*\) and
\[
 C/c_3=d^3+a d^2+b d+k,\qquad \rho=1/c_3.
\]
Since \(d(p+\eta_*M)=\eta_*(Y-t)M-f\), exact polynomial
cancellation gives
\[
 p+\eta_*M=\frac{\eta_*}{\alpha}
 \left(f\frac{C-C(m)}d-Jf\right).
\]
It follows that \(r_3+k r_0=(a d+b)f-\rho Jf\). Apply
integration by parts to this degree-at-most-six polynomial:
\[
 J(r_3+k r_0)=(\rho d-b)Jr_1-(a+\rho)Jr_2 .
\]
The corresponding relation holds for the \(L_j\), because
the interpolant difference has degree at most five and
vanishes at all six proper labels. Its highest coefficient
also makes the \(\delta\) corrections satisfy the same relation
(\(\delta_1=0\)). By exact polynomial division the relation
then holds for the \(B_j^\mu\) as well. Thus for every
prospective clock and amplitude the actual target is constrained:
\[
 V_3+kV_0=(\rho d-b)V_1-(a+\rho)V_2. \tag{1}
\]

Set \(R_0=L_2-dC\), \(B_0^\circ=B_2-dB_1\), and \(S_0=nR_0-dB_0^\circ\).
The exact short division
\[
 MS_0=fR_0+dJ^2 f
\]
follows from \(pR_0-J^2 f=MB_0^\circ\).
At general slope, define
\[
 R=L_2^\mu-d L_1^\mu,\quad B^\circ=B_2^\mu-d B_1^\mu,\quad
 S=nR-dB^\circ=US_0+\mu (f/Y)\delta_2 .
\]
At the first high row \(y=t,\eta=\eta_*\) we have
\(E_*=(\eta_*,0,0,-\ell)\) and \(V_1=0\).
Also \(V_2=-S(t)/(d(t)U(t))\). Set
\[
 \mu=-S_0(t)/(t S_0(t)+(f(t)/t)\delta_2)
\]
with its denominator and \(U(t)\) guarded. Then \(V_2=0\),
and (1) grants \(V\in\operatorname{span}(E_*)\) without
imposing any further equation on the moving early controls.
Its amplitude is \(h_*=-f(t)/d(t)\ne0\).

## The exact second high quadratic, without coefficientwise square guessing

For a prospective second clock \(y\ne0,t\), guard \(M(y)\),
\(U(y)\), \(R(y)\) and the amplitude. Modulo \(E_*\), every
available column has component 2 equal to \(d(y)\) times
component 1. The first scalar surplus is therefore exactly
\(V_2=d(y)V_1\), paid by \(\eta=-B^\circ(y)/R(y)\).
Set \(e=d\eta+n\), so \(E_1=e,\ E_2=de,\ E_3=d^2e-\ell\).
The polynomial identity
\[
 E_3+kE_0+(a d+b)e=V_1/c_3
\]
follows directly from \(C/c_3=d^3+a d^2+b d+k\) and
\(B_1=n(C-C(m))/d-\alpha\). It has no divisor \(d(y)\).
Now (1) gives \(V_3+kV_0=-(a d+b)V_1\).
The determinant on components \(0,1,3\) with columns
\(E_*,E,V\) is \(-\eta_*V_1^2/c_3\). Thus the second surplus
is just \(V_1=0\) (and then \(V\) already lies on the first
high line). At a paid second clock
\(eC(y)=\alpha(y-t)\ne0\) by \(d V_1=eC-\alpha(Y-t)\);
consequently the two literal \(E\) vectors have rank two.

Define \(W=R B_1-C B^\circ\).
Since \(MS=fR+dU J^2 f\), \(\deg S\le3\).
By the first row \(S(t)=0\); put \(N=S/(Y-t)\in P_2\).
The exact identity
\[
 dW=(Y-t)(NC-\alpha R)
\]
is obtained from \(dB_1=nC-\alpha(Y-t)\) and
\(dB^\circ=nR-S\). The coefficient of \(Y^5\) on the
parenthesis cancels because \([Y^2]N=\ell[Y^5]R\).
Thus \(\deg W\le4\), and \(W(t)=0\) since \(d(t)\ne0\).
The other factor is \(W(0)=0\): differentiate
\(pC+Jf=MB_1\) and \(pR-UJ^2 f=MB^\circ\) at zero to get
\(M'(0) B_1(0)=p'(0)C(0)\) and
\(M'(0) B^\circ(0)=p'(0)R(0)\).
Consequently the literal second clock is a root of
\[
 Q_2=\frac{W}{Y(Y-t)}\in P_2,\qquad
 V_1(y)=\frac{y(y-t)Q_2(y)}{R(y)} .
\]

Equivalently, multiplying the prospective column \(E\) by
\(R\) and \(V\) by \(UR\), the cleared determinant is
\[
 -(\eta_*/c_3)\,U Y^2(Y-t)^2 Q_2^2 .
\]
This explains the original degree-nine exact square on its
nondegenerate specialization. It is a factor identity for
all guarded moving early clocks, even prior to root selection.
Real discriminant, all node gaps and restoration pivots must
still be checked at a proposed width-20 root.

## The remaining genuine third quadratic and the fourth rank test

The second high target is on the first high line, so the
second high row's own late tap is zero. It remains a physical
stage and its column is a real independent donor.

Write \(\Psi(Z)=Z_3+kZ_0+a Z_2+b Z_1\) for a four-vector
\(Z\). Two universal identities from the preceding calculation
are
\[
 \Psi(E)=V_1/c_3,\qquad \Psi(V)=-K/c_3,\qquad K=V_2-d V_1.
\]
If \(t_2\) is the paid second clock, the linear forms
\(Z_2-(t_2-m)Z_1\) and \(\Psi(Z)\) are independent and annihilate
both paid columns. They therefore give the exact two quotient
coordinates. At a new clock \(y\), these two coordinates on \(E,V\),
respectively, are
\[
 \big((y-t_2)e,V_1/c_3\big),\qquad
 \big(K+(y-t_2)V_1,-K/c_3\big).
\]
For \(y\ne t,t_2\) the prospective column \(E\) is nonzero in the
quotient at **every** allowed amplitude: if both coordinates vanish,
then \(e=V_1=0\), but \(d V_1=e C-\alpha(y-t)\) forbids this.
Hence the actual third high row exists if and only if
\[
               ((y-t_2)e+V_1)K+(y-t_2)V_1^2=0 .
\]
This is an actual quadratic in \(\eta\), not an output
orthogonality substitute. Once a branch is chosen, checking
a nonzero leading coefficient, positive discriminant and actual
nonzero amplitude gives the guarded moving third row. The
fourth proper row has full feature rank precisely when its
two quotient coordinates and the third row's two quotient
coordinates have nonzero determinant. No extra third rank
assumption or generic nonzero fourth rank is used.
