# A real exact 19-stage order-ten tableau with four bad primitive sites

This is a new literal \((A,b)\) of **exact ordinary order ten**:
eleven forward rows, eight raw rows, no putative fusion or
extra hidden row. At the five exact old scalar evaluation sites,
four nonzero sites have bad primitives that act through two original
contrast modes. The new head law deliberately aligns one mode with
the shifted \(J_5\) polynomial. It pays **both** genuine cofactor
factors without a dead raw row, unlike the
[three-bad crossing](../erk12-f11-three-bad-coupled-scale-and-second-factor).
The construction solves the actual cost-three rows with cubic
cofactors; this is not enough for ordinary eleven or twelve.
It does not improve either real stage-count bound.

## 1. Exact forward head and single algebraic scale

Start from the true dense-five projected \(D_9\), at
\(\Theta=83/40\), with its two original size-six source
directions \(h_A,h_B\) and literal old sites \(0,1,\sigma\).
Use \(x=6/5,y=89/100\) before dilation, and choose the
cardinal basis \(h_x,h_y\) of that discrepancy space at
\(x,y\). The exact rational evaluation matrix is invertible.
Append \(I_xD_9\) and \(I_yD_9+\kappa q_x\), where the
last term is added in physical units after dilation,
\(q_x=e_x^{\mathsf T}-\operatorname{ev}_xD_9\), and
similarly for \(q_y\). Set \(D_{11}=D_9+h_xq_x+h_yq_y\)
(with the natural rescaling of its polynomial arguments).
Both new stages truthfully evaluate the original derivative
on all trees through six, because at that size the input
children have size at most five and \(q_x\) kills the
through-five profiles. This does **not** assert either
new incoming row is a true primitive on a size-six child.
The two corrections recover the actual size-six discrepancy
and give a true dense-six decoder with five literal
evaluation rows at \(0,1,\sigma,x,y\). The sole truthful
primitive among these is now the origin. The four bad
primitive rows are
\[
       I_sD_{11}-A_s=\mu_s^1 q_x+\mu_s^2 q_y .
\]
At the first three sites the response \(\mu_s\) is their
integral of the two rescaled basis polynomials. At the
last site it is that integral **minus** \((\kappa,0)\).
All positions in the rest of this proof are physical.
The literal replay checks the through-six rank 11,
actual size-six contrast rank 2, and safe size-seven
discrepancy rank 2.

Write \(J_j\) for the monic shifted Jacobi polynomials
with positive weight \(X(1-X)\).
We require one real combination \(u\in\mathbb R^2\)
of the two **actual** actuator responses to obey
\[
                      \mu_s\cdot u=-s J_5(s)
                       \quad\text{at all four bad sites}.       \tag{1}
\]
For the first three sites \(s=\rho s_0\), their response
vectors are the unscaled ones multiplied by \(\rho\).
The exact dual of the three unscaled rows gives the
rational quintic
\(\sum_{s_0}\nu_{s_0}s_0 J_5(\rho s_0)=0\).
The source isolates all five real simple roots and uses
the third, \(\rho\approx0.4276021451851853\).
Solve the first two response rows for \(u\); the third
is paid exactly by that quintic. The nonzero \(u_1\)
then uniquely solves the **literal** \(y\)-row tap
\(\kappa\approx0.0106083922286523\) for the fourth row.
All response pair minors are nonzero at the chosen
scale, and all four physical old nonzero sites are
distinct and in \((0,1)\).

## 2. Original pure and paired reads, both factors

Let \(L=\prod_s(X-s)\) over the four bad physical sites,
\(K_5=XL\), and prescribe the seven nonterminal raw clocks
\(1/20,3/20,1/4,9/25,1/2,7/10,9/10\) in that
physical chronology, with terminal \(1\). They are
mutually distinct and avoid the five old evaluation
sites. Let \(N\) be their degree-eight nodal polynomial.
The actual marked first deviation uses a cofactor
\(p=(X-1)(X-z)\) up to an overall amplitude.
For its two actuator columns choose \(Q_\alpha=(X-1)R_\alpha\)
with \(R_\alpha\in\operatorname{span}(J_4,J_5,J_6)\) by
\[
        R_\alpha(s)=-(s-z)\mu_s^\alpha/s .
\]
The exact four-site evaluation matrix of \((J_4,J_5,J_6)\)
has rank three: its four cofactors are all nonzero.
With its one left kernel relation \(\beta\), the two
conditions on \(z\) are
\[
          \sum_s\beta_s\mu_s^\alpha
               -z\sum_s\beta_s\mu_s^\alpha/s=0 .
\]
Equation (1) makes their combination with \(u\)
identically zero: it tests \(XJ_5\) and \(J_5\)
in the Jacobi evaluation space. The nonzero
denominator in either active row gives the exact single
\(z\approx0.2309859488022858\) and both conditions hold.
Uniqueness of the interpolation implies
\[
                      u\cdot Q=pJ_5.                      \tag{2}
\]

The scalar masses are the actual degree-twelve cardinal
weights plus \(\xi\) times the leading coefficients of
their cardinals. All moments through degree eleven
are unchanged. On raw nodes set
\(G(c_i)=\lambda_i K_5(c_i)N'(c_i)\).
For each mode define the exact polynomial
\[
       \Phi_\alpha(Y)=
 \int_0^1 K_5(X)
   \frac{Q_\alpha(Y)N(X)-Q_\alpha(X)N(Y)}{X-Y}\,dX
                                   +\xi Q_\alpha(Y).
\]
It interpolates \(G(c_i)Q_\alpha(c_i)\), of degree
at most seven. The terminal factor vanishes directly.
At \(z\) the combination \(u\cdot \Phi(z)\) is zero
independently of \(\xi\): by (2) the only possible
term after dividing by \(X-z\) is proportional to
\(\int X(1-X)L J_5\), zero by the original
positive-weight orthogonality. Thus one linear
equation in a mode with \(Q_\alpha(z)\ne0\) determines
\(\xi\) and **both** polynomials vanish at \(z\).
The actual raw ordinary weights are all nonzero.
No clock is forced to a cofactor root with a dead mass.

Define the genuine two actuator columns by the exact
quotients \(P_\alpha=\Phi_\alpha/p\in P_5\):
\[
  U_i^\alpha
       =\frac{P_\alpha(c_i)}{L(c_i)\lambda_i N'(c_i)}.
\]
At a bad old site \(s\), \(\int\ell_s Q_\alpha=0\)
by \(R_\alpha\perp X(1-X)P_3\).
Evaluating the last Bezout polynomial at \(s\) gives
\(P_\alpha(s)=-b_s \mu_s^\alpha L'(s)N(s)\).
Partial fractions of \(P_\alpha/L\) now give the exact
pure moments \(\lambda C^mU^\alpha=\sum_s
b_s s^m \mu_s^\alpha\) for \(0\le m\le5\), using
the true degree-seven raw cardinals; the affine polynomial
part kills those same moments.

Set \(d_i=p(c_i)/(K_5(c_i)N'(c_i))\), up to amplitude.
Its safe \(E(K_5P_4)\) reads vanish by leading
interpolation. Its four genuine coupled marked tests
\[
    d\Bigl(C^mU^\alpha+\sum_s s^m\mu_s^\alpha E\ell_s\Bigr)=0,
                             \qquad 0\le m\le3
\]
follow by testing the degree-three cardinals of the
four bad sites, using \(R_\alpha(s)=-(s-z)\mu_s^\alpha/s\).
These are original rooted tests, not fitted moment
residuals. The direct replay checks the actual scalar
and actuator rows; the old physical rank-two response
recovers the displayed coupled source span.
Normalize \(d\) so that its actual penultimate component
is \(-\lambda_{\rm pen}(1-c_{\rm pen})^2/2\).

## 3. Literal chronological rows and exact order implication

Let \(T=1-X\) on the raw rows. Construct a strict raw
block \(B\) with
\[
 \lambda B=\lambda T,\quad \lambda TB=\lambda T^2/2+d,\quad
 \lambda T^2B=\lambda T^3/3+d\,q(T),\quad dB=d\,r(T)
\]
for two real polynomials \(q,r\) of degree at most three.
In chronological column order from last donor backwards,
write \(M_{ji}=\lambda_jB_{ji}/\lambda_i\) and
\(\omega_i=d_i/\lambda_i\). All these divisions have
proved nonzero raw weights. On the last four nonterminal
donors use only the latest nonterminal receiver to meet
the \(T^1\) read when available. The penultimate read is
already fixed by the amplitude. The four original
returned reads then interpolate \(q,r\). For each of the
first three donors, solve the \(T,T^2,\omega\) reads on
three strictly later nonterminal receivers with an
outward verified nonzero determinant. In each column
the unmarked row total uses the live terminal 1.
This gives the displayed identities exactly, including
zero reads on the last strict column. The full attached
physical rows are
\((I-BE)D_{11}+\sum_\alpha U^\alpha q_\alpha\)
and their actual raw taps. There are nineteen distinct
strict rows. Their actual clock sums are the prescribed
clocks.

For clarity, the exact implication through ordinary order
ten is as follows. For an original tree \(\tau\), let \(h_\tau\)
be its nominal derivative polynomial minus the old decoded
profile and let \(f_\tau=Eh_\tau+e_\tau\), with \(e_\tau\)
the real raw derivative error. Its elementary-weight error
equals \(\lambda f_\tau-\int h_\tau\) by the true old
literal support. Through size ten every root has at most
one child \(u\) of size at least seven. All other child
primitives have exact nominal forms, and when following
that large child their common product is \(P(X)\) of the
right degree (at most the other children's total size).
The original recursion is
\[
 f_\tau=C_P Bf_u+
 E(h_\tau-P I h_u)+\sum_\alpha C_P U^\alpha q_\alpha(\Phi_{u,F}).
\]
At each old bad site the bracket polynomial has value
\(P(s)\sum_\alpha\mu_s^\alpha q_\alpha(\Phi_{u,F})\),
and it vanishes at the origin. Its degree is at most
\(6+\deg P\) because the nominal polynomials cancel.
Thus after removing the actual cardinal terms the rest
is a safe \(K_5\) polynomial. The nominal output terms
on each bracket are paid by scalar quadrature and the
pure moment identities; continuous Fubini passes the
primitive to the reflected output polynomial. At the
eligible bottom the same statements follow directly
from the safe or single-size-six-child formula.

The nonnominal output covectors along that recursion
have cost at most three. They are zero at cost one,
multiples of \(d\) at cost two, and multiples of \(d\)
by polynomials of degree at most three at cost three:
this follows from the four displayed chronological rows
and multiplication by the reflected clock. The \(d\)
tests above annihilate any such shifted eligible or
bracket source within its actual total size, since a
clock multiplication spends one of the paid degrees.
These exact identities make every ordinary elementary
weight through ten correct, not merely small in interval
evaluation. Independent literal replays separately
verify all 1,205 elementary weights through ten and
give actual size-eleven failures; hence the order is
**exactly** ten.

## Replay

Use Python 3, SymPy and python-flint. Set RK_RESEARCH_DIR
for an out-of-tree replay. Rational root isolation,
outward nonzero guards and the above exact formulas
define the real tableau; interval enclosures of its
rooted weights alone are not the equality proof.

    sha256sum -c MANIFEST.sha256
    python3 -B build.py | cmp - build.log
    python3 -B trees.py | cmp - trees.log
