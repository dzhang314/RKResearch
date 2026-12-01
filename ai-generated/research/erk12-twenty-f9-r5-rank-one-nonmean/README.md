# A rank-one non-mean quadratic decoder cannot close the real F9/R5 splice

This is the remaining branch of the real 20-row F9/R5
quadratic endpoint-decoder chart. The nine fixed truthful
forward rows and scalar attachment are unchanged. There
are eight distinct live real scalar labels (including the
two nontransmitting endpoints), exact scalar quadrature
through degree eleven, and five old reverse rows: four
strict real stages of actual ordinary order at least three
and their literal output at clock one. Every old clock
must be on the scalar mesh. The two scalar endpoint folds
and all five reciprocal old signed folds are literal, so
the physical count is \(9+10+8-5-2=20\). No positivity,
clock confinement, chronology by increasing abscissa,
or distinct old internal clocks are assumed. This fixes a
particular source/decoder/fold architecture, not all
20-stage real ERK tableaux.

The quadratic old decoder \(D_R\) reads the two literal
endpoints and is truthful on actual words through length
two. Write \(m(v)=\int_0^1 D_Rv\), with \(b_R\) the actual
original output on the first four rows, extended by zero.
This packet assumes \(m\ne b_R\) and that the true cubic
excess space \(V_3\) has rank one. The
[old-mean case](../erk12-twenty-f9-r5-old-mean/README.md)
and the arbitrary
[rank-two case](../erk12-twenty-f9-r5-rank-two-cubic/README.md)
are separate. Together the three results are exhaustive
for the stated quadratic decoder: true old endpoint
values at word length three place \(V_3\) in the plane
\(Y(Y-1)\mathbb R[Y]_{\le1}\), and the actual \(c^3\)
word gives a monic cubic, so rank zero is impossible.

## Two real old rank facts, without distinct clock assumptions

Use \(C=\operatorname{diag}c\), \(c=L_R\mathbf1\)
and set \(P(Y)=Y(Y-1)\). The line \(V_3\) has a monic
generator \(q=P(Y)(Y-r)\) for some real \(r\).
Every actual nominal-zero cubic word combination is
killed by \(D_R\): its discrepancy would otherwise
be quadratic in the line of a monic cubic.
In particular the following are literal old vectors:
\[
 d=L_Rc-c^2/2,\qquad e=L_Rc^2-c^3/3,\qquad f=L_Rd,
 \qquad Z=\operatorname{span}\{Cd,e,f\}.
\]
Truth through length two kills \(d\); rank one at
length three kills \(Z\). These vectors have both old
endpoint coordinates zero.

In fact \(K:=\operatorname{span}(d,Z)=\ker D_R\).
The decoder is surjective by its three pure clock reads,
so its kernel has dimension two. To rule out dimension
one for \(\operatorname{span}(d,Z)\), let \(u\) be the
first nonzero chronological old clock. It has
\(d=-u^2/2\ne0\). If all displayed vectors are proportional
to \(d\), then \(Cd=ud,\ e=(2u/3)d\). Let \(v\) be the
first nonzero clock different from \(u\); there must be
one since the three pure inputs are independent. Before
it the clocks are \(0,u\), so on each \(u\) row
\(e=ud+u^3/6\), giving \(d=-u^2/2\) there; \(d=0\) on
zero rows by \(Cd=ud\). At \(v\), \(d=0\), so
\((L_Rc)_v=v^2/2\) but then
\(f_v=-(u/2)(L_Rc)_v=-uv^2/4\ne0\). This contradicts
\(f\) proportional to \(d\). The first different nonzero
clock may be the appended literal endpoint.

The two functionals \(m,b_R\) agree on
\(\mathbf1,c,c^2,d\) by true low ordinary order.
The pure clock space and \(K\) span all five old rows,
and \(m|_K=0\). Therefore their nonzero difference
implies that there exists an **actual** \(\eta\in Z\)
with \(b_R\eta\ne0\). Both the actual scalar values of
\(\eta\) and of its first primitive \(L\eta\) are zero:
through word length three all scalar values are honest,
and \(\eta\) itself has zero old decoder as just proved.
On the other hand
\[
  \theta=-D_R L_R\eta,\qquad
  \theta(0)=0,\quad\theta(1)=-b_R\eta\ne0
\]
is the genuine quadratic old excess for \(L\eta\).
In particular it is not a fictitious scalar error mode.

## How the old bank supplies the missing quadratic \(P\)

Let \(\mu\) be the row of \(m\) restricted to the three
internal old coordinates, identified with the vectors
having zero literal endpoint coordinates. There
\(K=\ker\mu\) since its dimension is two.
The row \(\mu\ne0\) because \(m(P(c))=-1/6\).

**Case A: \(\mu C\) is not proportional to \(\mu\).**
Then \(\mu C\) is nonzero on \(K\), while \(\mu Cd=0\);
hence some \(\zeta\in Z\) gives \(D_R C\zeta\ne0\).
Since \(C\zeta\) has both old endpoint coordinates zero
and its scalar values are zero, its actual degree-two
excess is a nonzero multiple of \(P\). Its context length
is four. The preceding word \(\zeta\) and its scalar
primitive are zero, so this gives the original true
\(\mathcal E_U(P)=0\) read (notation below).

**Case B: \(\mu C\) is proportional to \(\mu\).**
Then all three internal coordinates with nonzero \(\mu\)
have one and the same actual clock \(r_*\).
Since \(m(P(c))=-1/6\), necessarily \(r_*\notin\{0,1\}\)
and the total \(\mu\) mass at that clock is nonzero.
Let \(e_*\) be the row for their normalized signed
aggregate, and \(e_0\) the literal origin coordinate.
The decoder is interpolation through the two literal
endpoint coordinates and \(D_Rv(r_*)=e_*v\).
Indeed that evaluation and the two endpoints determine
the quadratic, and are equivalent to the defining
mean on the pure clock basis and on its kernel.
In particular the pure cube excess shows \(r_*=r\).

Put \(H=e_*L_R\). This is a row supported on the first
three original coordinates by actual strict chronology,
even when several old rows share \(r\).
The paid \(d,e,f\) and the row sum give
\[
 H\mathbf1=r,\qquad Hc=r^2/2,\qquad Hc^2=r^3/3,\qquad Hd=0 .
\]
On the four original rows, \(1,c,c^2,d\) are independent.
Otherwise first the pure 3-column rank would fail only
if all old clocks belonged to \(\{0,r\}\), which is
impossible by \(Hc^2=r Hc\) and \(r\ne0\).
If \(d=p(c)\) for a quadratic \(p\), then \(p(0)=0\)
and \(p(r)=e_*d=0\), so \(p(Y)=kY(Y-r)\).
The value \(Hd=0=k(r^3/3-r^3/2)\) would force
\(d=0\), contradicting its earliest nonzero clock.
The actual old output is therefore the unique
four-moment row,
\[
 b_R=\theta_0e_0+\kappa H+\theta_r e_*,\qquad
 \kappa=(3r-2)/r^3,\qquad\theta_r=(1-r)/r^2 ,
\]
with \(\theta_0\) set by the constant read.
This formula follows by direct substitution on
\(\mathbf1,c,c^2,d\), not by presuming \(b_R\) avoids
any copy of the clock \(r\).
For the true \(\eta\) already selected,
\(b_R\eta=\kappa H\eta\) since its two auxiliary
endpoint/aggregate values vanish. Thus \(\kappa\ne0\)
and \(H\eta\ne0\); in particular \(r\ne2/3\).
The old excess \(-D_R(1-C)L_R\eta\) is quadratic,
zero at both endpoints and nonzero at \(r\) since
its aggregate value there is \(-(1-r)H\eta\).
This gives \(P\) through the actual length-five
context \((1-C)L\eta\), with zero scalar values.
Here \(1-C\) is the actual **primal** clock factor
and therefore puts one leaf at the first host, skipping
the unary size-seven subtree; the next possible
size-eight source is tested at \(\eta\), where both
scalar reads are zero. Thus \(\mathcal E_{U_6}(P)=0\).
This argument includes all repeated/zero old abscissa
patterns in the case; a synthetic physical extra row
has not been introduced.

## Paying the actual \(K_h\) and its paired paths

Retain the actual size-six forward discrepancies
\(U_6=\langle h_0,h_1\rangle\) with
\(h_0=X(X-1)(2X-1)\) and \(h_1=h_0(2X-1)^2\).
Let \(U=h_0\mathbb R[X]_{\le3}\) be their span with
nonunary size-seven sources. The true unary parent
of a source \(h\) is \((I_{1/2}h)K_*\) modulo \(U\),
where \(I_zf=\int_0^z f\), \(K_*=4X(1-X)\).
All these are original rooted properties of the fixed
F9 forward head, not proposed degree bounds.
Use actual reverse scalar clock \(y_i=1-x_i\),
nonnull weight \(\lambda_i\), and strict innovation
\(\Gamma\). Write
\[
 \delta_i(p)=-I_{y_i}p+\sum_{j<i}\Gamma_{ij}p(y_j),\quad
 K_h(i)=\frac{\sum_j\lambda_jh(x_j)\Gamma_{ji}}{\lambda_i}
       - I_{x_i}h ,\qquad
 \mathcal E_h(p)=\sum_i\lambda_i h(x_i)\delta_i(p)
              =\sum_i\lambda_i K_h(i)p(y_i).
\]
The right equality is exact scalar Fubini at the
stated grades; endpoint columns are nontransmitting.

The true \(P\) supplied above and the three actual pure
clock excesses \(Y^j-D_Rc^j\), \(j=3,4,5\), are a basis
of \(B_5=P\mathbb R[Y]_{\le3}\). The pure clock tests have
only the chosen size-six child and leaf siblings, no
interfering high ancestor. Thus \(\mathcal E_{U_6}(B_5)=0\).
Also \(\mathcal E_U(q)=0\) by actual length-three words,
and \(\mathcal E_U(\theta)=0\) by the actual length-four
context \(L\eta\): its potential intermediate unary
source acts at \(\eta\) whose two scalar reads vanish.
All remaining earlier paths act through contexts of
length at most two, already exact. A source of size
\(n\) with context length \(d\) gives size \(n+d+1\),
so these simple tests include nonunary size-seven
sources only through \(d=4\). No two error children
of size at least six occur at any tested root.

Let \(G_5\) be the monic degree-five Jacobi polynomial
for \(X(1-X)dX\), \(R(X)=G_5(X)/(2X-1)\) and
\(g=G_5(1)\). The eight-node exact, distinct, live
mesh cannot contain any \(G_5\) root by the exact
Jacobi argument in the [rank-two packet](../erk12-twenty-f9-r5-rank-two-cubic/README.md).
Its six nonendpoints are not the midpoint, and the
barycentric line and integrated identities of the
[old-mean packet](../erk12-twenty-f9-r5-old-mean/README.md)
apply with either sign of the raw scalar masses.
In particular paid \(B_5\) gives
\(K_h(i)=G_5(x_i)(A_h+B_hx_i)\), with
\(\mathcal E_h(Y)=u_0A_h\) and \(u_0u_1\ne0\).
The exact value \(u_j\) is
\(\int_0^1\ell_jG_5-\lambda_{x=j}G_5(j)\)
for \(\ell_0=1-X,\ell_1=X\).
Since \(\theta\equiv\theta(1)Y\bmod B_5\),
\(\mathcal E_h(\theta)=0\) gives \(A_h=0\) for each \(h\).
The actual last nonendpoint column has no later
\(h\)-live row, so \(K_h=-I_{x_{\rm last}}h\) there.
Its primitive ratio for \(h_1,h_0\) differs from the
half-row ratio \(1/3\), because
\(I_Xh_1/I_Xh_0=(1+2(2X-1)^2)/3\).
Thus \(B_h\) and \(I_{1/2}h\) are independent reads.
Also \(\mathcal E_U(\sigma)=0\) puts
\(\delta_i(\sigma)=(a+b x_i)R(x_i)\) at the six
nonendpoints by the exact barycentric nullspace.

For each relevant actual word \(W\) of length three
or four with true scalar nominal value \(w\), let
\(\sigma=w-D_RW\). Its actual scalar primitive is
\(I_{y_i}w+\delta_i(\sigma)\).
The sum of the first history at \(LW\) and the true
unary parent's history at \(W\) has residual
\[
 \mathcal E_h(I_Yw-D_RL_RW)
     +\sum_i\lambda_i[K_h(i)+(I_{1/2}h)K_*(x_i)]
                                             \delta_i(\sigma).
 \tag{1}
\]
Indeed the next actual primitive reads
\(\Gamma\delta(\sigma)\) in addition to the old
excess \(I_Yw-D_RL_RW\), while subtraction of the
nominal Fubini term subtracts
\(\sum_i\lambda_i I_{x_i}h\,\delta_i(\sigma)\).
The unary parent gives the remaining term after its
paid \(U\)-component. The old polynomial first term
is killed by \(B_5\) and \(\mathcal E_h(Y)=0\), since
it vanishes at \(Y=0\) and has degree at most five.
No identity between \(m\) and \(b_R\) is used in (1).

We use (1) at the actual pure cube \(W=c^3\), excess
\(q\), and one of two true words of length four:
in case A take \(C\zeta\), excess a nonzero multiple of
\(P\); in case B take \(L\eta\), excess \(\theta\).
For the pure cube there is only the chosen source and
its unary wrapper. For \(C\zeta\) a further size-eight
path, if present in the linear expansion from
\(Y=1-X\), acts at \(\zeta\), whose scalar word and
next primitive both vanish. For \(L\eta\) the
double-unary size-eight ancestor acts at \(\eta\)
and vanishes for exactly the same reason.
Any still older eligible ancestor is tested at length
at most two. Thus (1) must be zero in these actual
ordinary trees (and their linear combinations) of
sizes at most twelve. This does not ask a separate
zero of two coupled histories.

All integrals in (1) are within degree eleven.
For \(\delta(\sigma)=(a+bX)R(X)\), the exact
barycentric and parity integrals give the remaining
pair explicitly as
\[
  (a+b)\,g u_1 B_h+
        (a+b/2)\,(4/3465) I_{1/2}h=0 .
\]
For example, \(\sum_i\lambda_i x_i G_5R\)
and \(\sum_i\lambda_i x_i^2G_5R\) are both \(g u_1\)
on nonendpoints, and \(\int XK_*R=\tfrac12\int K_*R\).
Independence of the two reads on \(U_6\) forces
\(a=b=0\), so both \(\delta(q)\) and the selected
\(\delta(P)\) or \(\delta(\theta)\) are zero.
This step holds even if the first primitive of \(q\)
was originally zero; it does not divide by that
primitive.

## Explicit first-row contradiction in both branches

Let \(l\notin\{0,1\}\) be the first nonendpoint
reverse scalar clock. Neither endpoint transmits,
so \(\delta=0\) at \(l\) is exactly a zero primitive.
In case A, \(I_lP=0\) forces \(l=3/2\).
Then \(I_lq=I_l(YP)\ne0\), irrespective of \(r\),
contradiction.

In case B, scale \(\theta\) to \(\theta(1)=1\).
Its old aggregate at \(r\) is \(H\eta/(b_R\eta)=1/\kappa\).
Therefore
\[
       \theta(Y)=Y+\frac{r-2}{3r-2}Y(Y-1).
\]
If \(r=2\) its primitive at \(l\ne0\) cannot vanish.
Otherwise \(I_l\theta=0\) with \(l\ne0\)
gives \(l=3r/(2-r)\). But \(I_lq=0\) gives
\(3l^2-4(1+r)l+6r=0\);
at this \(l\) its numerator, after multiplying
by \((2-r)^2\), is \(9r^2(2r-1)\).
Since \(r\ne0\), one gets \(r=1/2\) and hence
\(l=1\), excluded. This disposes also of the
exterior candidate, without discarding any denominator
or imposing positivity of the scalar quadrature.

## Replay and exhaustive scope

Run **SYMPY_GROUND_TYPES=flint python3 -B verify.py**
and **sha256sum -c MANIFEST.sha256**.
The small symbolic replay checks the exact readout,
both first-primitive eliminations and the two paired
coefficients. It also checks two literal old banks,
one with a nonlocalized internal mean and one with
a genuinely active signed aggregate across repeated
clock rows, and independently enumerates the
original source grade/chronology ledger.
The structural proof above, not sample banks,
gives the uniform exclusion. Together with the
old-mean and full-rank packets, it closes all the
specified F9/R5 quadratic endpoint decoders.
No assertion is made about a repeated scalar mesh,
nonliteral attachment, changed forward head, or
arbitrary stage allocations.
