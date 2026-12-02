# Real canonical dense-five head veto for a shifted cubic with a noncommon fifth root

The [shifted quartic architecture](../erk12-f8-two-old-eleven-scalar-shifted-fifth)
has a [literal positive 20-stage order-eleven method](../erk12-f8-two-old-eleven-scalar-shifted-eleven).
The result here varies the actual scalar mesh and the forward horizon.
It excludes order twelve for that shifted two-old-pair architecture with
the guarded canonical dense-five eight-row forward family, provided
**some genuine fifth cofactor error is nonzero at the common cubic root**.
Full fifth rank four implies this, but is not essential.
The earlier fixed-fibre veto is independent. A genuinely common-root
fifth bank, noncanonical forward heads, and other stage allocations are
outside the new assertion. The real ERK12 interval is unchanged.

## Original chart assumptions

Use the two true equal-opposite signed old pairs at reverse clocks
\(0,a_R\), two genuine \(p\) receivers with the signed scalar mass
split half-and-half, and nine distinct nonendpoint scalar coordinates
\(p,s,u,t,r,v,w,J,L\) in the effective reverse order. The \(s\) row sits
between the two \(p\) copies. All eleven physical scalar abscissae
(including \(0,1\)) and weights are real, the weights nonzero, and the
scalar quadrature is exact through degree eleven. Signed weights and
exterior abscissae are allowed. Both scalar endpoint columns are silent
and the reverse origin row is zero. The two signed and two scalar
endpoint folds are literal, as in the positive shifted construction.
Only the causal \(\Gamma\) taps from previous unshared scalar columns
are used below; the separate old columns can transmit. The last
effective nonendpoint column \(L\) is silent in \(\Gamma\), even if its
clock agrees with the separately old raw \(a_R\) column. The earlier
\(p\) pool may use the \(s\) column, which does not change that last
column fact.

Write \(t_i\) for the physical reverse scalar clock, \(x_i=1-t_i\)
for the primal clock, \(p=t_p\ne0\) for the physical scale, \(Y=t/p\)
for the local clock and \(y_i=t_i/p\). In particular \(y_p=1\);
\(a_R\ne0,1\) below is the local old clock. The local primitive is
\(\mathcal L=L_{\rm phys}/p\).
The actual old read bank consists of \(0,a_R,p_1,p_2\).
Scalar \(\mathcal L1,\mathcal L Y\) are honest.
The actual quadratic defect
\(d=\mathcal L Y-Y^2/2\) is zero on every effective scalar label
and has values \(0,d_a,d_p,-d_p\) on that raw old bank, with
\(d_a d_p\ne0\).
The actual normalized cubic combination \(H_R\) has raw old values
\(0,0,1,1\), and its effective scalar values are
\[
 H_R(i)=\frac{g_p}{g_i}\frac{y_i-\rho}{1-\rho},
 \qquad \rho\ne1 .
\]
It is a genuine zero-nominal combination of words of length at most
three. Here \(g_i=\int_0^1 N(t)/(t-t_i)\,dt\),
\(N(t)=t(t-1)\prod_{\rm nonend}(t-t_i)\), and the mass is
\(\lambda_i=g_i/N'(t_i)\). Thus every \(g_i\ne0\).
The scalar deviations from the true monomial nominal values are
zero through length two, and at length \(k=3,4,5\) have form
\(P(Y)/g_i\) with \(\deg P\le k-2\). These are deviations of raw word
evaluations, pooled only after the entire word is evaluated.
They hold with the true shifted quartic plane in the positive
construction. The extra premise is that some such actual length-five
cofactor polynomial \(P\) has \(P(\rho)\ne0\).

The forward input decoder \(D_F\) is exact for rooted children
through size five. It has literal evaluations at both forward
endpoints and the last forward row literally equals \(I_1D_F\)
on all inputs, where \(I_X f=\int_0^X f\).
The suffix attachment is \((I-TE)D_F\) with \(T\) the signed
transpose of the true physical reverse matrix. Write
\(K(X)=X(X-1)\) and \(P_j=\mathbb R[X]_{\le j}\).
The genuine size-six discrepancy space is \(H\subset KP_3\).
The canonical family used for the conclusion has exactly the
rank-three space specified in the
[dense-five forward proof](../erk12-twenty-f8-dense-five-regular).

## Why these are true order-twelve primitive requirements

For any rooted child \(\tau\), let
\(g_\tau=|\tau|X^{|\tau|-1}/\tau!\) and
\(\rho_\tau=g_\tau-D_F\Phi_{\tau,F}\).
If the true suffix derivative error is \(\epsilon_\tau\),
the true suffix incoming state error is
\((TE-I)\rho_\tau+T\epsilon_\tau\), directly from the attachment.
No child of size below six has an error. Through size twelve a
node cannot have two children of size at least six, since adding
their parent would give at least thirteen. Consequently the
only possibly erroneous children follow a single path.

For the successive children \(\tau_j\) on that path, let \(W_j\)
be the pulled-back reverse word with the true nominal sibling
factors along the path so far. These are scalar multiples of
primal clock powers; the next word is
\(W_{j+1}=S_{j+1}(X)L_{\rm phys}W_j\), where
\(S_{j+1}\) is the product of the actual nominal sibling states.
The contribution of a child is exactly
\[
 \sum_i\lambda_i
 [\rho_{\tau_j}(x_i)(L_{\rm phys}W_j)_i-
  I_{x_i}\rho_{\tau_j}\,(W_j)_i].
\]
Original signed old pairs cancel in these sums since their reverse
word evaluations agree on the distinct raw rows. Their actual
receiving data are still present in all primitives.
The nominal parts are zero by Fubini and exact quadrature
through degree eleven. The first \(W_1\) has only sibling
monomials, with no value error even on the raw rows.
For consecutive children, subtract the next negative term
against the preceding primitive error. Its coefficient is
\[
 \rho_{\tau_j}- S_{j+1} I_X\rho_{\tau_{j+1}}\in KP_{3+m},
 \qquad m=\deg S_{j+1}.
\]
The degree bound follows from cancellation of the nominal
highest monomials and \(\deg D_F\le4\). The two actual endpoint
evaluations and literal \(I_1D_F\) row give zero at both endpoints,
even for a unary parent. If the total tree has at most twelve
vertices, the primitive word in this paired term has length
at most \(5-m\). Each nonzero cofactor product after removing
\(K\) therefore has degree at most \(3+m+(5-m-2)=6\).
On the nine distinct nonendpoint sites the true cardinal identity
\(\lambda_i K(x_i)/g_i=1/E_9'(t_i)\) kills every such polynomial
of degree at most seven, where \(E_9(T)=\prod_{\rm nonend}(T-t_i)\).
This also handles shorter word components, and neither
scalar endpoint contributes to a paired term.

At the bottom of the path all the children are honest and
\(\rho_{\tau_j}\in KP_{|\tau_j|-3}\). Its primitive errors
through word length five are paid by the same degree bound:
the cofactor product after removing \(K\) has degree at most
\(|\mathrm{tree}|-5\le7\). Thus the only new terms are at true
bottom-source size six and primitive length six.
Every word of length five in \(\mathcal L,Y\) occurs as the
highest term of such a context. Write it as a sequence of
clock-power blocks separated by primitives; make one ancestor
per block, attach that block's number of leaf siblings, and
attach the chosen actual size-six child at the bottom.
Exactly six vertices are added. Expanding the actual primal
leaf factor \(1-pY\) gives the chosen length-five word with
nonzero coefficient, plus lower words already paid.
Therefore a true order-twelve method must pair the error of
\(\mathcal L W\) with every \(h\in H\), for all such actual \(W\).
The same pairing vanishes for all shorter primitive errors
by the assumed paid cofactor profiles. This does not impose
an isolated unary test without its original parent terms.

## Eight original chronological tests

Put \(D_0(Y)=Y(Y-1)\), \(G_i=(y_i-1)/g_i\), and
\(C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij}\)
for the **local** \(\Gamma\). These eight tests follow:
\[
 \begin{split}
 C_h(Y^kD_0)&=-\int_0^1 h(X)
   \left(\frac{Y^{k+2}}{k+2}-\frac{Y^{k+3}}{k+3}\right)dX,
                         &&0\le k\le3,\quad Y=(1-X)/p,\\
 C_h(g_p/g-Y)&=-\int_0^1 h(X)Y^2/2\,dX,\\
 C_h(GY^k)&=0, &&0\le k\le2 .
 \end{split}
\]
All features vanish at \(p\). In the formulas involving a polynomial
primitive RHS, scalar sums are its true continuous integrals
by the degree-eleven quadrature.

* The \(k=0\) channel is not an invented \(Y^2\) innovation.
  The genuine input \((Y-1)d\) is supported on the one old
  \(a_R\) column. Its primitive is \(d_a/a_R\) times the old
  \(a_R\) contribution in \(\mathcal L(Y^2-Y)\).
  That contribution is
  \(\mathcal L(Y^2-Y)-\Gamma D_0\), whose nominal integral is
  \(Y^3/3-Y^2/2\) and whose lower cofactor error is already paid.
  This proves \(k=0\).
  For the actual monomial input \(Y^d\), \(d=3,4,5\), subtract its
  old quadratic interpolant on \(0,a_R,1\) (both \(p\) copies
  have the same monomial values). The difference is \(D_0\)
  times a monic degree-\(d-2\) polynomial. The earlier pure
  identities remove its lower terms. These tests use
  primitive lengths four, five, and six.
* For the genuine cubic input \(H_R\) its old quadratic is
  \((Y^2-a_R Y)/(1-a_R)=Y+D_0/(1-a_R)\).
  The actual primitive on the effective scalar rows, modulo
  paid terms including the \(k=0\) test, is
  \(Y^2/2+\Gamma(H_R-Y)\).
* Both \((Y-1)H_R\) and \(Y(Y-1)H_R\) vanish on the raw old
  bank, so their true primitives give \(C_h[G(Y-\rho)P_1]=0\),
  with nonzero common factor \(g_p/(1-\rho)\).
  For the actual fifth error \(P(Y)/g_i\), subtract its nominal
  monomial and \(P(1)H_R/g_p\). The resulting vector has zero
  old \(p\) average and zero raw origin value. Two corrections
  in \(d,Yd\) kill the remaining old \(a_R\) value and \(p\)
  contrast, since \(d_a d_p(1-a_R)\ne0\). Their primitive
  errors are already paid. The new true input is zero on
  the raw old four, and has scalar value \(G_i S(y_i)\),
  where
  \[
  S(Y)=\frac{P(Y)-P(1)(Y-\rho)/(1-\rho)}{Y-1}\in P_2,
  \qquad S(\rho)=P(\rho)/(\rho-1)\ne0 .
  \]
  Thus actual tests give all of \(C_h(GP_2)=0\).
  In the mixed channel this kills the difference
  \(H_R-g_p/g=g_pG/(1-\rho)\), yielding the feature displayed
  in the equations. No sixth-degree nominal surrogate is used.

## Real invertibility and the contact hierarchy

These eight scalar tests have rank eight on the eight non-\(p\)
nonendpoint labels. Indeed suppose a vector \(c\) kills them.
With \(E_8=\prod_{i\ne p}(Y-y_i)\) on those eight labels,
the three \(GP_2\) tests give
\[
 c_i=\ell(y_i)/(G_i E_8'(y_i)),\qquad \deg\ell\le4 .
\]
The representation follows from the Lagrange leading coefficient
and dimension three of ordinary \(P_2\) evaluations at eight
distinct labels. No \(G_i\) there is zero. Let \(E_{8,t}\)
be the physically scaled eight-node product. For \(k\le3\)
integrate the Lagrange interpolant of \(\ell(Y)Y^{k+1}\) on
those nodes against \(N(t)/E_{8,t}(t)=K(t)(t-p)\).
The possible degree-eight interpolation remainder contributes
a constant times \(\int N=0\). The exact pure trace is
\(p^8\int K(X)\ell(Y)Y^{k+1}(Y-1)\,dX\).
For the mixed trace split \(Y/(Y-1)=1+1/(Y-1)\).
Its two pieces are the negative divided differences of
\(\ell(y_i)g_i\), first on the eight labels, then with \(p\)
adjoined; the \(g_p\) term is exactly the extra \(p\) cardinal.
Since \(K(t)=K(1-t)\) the resulting trace is
\(-p^8\int K(X)\ell(Y)Y\,dX\).
These five zero tests force orthogonality of \(\ell(Y)\)
to \(P_4\) against \(K(X)Y=-X(1-X)^2/p\).
Taking the test \(\ell\) itself proves \(\ell=0\) over the
reals, without requiring any positive scalar mass.

Put
\[
 Q_h(X)=I_Xh-XG_5(X)I_1h,\qquad
 G_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Here \(G_5(1)=1\) and \(G_5\perp KP_4\) in the unweighted
integral. In particular \(Q_h\in KP_4\).
By integration by parts with \(Y=(1-X)/p\), the five nonhomogeneous
RHS multiplied by \(p\) are
\(\int I_Xh\,Y^{k+1}(Y-1)\) and \(-\int I_Xh\,Y\).
Replacing \(I_Xh\) by \(Q_h\) does not change these integrals;
the \(G_5\) correction is orthogonal. They are also exact
degree-eleven scalar sums. The discrete \(g_p/g\) term
and the three \(GP_2\) terms of the proposed vector
\(\lambda_i Q_h(x_i)\) vanish by the nine-site leading
coefficient identity, applied to \(Q_h/K\) of degree at most
four times at most three more factors in \(Y\).
Including \(p\) causes no change because the full test features
vanish there. Hence the concurrent exact solution is
\[
             p C_{h,i}=\lambda_i Q_h(x_i)
                    \qquad(i\ne p).
\]
This proves the local-versus-physical normalization for both
signs of \(p\).
True chronological support now requires
\[
 Q_h(x_L)=0\quad(h\in H),\qquad
 Q_h(x_J)=0\quad(h\in H,\ h(x_L)=0),\qquad
 Q_h(x_w)=0\quad(h\in H,\ h(x_J)=h(x_L)=0).
\]
Only the first necessary contact is used in the conclusion.

## Exact canonical last-contact elimination

In the guarded canonical dense-five head, for the actual
forward variable \(b=2/\theta\), let
\[
 a_F=\frac{24-45b+20b^2}{30(1-b)^2},\quad
 v_F=2a_F/b,\quad
 \omega=v_F^3(3v_F^2-15v_F+20)/16 .
\]
The proved true space is \(H=\ker(h(a_F)-\omega h(b))\) on
\(KP_3\), with \(b\ne0,1\), \(a_F\ne0,b\) and the original
head guards. Evaluate the necessary \(Q_h(Z)=0\) at the
actual last primal clock \(Z=x_L\ne0,1\) for these genuine
members of \(H\):
\[
 K(X)(X-a_F)(X-b),\quad X K(X)(X-a_F)(X-b),\quad
 K(X)\big[K(a_F)(X-a_F)-\omega K(b)(X-b)\big].
\]
After dividing by \(K(Z)\), the three numerator polynomials
are quartics in \(Z\). The only nonconstant content removed
is from the third numerator:
\[
 (10b^2-15b+6)(20b^2-45b+24)(30b^3-80b^2+75b-24)/6000 .
\]
Its first factor is positive on the reals; the other two
are the forbidden \(a_F=0,b\). All denominators are
constant times powers of \(b,1-b\). The two exact
Sylvester resultants of the first quartic with the other
two have degrees 24 and 36 in \(b\), and their gcd is a
nonzero constant. The fixed-size resultant vanishes at
any specialized finite common root even if a leading
coefficient vanishes, so no degree-drop or exterior clock
is lost. The necessary contact is impossible.

## Exact replay

Python 3, SymPy and python-flint:
~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B resultants.py | cmp - resultants.log
SYMPY_GROUND_TYPES=flint python3 -B moment_identity.py | cmp - moment_identity.log
sha256sum -c MANIFEST.sha256
~~~
The arithmetic scripts use exact rationals. The symbolic resultants
are independently compared with 25 and 37 fixed-size FLINT Sylvester
determinants at integer parameter values, proving equality by the
degree bounds, and checked by an exact Bézout identity. The separate
moment script checks the normalization with a signed exterior rational
mesh and both positive and negative local scales; it is only a fixture
for the cardinal proof, not a tableau. The general rank and actual
rooted necessity are the arguments above.
