# Real DIRK14 M6 (1,2): one exterior and four fixed proper weighted rows are impossible in the both-late nongrid tail

**Scope.** Original real order-14 ordinary lower-triangular
Runge–Kutta on 19 physical rows, full \(E_{11}\), actual
M6 gain \(E_7\to E_8\), \((k,z_{\rm rank})=(1,2)\),
nonzero numerical \(q\)-pools, genuine nonlocal cubic,
zero numerical \(bw\)-pools, true \(F_4=U_f\), and
\(h=e=2\) with two genuinely mismatched fixed proper
shared heads. A genuine nongrid reverse-core clock has
two opposite nonzero ordinary copies, both forward later
than \(i_3\), the third actual proper weighted row.
We exclude \(\eta=1\), where \(\eta\) counts the actual
off-pair ordinary-zero \(d\)-live exteriors forward later
than \(i_3\). This applies to every physical placement
of both copies and the sole exterior and allows its
reflected clock to be zero. No assertion about \(\eta=0\)
or unrestricted width 19 is made.

## 1. The actual matched source

The
[original both-late tail count](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md)
gives \(i_3=12\) and the exact actual reverse prefix through
\(i_3\): the literal terminal, four individual proper
weighted raws, the two opposite weighted nongrid copies,
and one ordinary-zero \(d\)-live exterior. In particular
no other raw is erased by the calculation below. The
[short-pair exclusion](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-two-proper-complete/README.md)
also gives exactly three proper predecessors of the
second copy, but the rank proof needs only that the whole
prefix contains the specified eight raws. Label the proper
clocks \(T=(t_1,t_2,t_3,t_4)\). They are four distinct
nonendpoint roots of the fixed reflected proper Lobatto
hull. Their ordering in the formulas will be arbitrary;
their physical rows remain in their original order.

Write \(N=A^{\mathsf T}\), \(v=b\), \(y=1-c_{\rm forward}\)
and \(d=N(vy^2)-vy^3/3\).
The terminal has \(y=d=\ell=0\). If \(j,p\) are the two
copies at reflected clock \(z\), then
\(v_j=-v_p\ne0\), \(d_j+d_p\ne0\), and the nonzero
local vector \(\ell\) is supported on this actual pair
with opposite values. Thus
\[
       \kappa\coloneqq\ell_j/v_j=\ell_p/v_p\ne0,qquad
       d_j/v_j-d_p/v_p=(d_j+d_p)/v_j\ne0 .
\tag{1}
\]
At the exterior \(X\) of clock \(x\), we have
\(v_X=\ell_X=0\), \(d_X\ne0\), and \(x\notin T\cup\{z\}\).
The exterior can share the terminal's numeric clock zero.
It is still a distinct actual row. Let \(D_t=d_t/v_t\)
on the four proper weighted rows, with no nonzero
assumption yet on \(D_t\).

The goal is to use one fixed proper-clock rank test
without determining either nongrid clock or any tap.
Use the
[original grade-seven scalar comparison](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-ingress/README.md)
§1 and
[the true \(N\ell\) band](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-one-fit/README.md)
§1. For a scalar polynomial \(P\) of degree at most six
with \(P(0)=0\) the true comparator is
\[
              N(vP(y))-vIP(y)\in M_7^0=dP_4+\mathbb R\ell,
              \qquad IP(t)\coloneqq\int_0^tP(s)\,ds .
\tag{2}
\]
Also \(dP_3\subset M_6\), \(N M_6\subset M_7\), and
\(N\ell\in M_7^0\). The terminal-zero restriction is
literal: the initial reverse row has only its own
diagonal, and all inputs just used vanish there.
No comparison is promoted from numerical rank.

Set \(f(y)\coloneqq(y-z)(y-x)\) and
\(V_t\coloneqq D_t f(t)\).
Suppose \(P(0)=0\), \(\deg P\le6\), and an affine
polynomial \(\pi\) satisfies
\[
                  P(t)=-V_t\pi(t)\qquad (t\in T).
\tag{3}
\]
Then the original source
\[
                  vP(y)+d f(y)\pi(y)-P(z)\ell/\kappa
\tag{4}
\]
vanishes on the entire indicated physical prefix:
(3) applies at the proper rows; at both copies the
signed term is filtered and the other two terms cancel
using (1); at the exterior the signed term is filtered
and both other weights vanish. The terminal is zero.
All these evaluations concern actual raw inputs,
irrespective of the order of the exterior and copies.
Therefore its true advance through the whole prefix is
zero by triangularity, including the last diagonal.

Using (2), its actual advance has the form
\(vIP+dR_4+\gamma\ell\), with \(\deg R_4\le4\):
the signed input uses exactly \(dP_3\), and the
compensating local advance uses the actual \(N\ell\).
At the two copies, divide the zero output by their own
nonzero ordinary weights and subtract. The primitive
and local terms cancel; (1) earns \(R_4(z)=0\).
This does not set a high individual pure mean to zero.
At \(X\), the exact zero output and \(d_X\ne0\)
force \(R_4(x)=0\). Since the two labels are distinct,
**ordinary polynomial division** gives \(R_4=fQ_2\)
with \(\deg Q_2\le2\). At each proper raw, the true read is
\[
                       IP(t)=-V_t Q_2(t).
\tag{5}
\]

## 2. A fixed-clock rank obstruction

Let \(\Pi(y)\coloneqq\prod_{t\in T}(y-t)\). Taking
\(P=y\Pi\) and \(\pi=0\) in (3)–(5) proves that
if any proper raw had \(D_t=0\), its fixed primitive
\(I(y\Pi)(t)\) would vanish. The replay checks this
primitive nonzero at every one of the four fixed roots
in every subset; thus all \(D_t\) and \(V_t\) are nonzero.
This argument includes a signed-silent final proper raw.

For each \(t\in T\), define \(\Delta_t\coloneqq\Pi'(t)\)
and \(\lambda_t\coloneqq1/(V_t\Delta_t)\).
For every \(P\) as in (3), take the third divided
difference of \(Q_2\) in (5). The resulting actual
linear functional vanishes on that \(P\):
\[
                    \Lambda(P)\coloneqq\sum_{t\in T}\lambda_t IP(t)=0.
\tag{6}
\]
In particular it vanishes on both \(y\Pi\) and
\(y^2\Pi\). They span the complete kernel of proper
evaluation in the six-dimensional space of polynomials
of degree at most six vanishing at zero. Indeed,
any in that kernel is divisible by \(y\Pi\) and the
quotient has degree at most one. Consequently
\(\Lambda(P)=\sum_{t\in T}\mu_t P(t)\) throughout that
anchored space, where \(\mu_t=\Lambda(C_t)\) and
\[
                C_t(y)\coloneqq
                \frac{y\prod_{s\in T\setminus\{t\}}(y-s)}{t\Delta_t}
\]
is the anchored degree-four proper cardinal.
Choosing \(P\) to interpolate \(V_t\) or \(tV_t\)
on the four propers, with \(P(0)=0\) and degree at
most four, satisfies (3) with a negative constant or
negative linear \(\pi\). Hence the two necessary reads
from (6) are
\[
         \sum_{t\in T}\frac{\mu_t t^j}{\lambda_t\Delta_t}=0,
                          \qquad j=0,1 .
\tag{7}
\]
Both variable nongrid clocks disappeared. Every \(\lambda_t\)
is nonzero and no ordinary sign was assumed.

For fixed \(T\), the two already derived linear equations
\[
              \sum_t\lambda_t I(y\Pi)(t)
              =\sum_t\lambda_t I(y^2\Pi)(t)=0
\]
have a nonzero \(2\times2\) pivot on the first two
coordinates, as checked for every ordered proper
quadruple. Normalize \(\lambda_{t_3}=1\), which is
permitted by its actual nonzero value, and let
\(u=\lambda_{t_4}\) in that normalization. The two
remaining coordinates and all \(\mu_t\) are affine
polynomials of \(u\). Multiplying (7) by
\(\prod_t\lambda_t\) gives two explicit polynomials of
degree at most four. We use their **padded** \((4,4)\)
Sylvester determinant; a finite common root forces it
to vanish even at a degree drop. The normalization
excludes the direction \(\lambda_{t_3}=0\) in the
original tableau before elimination. There is no
separate projected root at infinity or unchecked
zero-rate branch.

## 3. Exact coefficient-field and finite checks

The fixed hull is
\[
                429y^6-1287y^5+1485y^4-825y^3+225y^2-27y+1 .
\]
It splits at each verified prime 202751 and 202987
into six distinct nonendpoint residues, giving an
unramified split place of the actual fixed proper
clock field. All coefficient denominators are fixed
rational primitive denominators, nonzero clock
differences and proper labels, and the indicated
linear pivot. The replay checks each needed inverse.
For every one of the 360 ordered quadruples at each
prime, every \(I(y\Pi)(t)\), the pivot, both quartic
leaders and the padded determinant are units. This
proves those exact characteristic-zero coefficients
are nonzero for each actual quadruple, by placing the
fixed clock field at either prime. The original free
parameter \(u\) does not have to be integral and is
never reduced; it is excluded by the nonzero exact
determinant. The standard mode uses cardinal
polynomials and FLINT resultants; the direct mode has
independent modular root enumeration, Gaussian ordinary
moments and null pivot, and a padded determinant by
subset expansion. Both replay all orders. No test
depends on sorted numerical order of actual stages.

Thus a physical prefix with the stated eight actual
rows and original bands cannot occur. In particular
this proves the full specified \(\eta=1\) case with
any relative position of the signed copies and the
exterior. It uses no higher pure-copy identity, no
coalescing or deleting a stage, and no extension to
an unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
