# Original single advance, blind rank four: origin and literal leakage shape

Assume an original strict width-25 ordinary order-sixteen
tableau over a field with \(16!\ne0\), with
\(f_8=10,\ f_7\in\{7,8\},\ f_5=5,\ f_6=6\), positive fifth
fit, precisely fifteen physical seed rows at fifteen
distinct labels, and blind rank four. The actual quartic
pair has exactly five distinct physical contrasts. The
original physical origin is in contrast, and any
surviving forward leakage is a single blind-clock
functional with the explicit physical shape below.
Zero leakage is excluded over every paid field.
Nonzero leakage is **not** excluded by this packet.

## 1. Removing an earlier seed-origin exceptional value

The
[lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
supplies the full actual grade-eight reflected band,
an original quartic/tertiary pair \((Q_\ast,P_\ast)\),
and at least five numerical contrasts. The exact
\(15+4+5+1=25\) physical count leaves five distinct
contrast rows, and every row is either seed, blind,
contrast or terminal. The original origin cannot be
blind or terminal.

If the original origin were seed, \(y_o=1\) and
purity of the column producing the pair would give
\(Q_\ast(1)=P_\ast(1)=0\). Divide both polynomials
by \(Y-1\), obtaining nonzero first polynomial
\(\widetilde Q\) of degree at most three and
partner \(\widetilde P\) of degree at most two.
The new physical contrast
\[
                       \widetilde V=yb\widetilde Q(y)
                                             -d\widetilde P(y)
\]
vanishes on every seed except the unique physical
seed at \(y=1\), which is \(o\). At each old contrast
the clock differs from \(y=1\) (the old \(Q_\ast(1)\)
vanishes), so its new value is the old nonzero value
divided by \(y_i-1\). Blind and terminal values stay
zero. The only possible **extra** nonzero value is
therefore the original, physically first seed
origin. It is not used as a reverse receiver.

The two latest different chronological contrast
clocks are still paid live zero-seed receivers.
For any \(R\) of degree at most two the genuine
reverse discrepancy of \(R(y)\widetilde V\)
is in \(E_8^\perp\): its two primitive inputs have
degrees at most six and four, as in Sections 3–4 of
the [paid cubic ingress](../erk16-paid-physical-weak-ingress/README.md).
This identity is a calculation on the displayed
polynomial contrast; it does **not** require a
global pure fit at \(o\) after division. The possible
extra physical origin support is earlier than both
reverse receivers and enters neither of their
strict reads. The two receivers therefore give
exactly the three first and two masked cubic
equations, which are inconsistent. Hence the
original origin is a genuine contrast with forward
clock zero. Let \(u,a,h,z\), in physical order,
be the four other contrast clocks; they are
distinct and outside \(\{0,1\}\).

## 2. The actual missing blind direction

Write \(U=F_5\cap\mathcal H\). The single sixth
advance gives rank-two fit, \(U=F_6\cap\mathcal H\)
of dimension three, and \(C\)-invariance of \(U\).
The genuine fifth paired head is spanned by
\((Q_\ast,P_\ast)\) and its literal \(Y\) multiple.
At most one of these directions is possible in
\(F_4\), by its true first-clock refund in both
polynomials. Specifically the bounds there are
\((4,3)\), and some degree of \((Q_\ast,P_\ast)\)
is saturated by the paid cubic veto. The true
two-clock refund likewise gives only zero fits
in \(F_3\), so \(F_3\subseteq U\). These refunds
compare original coordinate fits on the fifteen
distinct seed labels, at degree at most seven.

If \(f_4=3\) then \(f_3=2\) by strict growth and the
nonzero original quadratic defect. Clock stability
of \(F_3\) would cost a two-dimensional outgoing
gain into \(F_4\). If it is not stable, the one
step gives \(F_4=F_3+CF_3\subseteq U\), hence
\(F_4=U\) is stable and the paid two-dimensional
incoming gain gives the same contradiction.
Therefore \(f_4=4\), its fit line is actually
present in \(F_4\), and \(U\subset F_4\).
This argument uses the dimension of \(U\), not the
larger dimension four of the blind carrier.
Choose a genuine \(w\in F_4\) giving the same
quartic pair, and set \(q(X)=Q_\ast(1-X)\),
\(\theta=q(c)-w\).

Let \(\ell:\mathcal H\longrightarrow K\) have
kernel \(U\), and choose \(g_\ast\in\mathcal H\)
with \(\ell(g_\ast)=1\). On the one-dimensional
\(C\)-quotient the action is a scalar \(\alpha\).
For each physical blind \(g\), use
\(h_g=e_g-(b_g/b_t)e_t\), a genuine basis of
\(\mathcal H\). This vector is a \(C\)-eigenvector
of eigenvalue \(c_g\): when its compensation is
nonzero, \(y_gb_g=0\) forces \(c_g=c_t=1\).
Thus
\[
                   \ell(h_g)\ne0\quad\Longrightarrow\quad c_g=\alpha.
\]
At an original contrast receiver \(i\), \(A U\) is
in \(F_5\) and vanishes, so the row functional
\(v\mapsto (Av)_i\) on \(\mathcal H\) is
\(\lambda_i\ell\), where \(\lambda_i=(Ag_\ast)_i\).
Since \(A e_t=0\), this gives the exact individual
tap \(A_{ig}=\lambda_i\ell(h_g)\) for every blind
coordinate. The origin has \(\lambda_o=0\).

Take the unique \(b\)-compensated \(v_G\in\mathcal H\)
whose blind values equal those of \(\theta\), and put
\(\sigma=\ell(v_G)\). Apart from contrast support,
\(\theta\) has only blind or terminal support. For
\(\deg R\le2\) the true primitive correction
\(A(R(c)\theta)-J(Rq)(c)\) belongs to \(F_7\), since
\(w\in F_4\) and \(\deg(Rq)\le6\). In the three
usual forward stops the earlier physical contrast
terms are killed by the masks. The only possible
read is then the compensated blind read (the
terminal never contributes), which is exactly
\(\lambda_i R(\alpha)\sigma\). Thus
\[
\begin{split}
 I_{0,u}(Xq)&=\lambda_u\alpha\sigma,\\
 I_{0,u}(X^2q)&=\lambda_u\alpha^2\sigma,\\
 I_{0,a}(X(X-u)q)&=\lambda_a\alpha(\alpha-u)\sigma .
\end{split}
\]
The original reverse and global equations are the
usual all-paid weak-five equations, unchanged.
In particular if \(\alpha=0\), or \(\sigma=0\), or
\(\lambda\) is zero on all contrast rows, the
[complete paid weak-five exit](../erk16-paid-reflected-rank-two-fourth-mask/README.md)
excludes the chart. In a surviving chart all
three corresponding nonvanishing guards hold.

## 3. The individual causal debit and its paid coefficients

For \(f_7=8\) the
[seventh-fit cap](../erk16-width25-fifteen-seed-seventh-fit/README.md)
puts \(\mathcal H\subseteq F_7\), so \(Ag_\ast\in F_8\).
Pair its original pure column against the two
parts of \(R(y)V\), with \(V=ybQ_\ast(y)-dP_\ast(y)\)
and \(\deg R\le2\). The ordinary output sum has
maximum grade \(8+1+4+2=15\), and the other part
uses the original seed at grade \(8+3+2=13\).
Thus \(\sum_i \lambda_i V_i R(y_i)=0\).
The origin term vanishes. Let \(Z_4\) be the
monic hull of \(u,a,h,z\). The three Vandermonde
moments on these four distinct roots give exactly
\[
                  \lambda_i V_i=\frac{\kappa}{Z_4'(c_i)}
                       \quad(i\text{ a nonorigin contrast}),
\]
where all four denominators and \(V_i\) are
nonzero. This is the usual Lagrange leading
coefficient identity on four labels, and does
not assume signs. If the contrast leakage is
nonzero then \(\kappa\ne0\), so **all four**
original nonorigin receivers have nonzero
\(\lambda_i\). In particular for every physical
blind \(g\) with \(\ell(h_g)\ne0\), the actual
coefficient \(A_{u,g}\ne0\) forces \(g\) strictly
before the first nonorigin contrast \(u\).
There is no claim about other blind coordinates.
Eliminating the one scalar blind term also gives
the necessary two-stop ratio
\[
 V_a Z_4'(a)\,I_{0,a}(X(X-u)q)
       = V_u Z_4'(u)\,I_{0,u}(X(X-u)q).
\]
Here subscripts \(u,a\) denote the actual rows;
the equation uses no grouping of them.

Still at \(f_7=8\), all \(b_g=0\) individually
because their compensated axes are in \(F_7\)
and vanish at the live terminal. Hence
\(v_G(t)=0\). The fully stripped \(\theta-v_G\)
has literal support on the five contrasts and the
terminal, with value \(q(1)\) there. Its first
three scalar marks are in \(E_7\): the scalar
and \(F_4\) parts are truly paid, and
\(C^j v_G\in\mathcal H\subset F_7\). Pair them
and the unmarked column against \(Ag_\ast\in F_8\)
at ordinary size sixteen. If \(q(1)\lambda_t=0\),
these four moments isolate the four original
nonorigin contrast coordinates individually,
contradicting \(\kappa\ne0\). Consequently
\(q(1)\lambda_t\ne0\) in that leaking case.

For \(f_7=7\), the full band and origin-anchored
scalar argument in the census still give
\(\mathcal H\subseteq F_8\), so \(Ag_\ast\in F_9\).
The same contrast pairing now pays only
\(\deg R\le1\). The two moments on the four
nonorigin contrast labels give instead
\[
             \lambda_i V_i=\frac{\kappa+\kappa'c_i}{Z_4'(c_i)} .
\]
Hence at least three of the four have nonzero
\(\lambda_i\) in the leaking case. Each blind
coordinate with nonzero \(\ell(h_g)\) must
individually precede each of those nonzero
receivers. At this seventh rank the first
receiver \(u\) may be the single missing one;
no claim that all active blind coordinates
precede \(u\) is made without \(\lambda_u\ne0\).
No further order is used in either case.
