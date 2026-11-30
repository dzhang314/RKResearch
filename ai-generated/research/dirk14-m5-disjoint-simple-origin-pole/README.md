# Real DIRK14 disjoint affine short fourth: no active simple pole at the literal origin clock

**Scope.** The same real ordinary width-19 order-14,
\(C(2)\), literal-terminal-one full-\(E_{11}\) \(M_5\) entry,
\((k,z_{\rm core})=(2,1), f_5=3\), nonzero numerical \(q\)-pools,
actual local nonzero \(h=\mu H\) and \(Hw=0\).
Take the nonconstant fourth factor \(L=x\) after scaling,
with an **active** head at numerical 0 and simple
\(P=xQ,\ Q(0)\ne0\). Both \(M_4\) flags are excluded.
This is not the separate double-root result; in particular the
physical nonzero \(w\)-amplitudes at clock 0 are allowed to vary.
It does not exclude simple poles at other numerical clocks.

## 1. The quartic proper-clean ratios remain fixed

The [short-fourth reduction](../dirk14-m5-disjoint-local-short-fourth/README.md)
gives \(bw\in U_r\), exactly eight numerical head clocks with monic
hull \(K\), and true \(v=xw,\ v^2=wP,\ \Delta=x^2G+SP=T K\),
\(\deg T\le1\). The literal terminal relation on an active head
at numerical zero forces \(S(0)=0\): that stage is not the
terminal, \(G(0)=0\), and the cubic mask clock \(\tau\) is nonzero.
The latter is the first nonzero forward clock, so \(H=0\)
everywhere at the pole. If \(\Delta\equiv0\), the simple active
multiplicity in the
[quintic identity reduction](../dirk14-m5-disjoint-identity-quintic/README.md),
§§1–2, gives a true clean quintic divisor \(P\mid G\) with \(P(0)=0\),
which is already excluded there by its fixed first-proper
primitive test. In the remaining case \(x^2\mid\Delta\), and
\(x\) is a simple factor of \(K\). Therefore
\[
                  T=tx,\quad t\ne0,\qquad xG+SQ=tK.
\]
The last identity implies \(Q,G\) are coprime: at a common
root other than zero there would be an actual head, yet
\(v=Q=0\) despite \(v=xw\ne0\); zero is not a root of \(Q\).

All nonzero head clocks have the single nonzero amplitude
\(w=Q(c)/c\). The exact localized terminal and seven paid signed
\(qw\) moments give, as in the previous reduction,
\[
             {\cal C}_q=\frac{\eta x}{QK}-\frac{\eta t}{QG},
                  \qquad (qw)_{\rm pool}(\xi)=\eta/K'(\xi),
                  \quad\eta\ne0.
\]
At any proper fixed clean root \(r\), if there is a coincident
head, its exact \(q\)-class sum equals the residue of the first
term, since its \(w=Q(r)/r\). Therefore every proper clean has
\(W_{\rm clean}(r)=-\eta t/[Q(r)G'(r)]\ne0\).
No assertion about an ordinary \(q\) **class sum** at the
nonconstant-amplitude origin pole is made in this calculation.

The actual grade-four \(\Theta_Q=Q(c)-v-Q(\tau)H\) is constant
\(Q(c)\) on literal clean rows. Its only possible nonzero
nonclean values are on head rows at clock zero. Every one of
the first, second, and third true forward nodal inputs in the
short-fourth reduction, §5, contains a factor \(C\), which
kills every such physical value. Hence their literal prefix
hypotheses hold regardless of where the pole rows occur.
The five forward contacts fix the projective quartic cofactor
\(Q\); their cubic minor is nonzero. The matched reverse flag
has its previous grade-nine refund. In the unmatched case the
only possible local escape clock is
\(\sigma\in\{0,\text{first three forward proper clean clocks}\}\).
Here there is a literal clean row at all eight fixed knots:
at 0 use the original literal origin, and at every other
fixed clock the single-amplitude head and mask ordinary class
sums are zero, so the positive Lobatto pool requires a
literal clean class.

## 2. The zero-clock block needs two true trace pivots

In reversed physical order, use the usual rightmost
class-sum projection at all nonzero clock labels and on
the mask. At numerical \(c=0\) the local trace of
\(B_\infty=\operatorname{Ann}U_r\) is exactly
\(\operatorname{span}(1,w)\), with arbitrary raw amplitudes.
Use the literal forward origin \(o\), \(w_o=0\), as one pivot:
it is the last reverse row of the entire tableau. Use as the
other pivot the **last actual reverse** row \(*\) on this block
with \(w_*\ne0\). On a column covector \(z\) supported on the
zero-clock block define
\[
       \pi_*(z)=\sum_i z_i w_i/w_*,\qquad
       \pi_o(z)=\sum_i z_i-\pi_*(z).
\]
For each raw coordinate these coefficients attach only to
same-or-later reverse representatives: any nonzero weight
toward \(*\) comes from a row with \(w_i\ne0\), which is
not later than that pivot; \(o\) is absolutely last. This
proves the required lower-triangular \(N'=\pi N E\) after
insertion \(E\) at the retained pivots. It also proves
\(\pi E=I\), \(\ker\pi=U_r\), and clock commutation, since
these two coordinates are just an invertible decode of the
true local reads against \(1,w\). There is no folding of
unequal physical amplitudes into one naive class sum.

The retained \(*\) channel is ordinary silent:
\(\beta_*=(bw)_{\rm pool}(0)/w_*=0\).
It is \(q\)-live, since
\(W_*=(qw)_{\rm pool}(0)/w_*=\eta/[K'(0)w_*]\ne0\).
The ordinary origin mass \(\beta_o>0\) is at the original
literal origin, retained **last** in reverse order. The true
terminal and mask are \(W\)-silent. At off-pole heads the
retained class \(W\) is also nonzero by its unique nonzero
amplitude and the same barycentric \(qw\) pools.
The inserted \(\widehat\beta=E\beta\) is the weighted first
real clean representative at every fixed node, including
the literal origin; thus \(b-E\beta\in U_r\) exactly as in
the actual unmatched correction. Nothing requires the
raw ordinary weight on a pole copy to vanish.

## 3. The independent reverse fourth gate applies unchanged

For the six proper clean reflected clocks
\(y_1,\ldots,y_6\) in retained order, their exact ratios
\(V_i=\beta_i/W_i\) are the same fixed cofactor ratios as in the
[reverse fourth proof](../dirk14-m5-disjoint-quartic-reverse-fourth/README.md),
up to a common nonzero scale. The local correction clock
\(u=1-\sigma\) belongs to \(\{1,y_4,y_5,y_6\}\).
The literal \(d\) is supported at one clock and \(Nd\) projects to
a constant \(W\) multiple. For the same nodal polynomials
\(p_j=y(y-u)\prod_{i=1}^j(y-y_i)\), \(j=3,4\),
the other actual local \(e\)-correction is killed by \(p_j(u)=0\).
Generalized trace projection still kills precisely \(U_r\)
and commutes with clocks, so the true degree-five and degree-six
primitive errors project to the very same quadratic and cubic
\(W\)-multipliers. Their fixed Sylvester guards exclude every
\(W\)-live, zero-ordinary head channel before the fourth clean,
including the retained \(*\) channel at reflected \(y=1\).
The ordinary origin \(\beta_o\), also at \(y=1\) but a different
retained coordinate, is after all six proper clean rows by
physical chronology.

The mixed read of \(W\) and anchored \(\beta p\) at the first
four clean rows is therefore literal after projection.
Both caps remain \(W\mathcal P_2\) since \(N U_r\subset M_6\).
Its exact nonzero third divided difference gives the same
contradiction. The certificate needs no new polynomial
computation, no division at the zero pole, and no assumption
about equality of its nonzero amplitudes.

## Replay

~~~sh
bash replay.sh
lean -j1 SimpleOriginPole.lean
sha256sum -c SHA256SUMS
~~~

The shell byte-pins and reruns the preceding reverse-fourth
certificate, including the fixed chronology and mixed-read gates.
The module checks the exact two-coordinate decode. The genuine
row selection, chronology, grade caps and local terminal logic
are mathematical, not a whole-tableau native theorem.
