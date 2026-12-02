# An exact real 20-stage order-eleven method with a genuine degree-five reverse cofactor

This is an exact strict explicit Runge–Kutta method of **ordinary
order eleven, but not twelve**, in the
[twelve-scalar released-cubic architecture](../erk12-f8-twelve-scalar-released-cubic-ten).
It uses ten distinct nonendpoint scalar abscissae, including one
exterior real abscissa. The two actual signed old pairs and the
two scalar endpoint folds leave exactly 20 separate physical rows.
No real ERK11 or ERK12 stage bound is improved.

The construction is specified by exact rational equations, a rational
isolating box, and two further uniquely bracketed cubic roots. The
outward evaluations of the tableau and tree conditions are independent
checks, not the argument for equality. No numerical optimization or
external generated files are needed to replay it.

## Actual first six scalar labels and two released fifth reads

Use normalized reverse clock \(Y=T/a\), with physical reverse clock
\(T=1-X\). The first effective nonendpoint label is \(Y=1\), already
available as the true early Euler read at the physical \(a\). The
last scalar row \(L\) is reserved for this same true Euler profile.
The scalar origins have clock \(Y=0\). Denote
\[
   \gamma_i=g_i/g_a,\quad R_i=1/\gamma_i,\quad
   D(Y)=-[1+k(Y-1)]/2,\qquad d=\mathcal LY-Y^2/2,
\]
where \(\mathcal L\) is the normalized actual reverse primitive.
Here \(g_i\) will be the bare scalar cardinal numerator
\(\int_0^1 N(T)/(T-T_i)\,dT\) for the actual mesh, not a chosen nominal
weight. The exact cardinal attachment below establishes the
prescribed ratios.

The first four labels \(1,s,u,t\) have actual quadratic defect
values \(-1/2,H_s,H_u,H_t\), so \(\gamma_i=D(y_i)/H_i\) there.
At \(s\) its only nonorigin tap is \(s^2/2+H_s\), and this fixes
an affine \(F\) with \(F(1)=0\) making
\(\mathcal L d=R D F\) correct at both labels. At \(u\) use the true
\(Y,d\) frame; the actual \(\mathcal L Y^2-Y^3/3\) at the first
three labels specifies the degree-two cofactor \(E\).
Then pay at \(t\) with \(Y,Y^2,d\).
The checked \(E(1-1/k)\ne0\) and \(k\ne0\) imply that \(D,YD,E\)
are a basis of \(P_2=\mathbb R[Y]_{\le2}\).
These are actual original zero-nominal combinations, so \(R,YR,Y^2R\)
are genuine inputs through length three. They vanish at the
origins. The final scalar's Euler profile makes the same
representation valid there and at the genuine old nonorigin copy.
The scalar endpoint columns are silent in the reverse primitive.

Interpolate the true \(P_3\) cofactors of the reads of \(Y^3,R,YR,Y^2R\)
on \(1,s,u,t\), in addition to the known \(D,E\) for \(Y,Y^2\).
Here and below the target of a pure power \(Y^j\) includes its
nominal primitive \(Y^{j+1}/(j+1)\); nominal-zero inputs have
no continuous term. The identity for the cofactor of
\(\mathcal L d=D_0\mathcal L R+D_1\mathcal L(YR)\)
is exact: the two polynomials of degree at most three agree
on the four already paid labels, hence equal \(D F\).

There are two aliases of the actual six nonconstant input readings
on these four real donors, since their stated square donor
minor is invertible. For an alias, its original target equals
\(I(Y)-R J(Y)\) with \(\deg I\le4\), \(Y^2\mid I\), \(\deg J\le3\).
On each earlier row that alias had zero complete input, so
\(J(y_i)=\gamma_i I(y_i)\) on all four labels. The exact cross
polynomial of the two aliases therefore has degree at most
seven and is divisible by \(Y^2 E_4(Y)\), where \(E_4\) is their
four-node product. The guarded linear quotient fixes \(v\).
A guarded ratio determines \(\gamma_v\), and the cross identity
gives the other equation. At \(w\) the unique remaining alias
determines its ratio. The resulting six original feature rows
on six genuine earlier coordinates have full rank. All
pivots, ratios and clock differences used here are outward live
in the final rational parameter box, not assumptions about a
generic mesh.

Now keep the genuine quartic words and add their actual inputs
\(Y^4,Y^3R\). The latter is a clock prefix of a genuine cubic
cofactor combination. Define the two previously unprescribed
fifth cofactors \(P(Y),Q(Y)\), each of degree at most five, from
the true evaluations of \(\mathcal L Y^4-Y^5/5\) and
\(\mathcal L(Y^3R)\) on these first **six** labels. This does not
impose an extra fake action on any old history.
At the next label \(x\) with unknown \(\gamma_x\), its
six chronological taps pay the invertible quartic frame.
The two last **original** reads, for \(Y^4,Y^3R\), give two
equations; the solver does not use a projected alias in place
of either of them.

## Actual cubic cardinal attachment and exact real isolation

Write \(y_0,\ldots,y_6=1,s,u,t,v,w,x\), \(E_7(Y)=\prod_i(Y-y_i)\),
\[
   \mu_j=\sum_{i=0}^6\gamma_i y_i^j/E_7'(y_i),\qquad
   K(T)=T(T-1).
\]
Before monic normalization the remaining cubic factor \(W(T)\)
is the unique solution of the exact four by four Gram system
\[
 \int_0^1 K(T)W(T)T^j\,dT=a^j\mu_j/\mu_0,\qquad 0\le j\le3 .
\]
The higher \(j=4,5,6\) equations are three actual residuals in
the root system. The constant moment matrix is invertible
because \(-K\) has positive integral against any nonzero real
square. The degree of \(W\) is exactly three and \(\mu_0\ne0\)
on the certified box.

These seven exact moments prove the earlier cardinal ratios:
by true seven-site Lagrange interpolation,
\[
 \int_0^1 K(T)W(T)\prod_{j\ne i}(T-a y_j)\,dT
       = a^6 \gamma_i/\mu_0 .
\]
This is the bare numerator up to the same nonzero factor
\(\operatorname{lc}(W)\) at every site. To prescribe the first
remaining physical receipt \(t_1\), impose \(W(t_1)=0\).
Its actual \(\gamma\) is the true quotient numerator
\(\int K(T)\prod_i(T-a y_i)\,W(T)/(T-t_1)\,dT\) divided
by \(a^6/\mu_0\). The other two cubic roots do not enter this
ratio. Of the eight original feature equations at this
first remaining receiver, the first seven pay its seven
chronological taps, and the last is the final equation
in the root system. At each subsequent receiver all eight
features have an actual invertible earlier donor frame,
so its taps pay the exact eight targets.

The seven unknowns are \(x,\gamma_x,a,t_1,t,H_u,w\);
the other five early parameters \(s,u,H_s,H_t,k\) are
the exact decimals in \(\texttt{centers.json}\).
For the seven equations just listed, \(\texttt{bound.py}\)
encloses the true Jacobian on the closed rational
cube of radius \(10^{-220}\).
Let \(J_c\) be the rational midpoint matrix taken from
the center Jacobian enclosure. Its inverse \(R_c\)
is computed over the rationals. It verifies
\[
 \|R_c f(c)\|_\infty<10^{-260},\qquad
 \sup_z\|I-R_c\,Df(z)\|_\infty<10^{-70}.
\]
Thus \(z\mapsto z-R_cf(z)\) maps the cube strictly into itself
and is a contraction. Its unique fixed point is an exact
real root of the original seven equations. All divisions,
matrix pivots and relevant clock collisions are guarded
on the whole box. Separate outward IVT and derivative tests
give the two remaining disjoint cubic roots, which are both
used after \(t_1\). The resulting 12 physical scalar abscissae
have gaps greater than \(0.013\); all scalar masses satisfy
\(0.0010<|\lambda_i|<0.7\). They are the actual Lagrange
integrals and hence integrate through degree eleven exactly.

## Literal physical tableau

There are eight rational dense-five forward rows \(A_F\),
and originally 16 reverse rows: four raw old rows and
12 scalar rows. The exact raw old rows of \(\mathcal L\)
have the two histories \(0\) and Euler from the positive
old origin. Their signed weights are \(+1,+1,-1,-1\),
and the two signed copies at each of their clocks have
exactly equal original reverse responses. The raw reverse
rows for each nontrivial scalar use their chronological
taps, plus the actual old origin to complete the row sum.
The ultimate \(L\) scalar reads only that old origin with
unit local tap, so it has the earlier Euler profile on all
original words. In particular, all iterated clocks and
primitives through length five are exact nominal powers
plus cofactor polynomials divided by \(\gamma_i\) on the
entire nonendpoint mesh. All 62 original nonconstant
reverse words are also audited directly on the raw rows.
The degrees are at most \(j-1\) through \(j=4\) and at most
five at \(j=5\).

Reverse chronology gives the physical strict suffix,
using the actual signed transpose
\(T_{ij}=a\lambda_j\,\mathcal L_{ji}/\lambda_i\), where
\(\lambda_i\) also denotes the signed weights on the raw old
rows. The input coupling is the literal \((I-TE)D_F\):
\(D_F\) decodes the eight forward derivative evaluations
to a degree-at-most-four polynomial, \(I\) evaluates its
primitive from zero and \(E\) evaluates the polynomial
on the suffix clocks. The pinned \(A_F,D_F\) are read over
the rationals at \(\theta=8/3\). The replay independently
checks their exact decoded polynomials on **all 17**
rooted child shapes through size five, the two literal
endpoint evaluations of \(D_F\), and the literal
last forward \(I_1D_F\) row.

Both scalar endpoint columns and both old negative columns
are silent in the original reverse matrix; the scalar \(L\)
column is silent too. Thus their physical rows have the
exact same attached \(I_XD_F\) row on all prior inputs
when the primal clocks coincide. The physical scalar rows
at \(X=0,1\) fold into the actual first and last forward
rows, the old negative at reverse origin folds into the
scalar there, and the old negative at \(a\) folds into \(L\).
Both incoming columns and output weights are combined at
each fold. All merges preserve strict order because the
matching row was earlier and the original rows are equal
after earlier merges, not just on a finitely selected
rooted span. The replay compares those full physical rows
and verifies 20 distinct literal retained rows and strict
lower triangularity.

## Why every ordinary condition through order eleven holds exactly

For a rooted child \(\tau\), let
\(g_\tau=|\tau|X^{|\tau|-1}/\tau!\), with \(\tau!\) the density,
and \(\rho_\tau=g_\tau-D_F\Phi_{\tau,F}\).
The physical attachment gives the incoming-state discrepancy
\((TE-I)\rho_\tau+T\epsilon_\tau\), where \(\epsilon_\tau\) is the
actual suffix derivative discrepancy. As the decoder is exact
on children of size at most five, none of those children has
a discrepancy. A node in a tree of size at most eleven cannot
have two children of size at least six. The discrepancy
therefore descends a single path. For each successive child
\(\tau_j\) on it, its pulled-back word \(W_j\) includes the
honest sibling powers. Its contribution is exactly
\[
       \sum_i\lambda_i
       [\,\rho_{\tau_j}(X_i)(L_{\rm phys}W_j)_i
          -(I_{X_i}\rho_{\tau_j})(W_j)_i\,].
\]
This follows by the actual signed transpose, and is the
[one-large-child Fubini telescope](../erk12-f8-shifted-cubic-jacobi-last-contact).
The nominal terms cancel by ordinary Fubini since their total
degree is at most the tree size minus one. Each raw signed
old pair cancels, retaining the effects of its nonzero
original source columns on the remaining scalar rows.

The successive error terms pair using
\(W_{j+1}=S L_{\rm phys}W_j\), where the honest side-power
\(S\) has degree \(m\). The paired source coefficient
\(\rho_{\tau_j}-S I_X\rho_{\tau_{j+1}}\) lies in \(KP_{3+m}\):
the highest honest terms cancel, the decoder has degree
at most four, and both endpoints vanish by the literal
forward endpoint identities. The primitive length \(\ell\)
in such a pair satisfies \(\ell+m\le5\). At the bottom
\(\rho_{\tau_j}\in KP_{n-3}\) for bottom size \(n\ge6\),
and the primitive length satisfies \(n+\ell\le11\).
The initial word is nominal; the endpoint contributions
of the remaining pairs and the bottom vanish exactly.
Consequently the cofactor of every scalar residual,
after removing \(K\), has degree at most eight, including
when \(\ell=5\) uses the genuinely elevated degree five.
The actual cardinal identity
\[
       \lambda_i K(X_i)R_i=g_a/E_{10,T}'(T_i)
\]
on the ten distinct nonendpoint nodes kills every
polynomial of degree at most eight. This proves *all*
ordinary rooted equalities through eleven from the actual
stage equations.

## Literal order-twelve failure and a concrete next release

Two independently enumerated and evaluated outward rooted
censuses each check all 3,047 conditions through order eleven.
Both also sweep all 4,766 original size-twelve trees and
certify 2,880 nonzero residuals. The first separated failure,
at \([[][][][][][[][][][][]]]\), is about
\(2.02573463484283516551240\cdot10^{-6}\).

There is a separate direct grade-five obstruction for this fixture.
Use a size-seven bush under four extra leaf siblings at its parent.
If \(\rho\) is the bottom size-seven discrepancy, then
\(\rho/K\) is monic of degree four in \(T\), because its
honest polynomial is \(X^6\) and the decoder has degree at
most four. The only possible residual here is the first
primitive on \(X^4=(1-aY)^4\). Its true degree-five cofactor
has coefficient \([Y^5]P\) after physical rescaling to \(T\).
The ten-node leading sum on degree nine is one, so this
literal order-twelve elementary weight error is exactly
\(g_a[Y^5]P\). Both independent literal evaluators corroborate
this formula and separate both factors from zero.

More generally, all length-four reverse words are obtained
at the highest length by adding five vertices above that
same size-seven bush, distributing leaves among the successive
ancestors and then expanding \(X=1-aY\). For these particular
original contexts there is no bottom size-six source; all
paired terms have primitive length plus sibling degree at
most four and are paid. Hence order twelve would force the
degree-five leading coefficients of *all* their true primitive
errors to vanish. The genuine \(Y^3R\) input is a linear
combination of such through-four words; its \([Y^5]Q\) must
vanish as well. In the current aligned old-\(a\)/\(L\),
full-cubic geometry the resulting degree-four fifth is already
excluded by the
[actual adjacent-moment obstruction](../erk12-f8-twelve-scalar-aligned-full-cubic-fifth-veto).
These statements are scoped to this architecture.

One way to change a true premise without adding a physical
stage is to retain the two silent reverse columns for the
old negative \(a\) and \(L\), but let their **reverse receiving
rows** differ. Their physical forward same-row fold still uses
only the column silence and equal clock. Keep the signed old
pair mutually equal and Euler. If the scalar cubic law
\(\mathcal Ld=R D F\) is paid with \(F(1)\ne0\), then the
genuine cubic word difference
\(\mathcal Ld-F(Y)d\) is zero on all scalars and nonzero on
the earlier old Euler coordinate, with value \(F(1)/2\).
This would be an independent old-only cubic read, absent
from the aligned hypothesis. Its actual fourth primitive
would have to pay the old-\(a\) tap as a degree-at-most-three
cofactor. This is a concrete next exact condition, not an
assumed order-twelve solution.

## Reproduce

Python 3 and python-flint. When the packet is outside the
repository, set RK_RESEARCH_DIR to its canonical research
directory to read the pinned forward source.
~~~sh
set -o pipefail
python3 -B bound.py | cmp - bound.log
python3 -B physical.py | cmp - physical.log
python3 -B trees.py | cmp - trees.log
sha256sum -c MANIFEST.sha256
~~~
