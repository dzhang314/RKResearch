# A genuine F11 rank release, with a first-sensor Radau obstruction

This is a different stage-saving geometry from the rough-five
splices. The forward decoder is true all the way through tree
size six, so **no product of two source errors can occur**
through order twelve. Seven scalar sites and four old reverse
donors, with the two usual forward folds, would give
\(11+8+7-4-2=20\) physical stages. The exact released forward
head really supplies a size-seven truthful scalar site.
Nevertheless the specified single-sensor continuation cannot
have ordinary order twelve. This does not exclude other
forward banks, more than one earlier effective observer, or
arbitrary 20-stage tableaux.

## Actual forward release

Use the literal first nine rows \(F_9\) and the degree-four
decoder \(D_4\) of the [exact 21-stage upper bound](../erk12-twenty-one-real/README.md).
These are the standard old seven-stage ordinary-six tableau,
its actual output row at 1, and its actual midpoint row at
\(m=1/2\). The forward mean read is the original ordinary-six
output \(b_F\). The cubic decoder \(D_3\) used for the midpoint
has both endpoints, zeroth and first moments in common with
\(D_4\). Their difference on arbitrary data is a multiple of
\(X(X-1)(X^2-X+1/5)\), whose half-interval primitive vanishes.
Thus the actual midpoint row is \(I_mD_4\) as a linear read,
not only on the low-order trees.

The actual size-six discrepancies on those nine stages have
span
\[
 U_6=\langle h_0,h_1\rangle,\qquad
 h_0=X(X-1)(2X-1),\quad h_1=h_0(2X-1)^2 .
\]
Write \(J(X)=X(1-X)\) and \(I_x=\int_0^x\). Their primitives are
\(I_X h_0=J^2/2\) and \(I_Xh_1=J^2/2-4J^3/3\).

With a nonmidpoint Lobatto interior site \(b\in(0,1)\),
choose either real \(a\) with \(J(a)=2J(b)/3\). They are distinct
strict interior points, different from \(m,b\), with \(a+b\ne1\).
Append the actual rows
\[
 A_{10}= I_aD_4,\qquad
 A_{11}= I_bD_4+s(E_{10}-E_aD_4),\qquad
 s=I_b h_0/h_0(a).
\]
The last contrast is zero on every original derivative input
through size five, since row 10 is true through derivative
size six. These are strict rows with clocks \(a,b\). On
a size-six input with actual discrepancy \(h\in U_6\), the
size-seven unary output discrepancy at row 11 is
\(I_bh-s h(a)\). It is zero for both basis polynomials:
\(I_bh_1/I_bh_0=1-(8/3)J(b)=(2a-1)^2\).
For a nonunary seven every input child has size at most five,
and correctness at \(b\) already follows from the lower
decoder. Hence row 11 is a genuine derivative evaluation
through seven.

Use \(D_5\) of degree at most five with actual data at
\(0,1,m,a,b\) and the mean \(b_F\). Those five point reads
are true through size six, as is that mean. The decoder
is nonsingular: their nodal quintic is
\(N(X)=X(X-1)(X-m)(X-a)(X-b)\), with
\(I_1N=(a+b-1)/120\ne0\). Thus the whole 11-row head
actually decodes every original derivative through size six.

## The exact four-dimensional size-seven span

For a true \(t\), put
\(\rho_t=|t|X^{|t|-1}/\gamma_t-D_5\Phi_{t,F}\).
At size seven every such polynomial is zero at \(0,1,b\).
For nonunaries it also vanishes at \(m,a\). These
nonunary profiles span \(N\,\mathbb R[X]_{\le1}\):
the size-seven bush has leading coefficient 1 and mean
error \(-1/1512\) on the actual old \(b_F\); the root
with three leaves and a size-three bush child has leading
coefficient \(1/3\) and mean error \(-1/1890\). Their
normalized means disagree (\(-1/3240\) after subtraction).
Since \(I_1N\ne0\), the two actual residuals are independent.

For the unary size-seven trees the two actual residue
vectors on \(m,a\) span both coordinates: they are
\((I_m h_j,I_a h_j)\) for \(j=0,1\). Both \(I h_0\)
entries are nonzero and the ratios
\(I_x h_1/I_x h_0=1-(8/3)J(x)\) differ there.
Thus the span of **all genuine size-seven sources** is
\[
                 U_7=X(X-1)(X-b)\mathbb R[X]_{\le3}.        \tag{1}
\]
In particular their values on the other four Lobatto
interior sites are independently prescribable. No extrapolation
from the scalar labels or generic rank is used.

## Exact reverse hypotheses and literal folds

Take four old strictly explicit reverse rows with clocks
among the seven Lobatto nodes in reverse coordinates.
Use a quadratic decoder \(D_R\) that is true on actual
words through length two in the reverse primitive \(L\)
and clock multiplication \(Y\). Its physical origin is
row 1. No assumption of an old RK3 output, truthful
old endpoint at 1, or generic old distinctness is needed.
Use two signed copies of each old raw row with exactly
the same incoming row, weights \(M_r,-M_r\) with \(M_r\ne0\),
and the usual reciprocal scalar corrections into matched
copies. Scalar rows are \(I_yD_R\) plus arbitrary strict
linear combinations of earlier scalar innovations
(their actual read minus the decoder evaluation), with
the matched signed differences added to preserve folding.
Scalar clocks \(0,1\) in primal coordinates do not transmit,
but may receive. Use the exact signed transpose and
\((I-TE)D_5\) forward attachment.

For any negative old donor its reverse column divided by
\(-M_r\) is the matched scalar column divided by its nonzero
scalar mass. This gives equality of their **actual transposed
rows**, including the forward attachments, hence four
physical folds. The two nontransmitting scalar endpoint
columns have no later taps, so their primal rows are
\(I_0D_5=0\) and \(I_1D_5=b_F\), literal rows of \(F_{11}\).
These are the two other physical folds in the stage count.
The truthful site \(b\) is **not** folded with the forward
block; its ability to transmit is allowed. All proof
steps can be done before any literal fold.

Seven distinct scalar sites containing both endpoints
and exact through scalar degree eleven are the seven
Lobatto sites. To see uniqueness, extract \(X(X-1)\)
from the degree-seven nodal polynomial; exactness makes
the remaining monic quintic the orthogonal polynomial
\(G_5\) for \(X(1-X)dX\). Positivity of the weighted polynomial
Gram matrix gives uniqueness. Both primal and reverse
versions of this mesh coincide by reflection.

## What the two genuine reverse debts force

For a forward source of size seven, each child has size
at most six. Its suffix derivative is ideal. Each of the
ordinary tests with three reverse word operations above
its unary parent has total size eleven. A clock-prefix
of that word adds a leaf at the first parent, gives one
extra operation at size twelve, and skips the intervening
unary size-eight source. Any other source then has
reverse word length at most two, already true on the
scalar sites. There is only one possible error child per
product: two would require \(1+7+7>12\).
The exact signed transpose and Fubini therefore give
\[
        \sum_i\lambda_i\rho_t(x_i)\,\delta_i(\sigma)=0
\]
for each such \(t\) and for every old polynomial discrepancy
\(\sigma=w-D_R W_\mathrm{old}\) of an actual length-three
word \(W\), or of its leading-clock-prefixed length-four
word. The clock letter \(X=1-Y\) can be replaced by \(Y\)
using the exact shorter test. Both types have nominal
scalar **values**; their primitive defects are
\(\delta_i(\sigma)=-I_{y_i}\sigma+
\sum_{j<i}\Gamma_{ij}\sigma(y_j)\).
The two old signed copies cancel in all these linear
tests as their genuine word and primitive values agree.
The integrand degrees in the nominal Fubini comparison
are at most eleven.

All scalar weights are live. Equation (1) forces
\(\delta_i(\sigma)=0\) separately at each of the four
interior sites other than \(b\). At the first such site,
of reverse clock \(y\), the only possible earlier
nonendpoint innovation is the site \(\eta=1-b\);
set its tap \(\gamma=0\) if absent. Thus the actual
four-coordinate row
\[
                     \beta=(I_y-\gamma E_\eta)D_R
\]
pays the nominal \(I_y-\gamma E_\eta\) on all the
specified old words (and on the actual shorter words by
the lower decoder). Let \(c=L\mathbf1\), \(C=\operatorname{diag}(c)\)
on the old rows, and \(e=Lc-c^2/2\). The observations include
the true clock powers through four, and the actual zero-model
words
\[
  e,\ Ce,\ C^2 e,\quad Le,\ CLe .
\]
Here \(e\) is the difference of two actual length-two
words; \(Ce,Le\) are length three, and \(C^2e,CLe\)
are the stipulated clock prefixes at length four.
Consequently the augmented scalar weights \(\beta\)
and \(\gamma\) at \(\eta\) integrate degree four on
\([0,y]\), while
\[
            \beta C^j e=0\ (0\le j\le2),\qquad
            \beta C^j Le=0\ (0\le j\le1).                   \tag{2}
\]

## Exact repeated-clock guard and the forbidden Radau ratios

The four columns \(1,c,c^2,e\) must be independent:
\(D_R\) is exact on the three model powers and annihilates
\(e\), which is nonzero for a strict useful old tableau.
More explicitly a first nonzero old clock has nonzero
quadratic residual because all earlier clocks are zero.
Thus a literal duplicate is impossible under this
four-column rank condition; in particular the second
clock \(a_R=c_2\ne0\). There are at least three distinct
old scalar labels including 0. Raw rows 2 and 3 have
\[
                 e_2=-a_R^2/2,\qquad
                 (Le)_3=L_{32}e_2 .
\]
If \(c_3\ne0\) and \(e_3=0\), then
\(L_{32}a_R=c_3^2/2\ne0\), so \((Le)_3\ne0\).

With three distinct nonzero old clocks, (2) first
kills \(\beta_i e_i\) at all three by Vandermonde,
since origin has \(e=0\). It kills raw weight 2 because
\(e_2\ne0\). The two \(Le\) equations then similarly
kill each individual live \(Le\) at raw 3 and 4.
A live raw 3 would have both \(e_3=(Le)_3=0\), impossible.
Only raw 4 can carry an effective nonzero old clock.

With exactly two distinct nonzero old labels \(a_R,d_R\),
the first three equations of (2) kill the *grouped*
defect at each label (including zero). If zero is the
repeated label, raw 2 is a singleton and its weight
vanishes, leaving at most one nonzero old label.
If \(d_R\) is the repeated nonzero label, the same is
true. If \(a_R\) repeats, the only orders are
\((0,a_R,a_R,d_R)\) and \((0,a_R,d_R,a_R)\). There is
only the original zero row, with \(Le=0\), so the two
\(Le\) tests kill each nonzero label's grouped \(Le\).
In the first order \(L_{32}\ne0\) by absence of a
duplicate, so the grouped \(Le\) at \(a_R\) kills
raw 3, then its grouped \(e\) kills raw 2. In the
second order the singleton at raw 3 cannot be live
since its true \(e,Le\) would both be zero at a
nonzero clock. Thus once more at most one nonzero
effective old label remains. These cases are exhaustive,
without positivity assumptions on the old masses.

The augmented exact scalar rule from (2) is therefore
supported on \(0,d,\eta\) with at most one effective
nonzero old label \(d\). Fewer than two distinct
nonzero active labels are impossible: integrate a
nonzero polynomial \(X(X-d)^2\) vanishing on such a
support over \(0<y<1\) (if necessary choose a spurious
\(d\)). Hence both nonzero labels are present and
different. The integrals of \(X(X-d)(X-\eta)\) and its
\(X\)-multiple on \([0,y]\) must vanish. Scaling by
\(y\) fixes their monic nonzero factor as
\(Z^2-6Z/5+3/10\). In particular
\[
                  10\eta^2-12\eta y+3y^2=0 .
\]
But both \(y,\eta\) are interior roots of \(G_5\).
The exact resultant in \(\eta\) of this equation
and \(G_5(\eta)\) is coprime to \(G_5(y)\).
Thus **no** such pair exists, including the closest
or reflected pair. This closes the stated single-sensor
chart for all actual quadratic old decoders, not merely
the conventional RK3 one. It does not cover a second
effective earlier transmitting site or a different
forward grade-seven source space.

Run `python3 -B verify.py && sha256sum -c MANIFEST.sha256`
with Python 3 and SymPy. The replay checks the original
rational \(F_9\) conditions, exact forward source ranks,
primitive and nonsingularity identities, the Radau factor,
and the characteristic-zero Lobatto ratio resultant.
The positive rank release is a true dense-six head with a
truthful last stage through seven, **not** an order-twelve
tableau.
