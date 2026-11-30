# Exact first Beta ten on the shorter virtual order-five head

This packet gives a **strict 19-stage real algebraic array**
with an actual first-Beta row \(p\) paying all **1,205
rooted conditions through size ten**, and all **572 flat
conditions through size eleven**. The first new ordinary
weight is zero, with a nonzero literal outgoing tap; the
origin and all nine other ordinary weights are live.
A distinct early \(\Theta\) is actually null through ten,
and the terminal-dead carrier \(R\) is actually null
through eight. Both \(p\) and \(\Theta\) have different
exact size-eleven failures. This is **not** a first-Beta
eleven or ordinary order-twelve construction, and does
not change the checked real ERK12 upper 21.

This family uses **three** rather than four affine rows,
so it has a larger physical scalar pool than the
[order-five first-dead closure](../erk12-beta-virtual-five-first-dead-closure/README.md).
The rational [four-family first-Beta-nine
fixture](../erk12-beta-virtual-five-first-dead/README.md)
is preserved unchanged.

## Actual eleven-row prefix, then one true missing donor

Use normalized physical \(F_\bullet=\mathbf1\) and
\(F_{[t_j]}=\prod_j |t_j|AF_{t_j}\), and
\(\ell_1 f=\int_0^1(1-X)f(X)\,dX\).
The first six physical rows are the fixed scaled
Fehlberg bank with scale \(e=11/20\), and strict
truthful output rows \(L_4,B_5\) on those six donors.
Make only three family rows \(L+t(B-L)\), at
\(t=0,-1,2\). Their common clock is \(e\).
The virtual physical input at parameter \(t=1\)
would be \(B\). Interpolation at this parameter
on all parameter quadratics uses weights
\((1,-1/3,1/3)\), all nonzero.

Row 10 is the unpaid \(x=3/20\), using the exact
through-four primitive solve; row 11 is
\[
 y=x+\frac{x(x-e)}{2(2x-e)}=27/100 ,
\]
using the exact through-five solve. The same old-zero
nominal relation as in the four-family packet has
primitive \(X^2(X-e)^2(X-y)\). This checks the actual
missing compatibility at \(y\) before the through-five
rank rises to nine.
Another old-zero relation gives the nonzero actual tap
\(A_{11,10}=11907/62500\).
All later rows initially use a polynomial row of
degree at most five on those first eleven donors,
exact through child size five, interpolating the
literal \(B\) at \(e\) and the actual \(y\) row at \(y\).
No control below changes actual primitives through
child size five.

The eleven live scalar coordinates, including the
origin and the virtual family position, are
\[
 (0,e,y,z_1,z_2,z_3,w,d,a,b,1)
 = (0,11/20,27/100,1/12,21/50,67/100,
        18/25,d,4/5,22/25,1).
\]
These are ordered physically; there is no claim of
monotone clock values. The only dead ordinary \(x\)
precedes \(y\). All scalar masses are the literal
\(\ell_1\) cardinals of the eleven nodes, so they
are automatically exact through degree ten.
The family scalar mass is split in the three
interpolation proportions above. This represents
\(B\) on every rooted profile through size fifteen,
because the first nonconstant primitive factor in
\(t\) requires a child of size five. The three-node
parameter barycentric row \(\Theta\), supported on
the three early physical rows, kills every affine
parameter profile and satisfies \(\Theta A=0\).
It is therefore actually null through size ten
(the first square occurs through size eleven).

The physical through-six donor ranks at widths
9, 11, 12, 13, 14 are exactly \(8,10,11,12,13\).
Adjoining the six formal nominal coefficients to the
width-11 data gives rank thirteen. The width-14
physical data already have that full combined rank.
Thus actual \(\mathcal V_6\) is determined through
physical donor 14, and its kernel on the first
thirteen physical coordinates is precisely a
one-dimensional actual state with nominal polynomial
\[
                      f_5=X(X-e)(X-y)(X-z_1)(X-z_2).
\]
This kernel uses raw physical inputs, including the
unpaid \(x\) and three affine-family values.
On its nonzero physical suffix its entries are
\(f_5(c_i)\) by actual local truth. These ranks and
the polynomial read are checked exactly in
[literal10.py](literal10.py).

## Four full physical adjoints

Write
\(T_{j+1}(X)=\int_X^1(1-t)t^j\,dt/(1-X)\).
The true target vector equations are
\[
 \begin{split}
 p A&=pT_1(C),&
 p C A&=pT_2(C)+R,\\
 p C^2 A&=pT_3(C)+R U(C),&
 R A&=R P(C)
 \end{split}
\]
with \(U,P\) affine. If \(N\) is the eleven-node scalar
nodal, use the exact carrier weights
\[
       R_i=\kappa(c_i-1)\bigl(1+k(c_i-b)\bigr)/N'(c_i) .
\]
The family weight again uses virtual interpolation.
This row annihilates scalar powers through degree
seven. Put \(\rho_i=R_i/p_i\) on the live scalar
positions, and fix \(\kappa\) so
\(\rho_b=T_1(b)-T_2(b)=(1-b)^2/3\).
In particular the actual last carrier weight is zero.

For a live late donor \(j\), use normalized actual
taps \(p_i A_{ij}/p_j\) on strictly later physical
receivers \(i\). The four receiver rows are
\((1,c_i,c_i^2,\rho_i)\); their required right sides
are respectively \(T_1,\ T_2+\rho,\ T_3+\rho U,\ \rho P\)
at the donor clock. At the final donor \(1\) all
targets vanish. At \(b\) the sole receiver is \(1\),
so \(U(b)=(T_1(b)-T_3(b))/\rho_b\) and \(P(b)=0\).
At \(a\), the first two targets uniquely determine
the actual two taps to \(b,1\); the remaining two
determine \(U(a),P(a)\). This fixes both affine
polynomials. At \(d\) the first three targets determine
the true three taps to \(a,b,1\).
The fourth receipt there is the first exact scalar
gate of [gate.py](gate.py).
All earlier physical columns have access to the full
four later receivers \(d,a,b,1\), and their literal
\(4\times4\) matrix is invertible on the real box.

The full changes have zero actual read on every
through-five operand. Indeed the differences between
targets and baseline, tested on these operands,
vanish by ordinary scalar truth, virtual family
truth, and the carrier's scalar null moments.
All changes are on the same four last receivers.
Their invertible physical matrix therefore makes
each individual row change annihilate all the
actual through-five inputs. This is a local truth
argument, not an assumption that column solves are
harmless.

## Two genuine grade-six adjoints and the second gate

The remaining equations are
\[
      p C^3A=pT_4(C),\qquad R C A=0
                    \qquad\text{on }\mathcal V_6 .
\]
Their discrepancies on the actual missing state
\(f_5\) can be computed directly from the late
receivers. Start with zero tap from donor \(z_3\)
to \(w\), solving the existing four targets on the
last four receivers. Allow one extra normalized
tap of value one to \(w\); undo its effects on those
four targets by the inverse of the same four-receiver
matrix. The resulting two-vector of changes in the
new targets, normalized at the donor \(z_3\), is
\(\nu\). The two-vector \(\Delta\) of missing
discrepancies on \(f_5\) is computed against the
actual late taps; the first required payout is
\(\ell_1[T_4 f_5]\), and the second is zero.
The exact second scalar gate is
\[
                         \Delta_1\nu_2-\Delta_2\nu_1=0 .
\]
We guard \(\nu_1\ne0\) and \(p_{z_3}f_5(z_3)\ne0\).
Thus one multiple of the actual five-receiver
direction repairs both discrepancies on the true
kernel lost at physical donor 13.

After that, the remaining discrepancies factor
through the actual first thirteen inputs.
Use all six last receivers \(z_3,w,d,a,b,1\)
with their \(6\times6\) receiver matrix for
\(p,pC,pC^2,R,pC^3,RC\). It is invertible.
The first four correction targets are zero,
preserving the full adjoints. The last two land
the remaining actual grade-six discrepancies.
Together the changes at \(z_3\) and earlier columns
annihilate actual through-five inputs: all six
global or graded differences have zero such read
already in the baseline, and the same six physical
receiver rows are used. Thus \(C\) and all the
through-six data used in the controls stay exact.
The literal build separately checks every vector
and graded identity by equality in the quadratic
field.

## Oriented exact root and complete rooted sufficiency

The two real parameters are approximately
\[
             d=0.43433683867875706,\qquad
             k=13.423198612448907.
\]
The complete rational centers and radius \(2^{-205}\)
are in [gate.py](gate.py). With an exact rational
midpoint preconditioner, outward dyadic AD checks
center displacement less than \(2^{-95}\) times
the radius, and derivative infinity norm less
than \(2^{-140}\) on the whole box.
Thus the fixed-point map strictly contracts into
the box. All clocks and nonzero masses, \(f_5(z_3)\),
and the full receiver divisors are guarded there.
The post-construction real audit uses the same
outward arithmetic on the actual physical rows.

Separately [algebraic.py](algebraic.py) clears the
exact rational gate numerators, removes only guarded
linear factors from the first gate, and eliminates
\(k\). Its resultant has degree 22, with a unique
retained irreducible quadratic in \(d\); the other
distinct factors are linear and separated from the
entire real box. The common gcd for \(k\) in the
quadratic quotient is monic linear, giving the
literal field value of \(k\). Thus the quotient
real orientation is the same unique real pair as the
contraction root. Both original gates are checked by
equality in the quotient. There is no inference
from numerical proximity.

The two actual \(R\) adjoints imply \(R\) is null
through eight. It pays zero on all flat scalar
roots there. On unary size-seven profiles use
\(RA=RP(C)\) on truthful through-six inputs.
On size eight, a child of size six and a leaf
uses \(RCA=0\) on \(\mathcal V_6\).
For a unary over a size-seven profile, \(RP(C)\)
only needs \(R\) and \(RC\) on \(\mathcal V_7\);
the preceding flat and size-six-plus-leaf cases
give both zeros. This proves the asserted actual null.

Consequently \(pA,pCA,pC^2A,pC^3A\) pay
the indicated true densities on all inputs,
\(\mathcal V_8,\mathcal V_7,\mathcal V_6\),
respectively. A nonflat root through size ten
has only one child of size \(n\ge6\), and the
other child factors are true pure powers of
total degree \(j\le3\).
The Fubini identity
\(\ell_1(X^{n-1}T_{j+1})=\ell_1(X^{n+j})/n\)
pays that root: induct first by total size and
then by largest root-child size, because the
terms \(C^iF_t\) on the right add leaves to the
child's root and have strictly smaller largest
child when total sizes tie.
The family is evaluated at its virtual \(B\)
by the exact quadratic parameter argument.
This proves every full first-Beta condition
through ten independently of the literal check.

## Actual separation and independent replay

The normalized size-eleven root with four leaves
and a size-six bush child has a nonzero field
defect, on the oriented real branch in
\[
                 (-0.000004294312,-0.000004294311).
\]
The rooted size-eleven double size-five bush
gives a different literal nonzero \(\Theta\) read.
The builder emits every entry as a pair of rationals
in the ordered basis \(1,d\), with the quadratic
and \(k\) also in the literal. The uncompressed
canonical digest is
\[
 \mathtt{dc232c871324413fc5e150c79411941f6090c4efe27c9774f1790ac255e07f58}.
\]
[check_literal.py](check_literal.py) imports neither
the emitter, solver, polynomial factorization nor
builder field: it uses independent standard-library
rational-pair arithmetic and leaf graft, checking
all 1,205 order-ten payouts and early nulls, all
572 flats through eleven, all 200 carrier nulls
through eight, and both actual separations.

~~~sh
python3 -B literal10.py --interval
python3 -B emit.py
python3 -B check_literal.py
sha256sum -c MANIFEST.sha256
~~~

Keep the adjacent earlier virtual-order-five and
signed-family pole/phase packets present for the
builder and outward interval helpers. The builder
uses SymPy and python-flint (0.9 was tested); the
independent literal replay needs only Python.
