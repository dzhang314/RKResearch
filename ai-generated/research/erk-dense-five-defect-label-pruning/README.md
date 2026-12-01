# Exact quadratic-defect label pruning for a full eight-row dense-five opening

Take an arbitrary real strict eight-stage tableau \(L\)
with a linear decoder \(D\) for **all actual** rooted
derivative polynomials through size five. Assume
those actual through-five stage vectors span all eight
physical coordinates. This is the full-frame dense-five
hypothesis; neither a particular early tableau nor an
ordinary output, endpoint positivity, or distinct raw
clocks is assumed. We prove:

* Its three-dimensional true defect kernel cannot be
  invariant under diagonal clock multiplication.
* The actual quadratic defect cannot be nonzero at
  exactly two or exactly three different clock labels.
  Six or more different defect labels are also impossible.
* Thus a full-frame opening has **one, four, or five**
  distinct labels supporting the quadratic defect.
  This does not exclude the last two numbers.

This is separate from the
[fixed low-core classification](../erk12-twenty-f8-dense-five-head-fusion/README.md)
and is not a universal ordinary stage bound.
The proofs allow zero and repeated internal clocks,
with actual chronological data throughout.

## The true low kernel is not clock-invariant

Put \(c=L\mathbf1,\ C=\operatorname{diag}c\), and
\[
 d=Lc-c^2/2,\quad e=Lc^2-c^3/3,\quad f=Ld,\quad
 G=Lc^3-c^4/4 .
\]
These are literal true nominal-zero rooted combinations.
The true kernel \(K\) of \(D\) has dimension three,
spanned by the actual nominal-zero vectors through five.
Indeed \(\mathbf1,c,\ldots,c^4\) decode to the independent
pure powers and the whole true size-five frame is full.
It contains \(d,Cd,C^2d,e,Ce,f,Cf,G\), and \(d^2\):
for the last, subtract the pure term and \(C^2d\) from
the genuine two-size-two-child rooted product \((Lc)^2\).
Each entry of any \(K\) vector is zero at the literal
origin. Strict chronology makes the second row's nonzero
clock \(a\) have \(d=-a^2/2\ne0\); otherwise the second
row would duplicate the origin.

Suppose \(C K\subseteq K\). On the actual five-dimensional
quotient \(C\) is diagonalizable (its original diagonal
matrix has squarefree minimal polynomial), and
\(\mathbf1,\ldots,c^4\) make this quotient cyclic.
It therefore has **five distinct effective clock
labels**. For each effective label \(h\), the unique
normalized dual eigenrow \(\ell_h\) acts on every actual
stage input through size five as the nominal evaluation
at \(h\): it sends \(c^j\) to \(h^j\) and annihilates \(K\).
Its physical support consists only of rows at \(h\).
The origin coordinate gives effective label zero.
The four remaining effective labels are real nonzero.

For any such \(h\), \(\ell_h L\) reads the true
primitive \(I_h\) on all original profiles through
size four, by unary wrapping. In particular
\(\ell_h L^4\mathbf1=h^4/24\ne0\), so the last raw
index of \(\ell_h\), in zero-based chronology, is
at least four. Distinct label supports are disjoint,
and the four late indices must be \(4,5,6,7\).
Let \(h_1,h_2\) have indices 4 and 5. On any actual
zero combination of true through-four data on the
first five rows, let \(P\) be its nominal derivative.
The true origin and \(\ell_{h_1}\) give \(P(0)=P(h_1)=0\).
The actual primitives \(\ell_{h_1}L,\ell_{h_2}L\)
are supported on the first four/five rows respectively
and give \(I_{h_1}P=I_{h_2}P=0\).
Thus \(I_XP\) has double roots at \(0,h_1\) and
a further root \(h_2\); degree at most four forces
it to be zero. This would give a true dense-four
decoder on the first five rows by linear duality.

That decoder is impossible. Four pure clock
powers would be independent, so two distinct
nonzero clocks occur in the prefix. The actual
\(d,Cd,e,Ld\) have rank at least two on such a prefix,
as shown in the
[chronological cubic decoder lemma](../erk12-twenty-f8-r6-prefixed-span-forced/README.md#low-true-kernel-and-a-prefix-rank-bound):
if all are proportional to \(d\), at the first
nonzero clock \(a\) one gets \(Cd=ad,\ e=(2a/3)d\),
which force \(d=-a^2/2\) at the earlier \(a\) rows
and zero at earlier zero clocks. The first different
nonzero \(b\) then gives \(d(b)=0\) but
\((Ld)(b)=-ab^2/4\ne0\).
A dense-four decoder with these two kernel inputs
requires at least \(4+2=6\) physical rows.
This contradiction proves \(C K\not\subseteq K\).

## Exactly two quadratic defect labels: the initial chronology

Suppose the two labels are \(a,b\), and scale
by \(a\ne0\) to set the first nonzero clock to one.
The real proof is unchanged under this nonzero scaling.
Put \(K_d=\langle d,Cd\rangle\), which is invariant.
Split \(d=d_1+d_b\) into its actual two labelled
coordinates. If either \(e\) or \(f\) is outside
\(K_d\), its true \(C\)-prefix lies in \(K\), so it
would make the full \(K\) invariant. Thus
\(e,f\in K_d\). At any row where \(d=0\), they
both vanish, giving true profiles through size four.
On each dirty label \(e,f\) are fixed scalar
multiples of that row's actual quadratic defect.

At raw row three, let \(j\) be the actual tap
from the second raw row. If its clock repeats one,
\(f\) on that whole label is zero (the first
\(f\) is zero there), so \(j=0\) and raw row three
duplicates the earlier one. If row three is
clean with a nonzero clock, then \(Ld=0\)
forces \(j=0\) and \(Lc=c^2/2\) contradicts it.
A clean zero likewise duplicates the origin.
Thus its clock is the other label \(b\ne1\),
possibly zero, and its defect is nonzero.
For \(b\ne0,1\) write
\[
 D_1=-1/2,\quad D_b=j-b^2/2,\quad
 E_1=2/3,\ E_b=(j-b^3/3)/D_b,\quad
 F_1=0,\ F_b=-j/(2D_b).
\]
Here \(E_h,F_h\) are the actual \(e,f\) ratios
on that label; their parameters are not free.

If \(j=0\) then \(f=0\) identically,
and the first two dirty defects are
\(-1/2,-b^2/2\).
At raw row four its true \(Ld=0\) forces
\(Lc^2=0\) on the preceding two nonzero labels.
A clean nonzero clock \(y\) would then demand
\(Lc^2=y^3/3\ne0\).
At a dirty repeat \(y=1,b\), \(e=(2y/3)d\)
forces the original value \(d=-y^2/2\), hence
both \(Lc,Lc^2\) zero. The two nonorigin taps are
then zero, so its row is a literal duplicate.
A clean zero is again the origin.
We may assume \(j\ne0\).

## A clean raw fourth row is impossible

For \(b\ne0,1\), if the raw fourth row is
clean at a nonzero \(r\), its real \(Lc,Lc^2,Ld\)
give
\[
 r=\frac{3j}{2j+b-b^2},\qquad
 A_{3,1}=\frac{D_b r^2}{2D_b+b},\qquad
 A_{3,2}=\frac{r^2}{2(2D_b+b)} .
\]
The denominator of these equations cannot vanish
for a nonzero response. Also \(r\ne3/2\), since
\(b\notin\{0,1\}\). The real \(g=Ld_1\) is nonzero
at this clean row. As \(g\in K\), it completes
\(K_d\) to \(K\) and \(d^2\in K_d\) (it is zero at
this clean row). Thus every nonzero \(d\) entry
equals its original value within its label.
Write \(G=\gamma g+\alpha d_1+\beta d_b\),
where \(\gamma=G_r/g_r\) is determined by this row.

At the fifth row, the first three actual moment
rows \(Lc,Lc^2,Ld\) have a nonsingular minor on
the three previous nonorigin taps:
\[
                    -\frac{b r^2(b-1)}{2(2r-3)}\ne0 .
\]
Together with \(L(c^3-\gamma d_1)\) the actual
clean target at \(y\) has augmented determinant
\[
             -\frac{b r^2 y^2(b-1)(r-y)^2}{8(2r-3)} .
\]
It vanishes only at \(y=0,r\); by the invertible
minor both give literal duplicates.
A dirty repeat also duplicates the matching original
row because its actual fixed targets are the same
and the tap solve unique. No ordering-by-abscissa
or distinctness \(r\ne1,b\) was assumed here.
A zero clean fourth row itself would be the origin
from \(Lc=Lc^2=0\).

For \(b=0\), at raw row three \(d=j\ne0,\ e=j,f=-j/2\).
A nonzero clean fourth row must be \(r=3/2\), since
\(Lc=Lc^2\) on its predecessors. Its genuine
\(g=Ld_1\ne0\), so the same \(d^2\) argument fixes
all nonzero \(d\)'s per label. The ratio
\(G_r/g_r=1/4\). At raw row five the actual clean
\(Lc,Lc^2\) solve the taps on the two nonzero
clocks \(1,3/2\), and \(Ld\) fixes the remaining
tap on dirty zero. The true residual for
\(L(c^3-d_1/4)\) is
\(-y^2(2y-3)^2/16\), again allowing only literal
duplicates \(0,3/2\). Dirty repeats have their
original targets and also duplicate. A clean
zero fourth row would already duplicate origin.

## The changed rough repeat and both exact cross ratios

For \(b\ne0,1\), the raw fourth row must therefore
be a dirty repeat with a genuinely different
nonzero defect value \(r\). Keep its repeated
clock local to either label \(1\) or \(b\).
Its actual three \(Lc,Lc^2,Ld\) equations on two
nonorigin taps and the possible \(r\) have determinant
\[
   -(b^2-b+j)/3\quad\text{at label }1,\qquad
   -b^2(b^3-b^2-2bj+3j)/(3(b^2-2j))
                      \quad\text{at label }b .
\]
If nonsingular the unique solution is the old
duplicate. Thus, respectively,
\(j=b-b^2\) or \(j=b^2(1-b)/(3-2b)\).
The latter has no solution at \(b=3/2\);
the original numerator is nonzero there.

Since \(r\ne0\) and \(r\ne D_h\) at its repeated label,
\(d^2\) adds a true third direction and
\(K=\langle d_1,d_b,d^2\rangle\).
The other label also has to acquire a different
nonzero \(d\), or \(K\) would be \(C\)-invariant
(the new direction would be localized at one label).
No clean nonzero row can precede that variation:
on its predecessors the other dirty group has
constant nonzero \(d=D_{\rm other}\) on every copy.
Its genuine primitive \(L d_{\rm other}=0\)
would kill the whole aggregate weight there.
Then the pure degree-three primitive would have
only origin and one nonzero label as donors,
impossible by its consecutive moment ratios.
A clean zero any time in this branch has all true
through-five values identical to the origin.
Thus at the first other-label variation all
nonorigin predecessor clocks are still \(1,b\).

The true \(g=Ld_1\) and \(G=L c^3-c^4/4\)
each have one global coefficient of \(d^2\) in the
three-dimensional kernel. At the raw fourth row,
the two initial defects at its label fix this
coefficient by a divided difference in the
nonzero \(d\) values. At the first later differing
nonzero \(s\) on the **other** label, the required
coefficients are independent of the number and
distribution of earlier copies: aggregate taps
on the two clocks are determined by the exact
\(Lc,Lc^2\) equations. In the case of initial
repeat at \(1\), use its true
\(g=f-D_b\cdot(\text{total tap at }b)\);
in the case of initial repeat at \(b\), use
\(g=D_1\cdot(\text{total tap at }1)\).
This is actual \(Ld_1\), because the other
label has not yet varied. \(G\) depends only on
these same actual aggregate taps.

The replay performs the two original divided
differences and eliminates the common new \(s\).
The cross residuals, in the normalization of
the script, are respectively
\[
               -\frac{b(b-1)}{12r},
              \qquad
                \frac{b(b-1)(2b-3)}{12r}.
\]
Both are nonzero by the original chronological
guards, including the separate \(b=3/2\) check.
Thus the required variation at the other label
cannot occur.

Finally if \(b=0\), a dirty repeat at clock one
in raw row four is already a duplicate:
\(e=(2/3)d\) and the only nonzero donor clock one
give zero aggregate tap there, and \(f=0\)
then kills the actual dirty-zero tap.
A genuinely new raw fourth row must repeat
the dirty zero with a different nonzero defect.
Again \(d^2\) supplies the third direction and
the original clock-one \(d=-1/2\) must vary
some time. No clean nonzero row can precede
that variation, because its honest \(Ld_1=0\)
would kill all its only nonzero clock-one
read. Before the first \(d\) variation, write
\(T\) for the actual total tap on the
clock-one predecessors at its candidate row.
The required \(e=(2/3)d\) gives
\(T-1/3=(2/3)(T-1/2)\), so \(T=0\)
and its \(d=-1/2\) cannot vary. This
closes the zero-label case without a pole.

## Exactly three, and six or more, labels

If three distinct labels carry \(d\), the three vectors
\(d,Cd,C^2d\) are independent and exhaust \(K\).
They are the three labelled defect rows by interpolation,
so \(K\) is \(C\)-invariant, already ruled out.

If \(k\ge4\), the same three vectors span \(K\), and
\(d^2\in K\) gives a single nonzero polynomial \(Q\)
of degree at most two with \(d_i=Q(c_i)\) at every
dirty raw entry. Two rows at the same label with the
same dirty/clean status then have identical actual
through-five profiles; full rank forbids that.
On every true clean slot \(d=0\).
The actual low combination \(h=Q(c)-d\) has nominal
polynomial \(Q\) and is supported only at clean slots
with \(Q(c)\ne0\). If there were at most two such
distinct labels, a polynomial of degree at most two
vanishing there would make an actual zero input
\(P(C)h=0\) through size five with nonzero nominal
\(PQ\). This contradicts a dense decoder. Thus
at least three distinct such clean clocks are needed;
eight raw rows make \(k\ge6\) impossible.
This argument does not supply the fourth or fifth
independent moment needed to close \(k=4,5\);
they are retained, not extrapolated out.

Run **SYMPY_GROUND_TYPES=flint python3 -B verify.py**
and **sha256sum -c MANIFEST.sha256**.
The exact replay checks original early tap determinants,
clean residual and both actual chronological cross
identities; no numerical mesh or fit enters the result.
