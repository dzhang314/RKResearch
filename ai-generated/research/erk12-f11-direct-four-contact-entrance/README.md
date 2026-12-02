# A direct rank-one, four-contact 11-row entrance with real high contact roots

This constructs two genuine real strict eleven-row forward banks
with four literal evaluation and incoming primitive contacts,
one actual size-six defect direction, and exact real compatible
high contact and terminal readings. A strict eight-row compensated
suffix would have \(11+12-4=19\) physical rows. **No such full
suffix or ordinary order-twelve tableau is claimed here.**
The higher assertions in this note are the pure scalar/contact
part of the paired top gate, not the actual nonflat reverse action.

The construction differs from first building a dense-six head
with two new through-seven contacts and then restoring an old
primitive. In this bank both added contacts can already read
the genuine size-six defect in their incoming primitive. This
changes the high boundary equations.

## 1. Constructing the original chronological rows

Use the [rational nine-row bank](../erk12-f9-two-independent-sixth-means)
at \(\Theta=5/2\), in units where the earlier nonzero contact is
\(a=1\) and the other old contact is \(\sigma=2\). The literal
coefficient file is for half these units; the checker scales
the physical rows by two and rewrites the decoder in the new
variable. Denote the actual degree-four dense-five decoder by
\(D_9\). The two true size-six discrepancies span the space with
basis
\[
 \begin{split}
 K_3&=X(X-1)(X-2),\\
 h_A&=K_3(9X-4),\qquad h_B=K_3(45X^2-300X+128).
 \end{split}
\]
These are the published two actual directions, not basis vectors
fitted to the new clocks. Their primitives \(I_c h=\int_0^c h\)
satisfy \(I_1h_A=1/20,\ I_1h_B=0,\ I_2h_A=-12/5,\
I_2h_B=56\).

Choose
\[
                x=(72-8\sqrt{21})/15.
\]
It is a simple positive root of the nontrivial quadratic
factor \(X^2-(48/5)X+256/15\) of \(Jh_B(X)\), where
\(J\) integrates from zero. Hence \(I_x|_H=s_x I_1|_H\)
on the actual size-six space \(H\), with
\(s_x=I_xh_A/I_1h_A\). Also \(h_B(x)\ne0\).

For a distinct positive new clock \(y\), take the vectors
\(h_x,h_y\in H\) with evaluation pairs \((1,0),(0,1)\)
at \((x,y)\). The two-by-two evaluation determinant must
be nonzero. Since \(h_y\) is a multiple of
\[
                 g=h_B(x)h_A-h_A(x)h_B ,
\]
its mean at 1 is nonzero. Let \(s_y=I_y g/I_1 g\), and
choose the unique degree-at-most-six correction
\[
 d\in K_4\mathcal P_2,\qquad K_4=X(X-1)(X-x)(X-y),\qquad
             I_1d=1,\quad I_xd=s_x,\quad I_yd=s_y .
\]
The three-by-three integrator matrix is nonsingular for
distinct positive \(1,x,y\): if these three means vanish,
then the integral of \(K_4 p\) is zero on each of the three
successive intervals between \(0\) and these ordered numbers.
On each open interval \(K_4\) has a strict constant sign.
A nonzero \(p\in\mathcal P_2\) would have a root in
each of three disjoint open intervals, impossible.
This proves the exact linear solve underlying the replay.

Define
\[
 \begin{split}
 p_x&=h_x-d I_1h_x,\qquad p_y=h_y-d I_1h_y,\\
 q_x&=e_{10}^{\mathsf T}-\mathrm{ev}_xD_9,\qquad
 q_y=e_{11}^{\mathsf T}-\mathrm{ev}_yD_9 .
 \end{split}
\]
Here the original rows are zero-padded and the contrasts are
on the eleven physical coordinates. By the choice of the
integrals,
\[
                  I_x p_x=I_xp_y=I_yp_y=I_1p_x=I_1p_y=0 .
\]
Thus the actual, strict last two rows and the working decoder
can be taken to be
\[
 A_{10}=I_xD_9,\qquad A_{11}=I_yD_9+(I_yp_x)q_x,\qquad
                D'=D_9+p_x q_x+p_y q_y .
\]
For row eleven, \(q_x\) reads only its first ten predecessors.
For any original child of size at most five the tenth coordinate
equals the true \(D_9\) evaluation and \(q_x=0\). Both new rows
therefore evaluate the nominal derivative on every original
rooted input through size six. On a size-six input the two
contrasts evaluate the old actual discrepancy \(h\) at \(x,y\).
Consequently the true residual after \(D'\) is exactly
\(d I_1h\); the decoder is exact through five and has actual
size-six defect rank one.

On arbitrary input \(D'\) evaluates and integrates exactly the
physical rows at \(0,1,x,y\); the zero primitive identities
above pay the literal chronology. The old primitive at 2 is
not used as a fold. For the compensated attachment
\((I_X-BE)D'\) with strict trailing block \(B\), four optional
raw contact rows with zero suffix taps have precisely the same
padded incoming rows as these four actual forward rows. Thus
redirecting their outgoing coefficients and totaling output
weights leaves 19 physical rows in the proposed \(11+8\) splice.
No reverse stage is being counted as merged by a nominal clock
identity alone.

The auxiliary decoder \(D_*=D_9+h_xq_x+h_yq_y\) is genuinely
dense through six, with evaluation at all five contacts
\(0,1,2,x,y\). The eligible safe size-seven sources have
all children through size five, so their original \(D_9\)
sources vanish at the three old labels. Together with the
size-six space they span that original four-dimensional space.
Subtracting the two interpolating \(H\) directions projects
onto the kernel of their evaluations at \(x,y\); it is
\(K_4(X-2)\mathcal P_1\). Thus adding the new size-six
direction \(d\) gives \(K_4\mathcal P_2\) because
\(d(2)\ne0\) on the verified branches. The successive true
bushes give the next leading powers up through size eleven.
The original two enumeration recursions directly verify these
spans, four literal contacts, full through-six physical input
rank eleven, and all eleven strict distinct rows.

## 2. Exact real high pure and terminal compatibility

Let \(s\) be the common real dilation. With
\[
 G(X)=132X^5-330X^4+300X^3-120X^2+20X-1 ,
\]
orthogonal through degree four for \(X(1-X)\), consider the
actual paired high equation of the
[one-restored suffix analysis](../erk12-f11-four-contact-fixed-head-veto).
For this new head its cubic contact polynomial \(\ell\)
interpolates **all** means \(I_cd\) at the four contacts,
instead of just one nonzero cardinal. The same linear tree
expansion works because there is only one high source \(d\).
The degree-twelve top products must still be kept together.
No assertion is made that the reverse covector paying this
equation already exists.

In the grade-one-exact case with a true reflected-origin atom,
the pure high compatibility requires the interpolating
degree-six part of that covector to be
\(\ell+\kappa XG(X)\). It must vanish at the four physical
contacts \(0,s,sx,sy\). The old contact \(s\) sets
\(\kappa=-1/(sG(s))\). The other two equations are exactly
\[
 xG(sx)-s_xG(s)=0,\qquad
                G(s)I_yg-I_1g\,yG(sy)=0 .
 \tag{*}
\]
Here the \(d\)-primitive retains its normalized means under
dilation. Because \(s_x,s_y\) are genuinely nonzero on these
branches, the fixed-head Lobatto *zero-pair* restriction
does not apply.

The first polynomial in (*) has an exact simple real root
in \((.25169,.25170)\). At that root the second has simple
roots in \((.48482,.48483)\) and \((2.49437,2.49438)\).
For each root, the exact proposed last regular clock in
unscaled units is a simple root \(w\notin\{0,1,x,y,2\}\) of
\[
          \frac{Jd(X)-X G(sX)/G(s)}{K_4(X)} .
 \tag{**}
\]
The numerator has the four exact zeros by (*) and the
construction of \(d\), so this is a cubic quotient,
not an approximate division. Equation (**) is required
by strictness at the last reverse regular, on which the
true \(M^{\mathsf T}Ed\) read would be zero; it does not
supply that actual \(M\). The selected intervals for \(w\)
are \((2.49819,2.49820)\) and \((2.47784,2.47785)\),
respectively. Thus \(sw\) is approximately \(0.62877738\)
or \(0.62365380\), and \(d(w)\ne0\).
All four contact clocks and the selected terminal are
real, strictly separated, with nonzero ones in \((0,1)\).
The small branch has \(y<1<x\), whereas the other has
\(1<x<y\); neither chronological row order uses an
assumption of increasing numerical clocks.

For each polynomial the checker verifies opposite endpoint
signs and a uniformly nonzero derivative, then refines by
rational dyadic bisection with outward arithmetic. Later
roots use the earlier refined intervals and live exact
divisions. This proves each real nested root exists and
is isolated. The high contact equalities follow from the
actual equations (*), and the last vanishing from (**).
The outward original-tree replays check nonzero minors
and the literal forward construction; equality of its
low profiles follows mathematically from section 1.

With Python 3, SymPy and python-flint, run:

    sha256sum -c MANIFEST.sha256
    python3 -B direct.py | cmp - direct.log

The exact rational F9 and companion enumeration routines are
SHA-256 pinned. For an isolated replay, set
\(\texttt{RK_RESEARCH_DIR}\) to the canonical research
tree and override \(\texttt{F11_FORWARD_DIR}\) only if
needed. The purpose of this packet is an exact physical
forward bank and high scalar compatibility controls, not
a real upper-bound change, an approximate tableau, or
a Lean verification.
