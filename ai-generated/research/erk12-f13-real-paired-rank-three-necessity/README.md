# Necessary physical rank at most three for the real F13 + six-raw attachment

This is a **necessary-condition theorem**, not an unrestricted
nineteen-stage nonexistence result. It covers a class of strictly
explicit real tableaux with thirteen old and six additional raw
rows, all six raw scalar clocks distinct and outside the old
evaluation set, and six nonzero raw output masses. The values
and signs of the clocks and masses are unrestricted otherwise.
It reduces a full order-twelve attempt to a genuine loss of
rank in the old primitive responses, even if the late
weights and all chronological taps may move.

## 1. Hypotheses on actual rows and rooted profiles

The degree-at-most-six old decoder \(D\) must be exactly
truthful on every old rooted profile through size six:
\(D\Phi_{t,F}=g_t X^{|t|-1}\), where \(g_t=|t|/\gamma(t)\).
It has seven **literal** arbitrary-column evaluation rows
at \(0,s_1,s_2,s_3,s_4,h,e\), pairwise distinct. Write \(K\)
for their monic nodal polynomial and \(\ell_s\) for its
cardinals. Its difference from the actual incoming row
at these stages is
\[
 I_sD-A_s=\sum_{\alpha=1}^4\mu_s^\alpha q_\alpha .
\]
Here \(I_s\) is the integral from zero. The two lower
contrasts \(q_1,q_2\) kill all original old profiles
through size five and have actual joint rank two at size
six. Their physical primitive coefficient vectors in
the seven evaluation coordinates also have rank two;
both are zero at \(0,h,e\). The two delayed contrasts
\(q_3,q_4\) kill all old profiles through six. All four
primitive discrepancy columns vanish at \(0,e\);
\(q_3\)'s coefficient at \(h\) is zero, while
\(\mu_h^4\ne0\).

The original through-six old profiles have span rank
eleven. Below, a safe tree is one whose immediate
children all have size at most five. Every actual
safe size-seven discrepancy
\(h_t=g_tX^{|t|-1}-D\Phi_{t,F}\) is zero, and the two
actual delayed contrast reads on these safe size-seven
inputs have rank two. There is at least one safe
size-eight discrepancy that is nonzero. These are
physical old hypotheses, for example earned in the
[exact two-Jacobi forward head](../erk12-f13-true-jacobi-delayed-ten);
they are not consequences asserted for an arbitrary
formal decoder. The latter example has full primitive
rank four, so the theorem excludes its covered
attachments for order twelve even without a fixed
extra scalar offset.

All six new rows have the actual attachment
\((I-BE)D+\sum U^\alpha q_\alpha\) into the thirteen old
columns and strict block \(B\) into the six raw ones.
Here \(E\) evaluates on their literal clocks \(c_i\),
\(I\) takes the primitive at each \(c_i\), and \(C\)
multiplies by \(c_i\). The functions \(U^\alpha\) are
arbitrary raw columns, not assumed to have been taken
from a previous pure interpolator. Initially impose
no value of the actual first or second adjoint.

## 2. Earned scalar support and original moment tests

Let \(\lambda\) denote the actual raw output row,
\(T=1-C\), and set \(\nu(f)=\int_0^1 f-\lambda Ef\).
Through size six, all six raw profiles are nominal:
by induction their earlier smaller profiles are
nominal, and the actuators do not see the smaller
old children. The old output row must therefore
equal \(\nu D\) modulo \(q_3,q_4\), by actual rank
eleven through six and their independent support.
The two actual safe size-seven reads and zero
discrepancy remove both possible extra coefficients.
Thus the full old output is \(\nu D\).

Every safe old discrepancy vanishes at the seven old
evaluations. A safe input of size eight has source a
constant multiple of \(K\), nonzero for at least one
tree. Upon attaching a root leaf the discrepancy
changes by multiplication by \(X\) plus
\(XD\Phi_{t,F}-DC_F\Phi_{t,F}\) of degree at most seven
and zero at all seven evaluations, hence another
multiple of \(K\). Here \(C_F\) is multiplication by
the true old clocks. Consecutive safe leaf attachments
therefore span \(K\mathcal P_{j-8}\) through any size
\(j\ge8\), up to twelve. Safe raw profiles remain
nominal, so order twelve gives \(\nu(K\mathcal P_4)=0\).
The old arbitrary-column output reduces to the seven
literal evaluations, with masses \(b_s=\nu(\ell_s)\),
by dividing every decoder coefficient by \(K\) (or
directly interpolating degree at most six). Also the
combined actual scalar rule \(\widehat I\) on old/raw
labels pays every polynomial through degree eleven by
division by \(K\) and interpolation.

For each mode write \(L_\alpha=\sum_s\mu_s^\alpha\ell_s\).
Take a child of size six and its parent with extra
root leaves to get all lower pure moments through
mark five. Take the two actual independent safe
size-seven late reads as children, then similarly
use parents with extra root leaves; after subtraction
of the paid lower conditions these give both delayed
pure moments through mark four. In all cases the
actual higher child has zero decoded/raw discrepancy
as a child, so literal raw transport into the parent
does not enter. With \(I_1=\int_0^1\), the pure tests
are exactly
\[
 \lambda C^m U^\alpha=\sum_s b_s s^m\mu_s^\alpha,
 \quad m\le5\quad(\alpha\le2), \qquad
 m\le4\quad(\alpha=3,4).
\]

For any tree denote by \(f_t=\Phi_{t,\rm raw}-ED\Phi_{t,F}\)
its actual source. The scalar rule expresses elementary
error as \(\lambda f_t-I_1 h_t\).
Attaching root leaves compares its nominal weighted
source \(\lambda C^m f_t-I_1(X^m h_t)\) with the
literal marked order condition: the remaining
polynomial \(X^mD\Phi_{t,F}-DC_F^m\Phi_{t,F}\) is
paid by the scalar rule in all the sizes below.
For a unary parent the actual formula is
\[
 f_{[t]}=B f_t+E(h_{[t]}-I_Xh_t)+\sum_\alpha U^\alpha q_\alpha(\Phi_{t,F}).
\]
The bracket polynomial has degree at most seven and
its values at the old sites are the literal primitive
discrepancy. Thus it is paid by the scalar and pure
moments, also after one nominal mark and, when needed,
two nominal marks. Moving \(I_X h_t\) by Fubini
then gives the following actual covectors, with no
nominal replacement of an original tree:
\[
 d_0=\lambda B-\lambda T\text{ kills } f_t\ (|t|\le11);
 \quad
 d_0=0\ \Longrightarrow\
 d_1=\lambda T B-\lambda T^2/2\text{ kills } f_t\ (|t|\le10).
\]
The second identity follows by applying the first
canonical unary read to the twice-unary parent and
then moving the next primitive. If a contrast is not
active its pure test is zero without any division.

For safe profiles \(f_t=Eh_t\). A lower marked
parent of a size-six child has actual source
\[
 C^m U^\alpha+\sum_s s^m\mu_s^\alpha E\ell_s
\]
after separating the true two-contrast rank, modulo
\(E(K\mathcal P_{m-1})\), interpreted as zero for
\(m=0\). A marked parent of a safe size-seven child
gives the same delayed source after subtracting lower
terms, now modulo \(E(K\mathcal P_m)\). These degree
bounds follow because its nominal derivative degree
is respectively \(6+m\) or \(7+m\). Thus \(d_0\)
kills the marked lower sources for \(0\le m\le4\);
\(d_1\) kills them through mark three and the delayed
ones through mark two. The size totals for the latter
are \(7+3+2=12\) and \(8+2+2=12\). The safe nodal
corrections are already annihilated by the respective
covectors.

## 3. Canonical first adjoint from continuous positivity

Let \(N\) be the monic nodal polynomial of all six
raw clocks. Since \(d_0\) kills \(E(K\mathcal P_3)\),
the signed barycentric identity and dimension give
\(d_{0,i}=p_0(c_i)/(K(c_i)N'(c_i))\) with
\(p_0\in\mathcal P_1\).
For a lower column write, on the actual six raw nodes,
\(W_{\alpha,i}=(U_i^\alpha+L_\alpha(c_i))/K(c_i)\).
The mark-\(m\) paired term differs from \(C^m\) times
the mark-zero term by \(E(K\mathcal P_{m-1})\);
this follows by subtracting the powers of \(C\)
from the powers of each old \(s\) in its cardinal.
Hence, if \(p_0\ne0\), the five marked lower tests
make \(p_0W_\alpha\) a constant on the six nodes.
If \(p_0\) has a literal root there, the constant
is zero and \(W_\alpha\) is supported on that one
node. In both cases these \(W_\alpha\) belong to a
common one-dimensional space.

The pure lower equations and scalar exactness give
\[
       I_1(X^i L_\alpha)=\widehat I(X^i K W_\alpha),
                  \qquad 0\le i\le5,
\]
with the right side interpreted on raw nodes only
(the old \(K\) is zero). Thus a nonzero linear
combination of the two original lower coefficient
columns gives \(L\ne0\), \(L(0)=0\) and
\(I_1(\mathcal P_5L)=0\). But \(L=XG\) for
\(0\ne G\in\mathcal P_5\). Testing with \(G\)
contradicts \(I_1(XG^2)>0\). This step uses positive
continuous integration, never signs of the tableau
or a positive scalar mesh. Therefore \(p_0=0\) and
the first adjoint is canonical.

## 4. Nonzero true second deviation and rank at most three

At the last raw column the literal strict block has
no later row. Since its mass is nonzero, the first
canonical equation forces its clock to be \(1\).
The second deviation is zero there but is
\(-\lambda_i(1-c_i)^2/2\ne0\) at the penultimate
column, since that column can only go to the last
row and that row has \(T=0\). No lower tap is used
in this argument. As \(d_1\) kills \(E(K\mathcal P_2)\),
its numerator progresses to degree at most two;
it is \(p=(X-1)l\) for a nonzero \(l\in\mathcal P_1\).
Cancelling \(X-1\) on the five nonterminal clocks
(not at the terminal) gives \(d_{1,i}=l(c_i)/
(K(c_i)N_5'(c_i))\), where \(N_5=N/(X-1)\).

Use the nonterminal \(W_\alpha\) as above. The actual
paired tests now force \(lW_\alpha\) to be constant
for the two lower columns and to be affine for
the two delayed columns. If \(l\) is nonzero on
all five nodes, these are common spaces of dimensions
one and two, respectively. If \(l\) has a root at
one of the five nodes, the lower \(W_\alpha\) is
supported on that node and a delayed \(W_\alpha\)
has arbitrary value there and constant value on
the other four. This is again a common line and
common two-space, without division by a zero tap.
The constant nonzero \(l\), double terminal root,
and arbitrary exterior root are all included.

Test the lower pure equations against
\((1-X)X^i\), \(0\le i\le4\). The terminal
vanishes and the old \(K\) vanishes, yielding
\[
 I_1((1-X)X^i L_\alpha)
        =\widehat I((1-X)X^i K W_\alpha).
\]
Thus some nonzero linear combination of the two
independent lower columns again has zero moments,
now with weight \(1-X\). It equals \(XG\) with
\(G\in\mathcal P_5\), so positive \(w=X(1-X)\)
orthogonality gives \(G\) a nonzero multiple of the
monic \(w\)-Jacobi \(J_5\). Since both lower
columns vanish at \(h,e\), these two literal sites
are **distinct actual roots of \(J_5\)**.

Finally apply the same moment map for \(0\le i\le3\)
to all four primitive columns. It sends their four
polynomials \(L_\alpha=XG_\alpha\) into a common
two-dimensional space by the just-paid pure equations
and the common two-space of nonterminal \(W_\alpha\).
On the whole space \(G\in\mathcal P_5\), \(G(e)=0\),
its kernel is exactly the line of \(J_5\):
the \(w\)-orthogonal complement of \(\mathcal P_3\)
is spanned by consecutive \(J_4,J_5\); they share
no root, whereas \(J_5(e)=0\). This proves that the
actual \(L_\alpha\), equivalently their literal
coefficient columns \(\mu^\alpha\), span at most
three dimensions. Since only the fourth has nonzero
\(h\) entry, this specifically requires
\(\mu^3\in\operatorname{span}(\mu^1,\mu^2)\) on
the four bad sites. This is a genuine change to
the early physical architecture, not a condition
that can be repaired by retuning a late donor.

## Small arithmetic replay

The self-contained checker establishes the exact Jacobi
orthogonality, root separations and signed affine
barycentric assertions on independent rational controls.
The universal necessity is the algebraic/rooted
argument above. No optimiser is part of the proof.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
