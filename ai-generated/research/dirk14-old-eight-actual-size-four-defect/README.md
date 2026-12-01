# A true size-four-input defect on fifteen live scalar sites

This gives a literal **real 20-stage DIRK of exact ordinary order
nine**, with a bona fide primitive discrepancy for the size-four
bush \(c^3\). Its ordinary size-five stage profiles are not all
scalar. Nevertheless it satisfies all original conditions through
order fourteen with largest root child at most six, including
the genuine cubic-defect terms. It does **not** give order fourteen,
or improve the verified real DIRK14 upper 21.

This releases an earlier actual feature than the previous
[degree-four response](../dirk14-compressed-earlier-grade-six/README.md).
The old prefix is the [literal rational two-copy family](../dirk13-two-free-copy-eight-bank/README.md),
at new exact old copy clocks specified here, not at the fixed
width-21 clocks.

## Exact scalar lift of a size-four primitive defect

Use \(X=1-c\), \(I(f)=\int_0^1 f(X)\,dX\) and monic
\(J_7=P_7^{(1,0)}(2X-1)/6435\), so
\(I((1-X)J_7 P_6)=0\). Its seven roots are strictly ordered
inside \((0,1)\), reproduced by rational sign brackets.
Let \(\alpha,\beta,\xi\) be the fifth, second and third roots
in increasing order. Put
\[
 B=(X-1)(X-\alpha)(X-\beta),\qquad
 S_4=\frac{J_7}{(X-\alpha)(X-\beta)(X-\xi)},\qquad
 S_5=(X-\xi)S_4 .
\]
Use old reflected copy sites \(1,\alpha,\beta\). Their forward
scale \(a=1-\alpha\) is live, and \(r=(1-\beta)/(1-\alpha)>1\)
avoids every exact pole of the old prefix and decoder.

Let \(t_i\) be the four roots of \(S_4\), with Gaussian weights
\(v_i>0\) for the weight \(1-X\) on the seven roots of \(J_7\)
(the other three weights need not be used here). This Gaussian
rule is exact through degree 13 by division by \(J_7\);
its positive weights also follow from the squares of the
degree-six cardinals. Put
\(\nu_i=-v_i(t_i-\alpha)(t_i-\beta)(t_i-\xi)\).
Let \(U\in P_3\) interpolate \(U(t_i)=1/(\nu_i S_4'(t_i))\)
and \(V=(X-\xi)U\). Then
\(I(B V X^j)=0\) for \(j=0,1,2\) and \(I(BV X^3)=1\):
use Gaussian exactness on the degree-at-most-nine integrand
after removing \(1-X\), and the top coefficient formula
on four roots. Also \(V(t_i)\ne0\) at all four. Fix
\[
 \delta=10^{-20},\quad \eta=10^{-32},\quad \epsilon=\delta\eta,\quad
 R_0=S_5 (X-\tfrac15)(X-\tfrac35)(X-\tfrac9{10}),\quad
 R=R_0+\delta V,\quad \Xi=B R .
\]
Let \(K=\Xi+\eta S_4\) and \(L=(X-\xi)K\). The new late sites
are first \(\xi\), followed by the eleven increasing roots of
\(K\). The eight roots of \(R\) and the eleven roots of \(K\)
are isolated with independently checked strict outward signs.
The \(K\) sites are all proper and distinct, disjoint from
\(1,\alpha,\beta,\xi\), from the roots of \(R\), and from
the four roots of \(S_4\). No root is inferred from a ball
containing a small residual. The scalar structure is thus
fifteen distinct sites, twelve of them new.

Here is an exact proof of the weights. Put \(p_0=X-\xi\),
\(T=S_5/\delta\), \(\Omega=B L\), and
\[
 \ell(f)=[X^{10}]\operatorname{rem}_{\Xi}f,\qquad
 \Lambda(f)=I(\operatorname{rem}_{\Xi}f)
                   +\epsilon\,\ell(f\mathbin{\operatorname{div}}\Xi).
\]
Because \(I(\Xi P_2)=0\) and \(\ell(P_9)=0\), \(\Lambda\)
equals \(I\) on \(P_{13}\). In addition \(\Lambda(\Omega u)=0\)
on \(P_{12}\). In detail, \(L=\Xi p_0+\epsilon T\), so
\[
 \epsilon^{-1}\Lambda(\Omega u)
   = I(B\,\operatorname{rem}_R(Tu))+\ell(Bp_0 u),
\]
the remaining divided term \(\ell(Tu\mathbin{\operatorname{div}}R)\)
being zero by degree at most nine. Both displayed terms are zero
on \(R P_4\), leaving \(u\in P_7\). For \(u=X^j\), \(j\le5\),
each term is zero by the Jacobi moments. For \(u=X^6\) their
values are \(-1,1\); use \(I(\Xi X^3)=\delta\) after division
by \(R\). For \(u=X^7\) they are \(\xi+r_7,-\xi-r_7\),
where \(r_7=[X^7]R\). Indeed if \(s_4=[X^4]S_5\) and
\(\rho=I((1-X)J_7^2)\), then
\(I(\Xi X^4)+(\xi+s_4)I(\Xi X^3)=-\rho\).
The \(R_0\) contribution is the leading Jacobi norm in degree
seven, and the \(V\) contribution follows from
\(I(B V S_4)=I((X-1)J_7 U)=0\).
This proves the degree-27 finite support identity for
\(\Lambda\) on the fifteen distinct roots of \(\Omega\).

Take weights equal to \(\Lambda\) of the corresponding cardinals.
At \(1,\alpha,\beta,\xi\) they are the positive weights
of the eight-node Radau rule on \((X-1)J_7\).
For example at an old site \(x\) the ratio is
\(I((B/(X-x))T)/(B'(x)T(x))\), since the \(\Xi\) term
in \(L\) is killed by \(\ell\). It is the Radau cardinal
ratio after substituting \(T=S_5/\delta\).
At \(\xi\) it is \(I(B S_4)/(B(\xi)S_4(\xi))\), the same
Radau formula. All Radau weights are positive: the hull
\((X-1)J_7\) gives precision through degree 14 and each
degree-seven cardinal square integrates strictly positively.
The Radau rule is used only for these four masses, not as
the fifteen-site quadrature.

The other eleven weights are
\(w_i=\epsilon/(\Xi(X_i)K'(X_i))=-\delta/(S_4(X_i)K'(X_i))\).
Indeed \(w\Xi\) kills \(P_9\), vanishes at the four locked
sites, and must be a scalar times the top cardinal dual on
the eleven \(K\) sites. Testing \(X^{10}\) gives exactly
\(\epsilon\), by \(\Lambda(\Xi X^{10})=\epsilon\).
These weights and their eleven defect values are live.
On their support \(\Xi=-\eta S_4\) is literally quartic, while
the \(\Xi\) value at each of the other four sites is zero.
Therefore
\[
             b\Xi P_9=0,\qquad b\Xi^2 P_5=0,\qquad
             b\Xi^3 P_1=0
\]
by top cardinal cancellation on the eleven sites: the three
degrees are at most \(9,4+5,8+1\), all less than ten.
The cubic family is needed for three size-four inputs at a root.

## Literal early defect and short causal correction

Use the eight literal old rows at the scale above, their
degree-five decoder \(D\), and \(ED,JD\) its late reflected
evaluation and its forward primitive from zero. The late-to-old
block is
\[
                  JD-NED+\Xi [c^3]D.
\]
The actual late-to-late block is \(N\). In particular the
genuine bush input \(c^3\) has zero decoder residual, so its
primitive discrepancy is exactly \(\Xi\) at all twelve new
rows, and nonzero at eleven of them. Row sums are unchanged.

Put \(F=B^2,\ \sigma=-F'(X)\), the latter the forward
derivative. Begin with \(N_i=(F_i/\sigma(\xi))e_\xi^\top\)
at every late row. The divisor is strictly nonzero.
This is causal since \(\xi\) is the first *new* row, and
it pays \(N\sigma=F\) and \(N(\Xi P_2)=0\). Then correct
the last row by the weighted column discrepancy for
\(D_0=N^\top w-wX\), divided by its live weight. That discrepancy
kills \(\Xi P_2\) by the scalar identities and \(\sigma\) by
\(I(F)=I(X\sigma)\), so neither restore changes. Scalar precision
applies: old copy values in \(F,\sigma\) vanish.

For \(D_1=N^\top(wX)-wX^2/2\), introduce equal and opposite
weighted row corrections on the last two receivers, with donor
support in their common first eleven available columns. The
effect on \(D_1\) is this donor vector times the actual nonzero
gap of the two receivers. Solve against the seven vectors
\(BP_3+\Xi P_2\); the stated seven-column minor is nonzero,
also by strict outward replay. The donor correction thus kills
\(\Xi P_2\), and it kills \(\sigma\in BP_3\) since \(D_1^\top\sigma=0\)
already by \(I(XF)=I(X^2\sigma/2)\). The two receiver corrections
preserve true \(D_0=0\). They give true \(D_1\perp BP_3+\Xi P_2\).
All operations use actual weighted row entries; no old zero-mass
coordinate was divided by.

## Exact ordinary scope

Through size five the old decoder is pure. The only primitive
defect for any child of size at most five is at size four, and
is a constant times \(\Xi\). Indeed a size-five actual residual
is a multiple of \(\Xi\) and is killed by \(N\), and the
released old coefficient of its pure degree-four decoder is zero.
For size six the old decoder discrepancy is a multiple of
\(\sigma\), with primitive \(F\); the late stage discrepancy
from the size-four child is in \(\Xi P_1\). The paid \(\sigma\)
restore and \(N(\Xi P_2)=0\) yield a pure size-six primitive
plus the released \(\Xi\) response. The old physical outputs
are pure on their three genuine copy slots throughout.
Thus any root through fourteen with children of size at most six
uses, after expanding its actual product, precisely the scalar
family and the proven linear, square and cubic defect budgets:
for \(j\) marked children, their polynomial factor outside
\(\Xi^j\) has degree at most \(13-4j\), and \(j\le3\).

The actual old/new lift for \(j=0,1\) is the raw folded
integration-by-parts lift of \(D_j\): the extra old response
drops out by \(b X^j\Xi=0\). The actual residual span through
size seven lies in \(BP_3+\Xi P_2\), because the old polynomial
difference has the three-copy factor and degree at most six;
a size-at-most-seven stage root has at most one size-four
defect child and at most two remaining degrees.
For ordinary order nine a root with a child of size at least
seven has a unique such child and at most one other leaf.
Use \(D_0=0\) on any input and \(D_1\perp Z_7\) for the
one-pad comparison. The exact integrated-weight comparison
reduces the original root to smaller size or smaller largest
child by putting a clock leaf on that child's own root.
Together with the shallow proof this pays every ordinary
condition through nine.

The independent literal replay checks 486 conditions through nine
and 4,937 max-child-six conditions through fourteen. The first
size-ten failure (two leaves with the size-seven bush) has
\[
  b^\top[c^2\odot A(c^6)]-1/70
      \in (1202257,1202258)/10^9 .
\]
There are 374 strict failures among the 719 size-ten tests.
The lower order equalities are the exact proof above,
not deductions from outward zero containment.

## Replay

    python3 -B scalar.py
    python3 -B literal.py
    sha256sum -c SHA256SUMS

Python 3 and python-flint; the standalone scalar script needs no
external source. The literal script additionally reads the linked
eight-old JSON at its sibling location. The replay never treats an
approximate algebraic center as an exact clock.
