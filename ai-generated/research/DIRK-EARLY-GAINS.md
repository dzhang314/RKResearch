# One interpolation argument for the early DIRK rank gains

For either [word filtration](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations)
of a lower triangular method, write \(f_h=\dim F_h\) for the rank
of the zero-model columns through grade \(h\). Over a field with
\(p!\ne0\), at word order \(p\ge12\) we have
\[
\begin{aligned}
 f_6&\ge f_3+4,\\
 f_7=f_6+1 &\implies f_6\ge f_5+2,\quad f_6\ge f_4+4,\\
 f_{h+1}&\ge f_h+2 \qquad(7\le h\le p-5).
\end{aligned}                                                     \tag{1}
\]
In particular \(f_7\ge f_3+6\): if the seventh gain is single
use the second line and strict growth, otherwise use the first.
The two cumulative gains through grades six and seven count
separate extra dimensions. The written argument has an
[exact arithmetic replay](dirk-early-gains.py). A separate
[native Lean proof](../lean/RKCert/ReviewedNative/Chronological/DIRKWordEarlyCount.lean)
now certifies the cumulative threshold-six count over nonzero commutative
unital rings for word order at least 12. It does not certify the later
third-and-higher threshold improvements.

The idea is to look at the first few rows after eliminating \(F_h\).
If only one direction is gained, both the clock and primitive errors
are multiples of that direction. Each successive row must then fit
a polynomial of one higher degree. The single primitive diagonal
on that row prescribes a coefficient that cannot work twice.
At the two shortest lengths we need extra equations, supplied by
interpolation **before** eliminating the pure columns.

## What a single gain would imply

Write \(Y,N,v,S\) for the clock, primitive, constant column and
opposite constant functional. These are \(C,A,\mathbf1,\mathbf b^{\mathsf T}\)
forward and \(I-C,A^{\mathsf T},\mathbf b,\mathbf1^{\mathsf T}\)
backward, reversing all coordinates in the latter case.
The word pairing gives
\[
 S(Y^k v)=1/(k+1)\ (k<p),\qquad SY^k F_h=0\ (h+k<p).
\]
Both operators raise grade by at most one, and
\(NY^jv-Y^{j+1}v/(j+1)\in F_{j+1}\).
The needed unit gains also follow directly: a plateau starting at
grade at least two is invariant under both operators and contains
the second and third scalar discrepancies. The causal same-clock
quotient still has a nonzero \(Yv\) by its scalar moment. At its
first nonzero row the two primitive advances require the same
diagonal to be both half and one third of its nonzero clock.

Assume \(5\le h\le p-5\) and \(f_{h+1}-f_h\le1\). Set
\(m=\min(h,7)\). Interpolate onto \(F_h\) on its earliest
independent evaluation rows: denote this operator by \(I\).
Let \(\pi\) subtract the interpolant and delete those pivot rows;
let \(E\) reinsert zeros. These are causal operations: each pivot
coefficient needed through a given row is determined by the pivots
already encountered. In particular \(X=\pi YE\) is diagonal and
\(B=\pi NE\) lower triangular.

Put \(p_j=\pi Y^j v\), \(\ell_j=I Y^jv\). The first five positive
powers project to independent columns by pairing a relation in
\(F_h\) against \(SY^i\), \(0\le i<5\). The resulting shifted
Cauchy matrix has denominators at most ten. All \(p_1,\ldots,p_m\)
are individually nonzero by their scalar moments.

Write \(\pi F_{h+1}=\mathbb F u\). For \(z\in F_h\) write
\(\pi Yz=u\omega(z),\ \pi Nz=u\alpha(z)\), taking zero functionals
if the gain is zero. Both functionals kill \(F_{h-1}\). Then
\[
 p_{j+1}=Xp_j+w_j u,\qquad
 p_{j+1}/(j+1)=Bp_j+a_j u \qquad(1\le j\le m).                     \tag{2}
\]
Here \(w_j=\omega(\ell_j)\), \(a_j=\alpha(\ell_j)\) for
\(j\le m-1\); the last primitive discrepancy need only belong
to \(F_{h+1}\). Also \(p_1\in\operatorname{im}X+\mathbb F u\).
At the first row reading any of the inputs \(p_1,\ldots,p_m\),
\(u\) is nonzero. Otherwise the exact clock advances imply
that \(p_1\) and the clock are both nonzero there, using the
constant's clock relation. The first two primitive advances would
require the diagonal to equal both half and one third of that clock.
This also rules out zero gain.

### The errors remember the earlier ranks

We will use two facts:
\[
\begin{aligned}
 f_h-f_{h-1}=1 &\implies (w_j)_{1\le j<m},(a_j)_{1\le j<m}
                      \text{ are linearly dependent},\\
 \operatorname{rank}
 \left(w_j,a_j,w_{j+1},a_{j+1},
       \frac{w_{j+1}}{j+1},\frac{a_{j+1}}{j+1}\right)_{j=1}^{m-2}
     &\le f_h-f_{h-2}.                                           \tag{3}
\end{aligned}
\]
The first is immediate. For the second, the six columns evaluate
\(\omega,\alpha\) on \(\ell_j,IY\ell_j,IN\ell_j\). These six
functionals on \(F_h\) kill \(F_{h-2}\).

To verify those evaluations, \(IY\ell_j=\ell_{j+1}\) by
diagonality. For the primitive, let \(i\) be the first nonzero
row of \(u\). We just proved that \(Y^jv-\ell_j\) vanishes before
\(i\), including all earlier pivots. Its \(N\)-image also vanishes
there. The interpolant of that image vanishes **through** \(i\),
since \(i\) itself is not a pivot. Hence both functionals kill
that interpolant, by reading \(\pi Y,\pi N\) at \(i\).
Finally \(NY^jv-Y^{j+1}v/(j+1)\in F_{h-1}\) for \(j\le m-2\).
This proves (3).

### The leading entries

Keep a maximal set of earliest independent rows of
\((p_1,\ldots,p_m)\). Reconstruct skipped input rows from earlier
ones when computing \(B\); simply restrict \(X,u\) and all outputs.
Thus (2) persists, \(B\) remains lower triangular, the constant's
clock relation survives by restriction, and the inputs span a
space of dimension at least five with none of them zero.
Normalize \(u_1=1\), rescaling both error lists accordingly. Put
\[
 s_j=(p_j)_1,\qquad t=X_{11},\qquad d=B_{11}.
\]
Then \(w_j=s_{j+1}-t s_j,\ a_j=s_{j+1}/(j+1)-d s_j\).
Subtracting the two errors in (2) gives
\[
 n\widehat B p_{n-1}=X p_{n-1}-t s_{n-1}u,\qquad
 \widehat B=B-du e_1^{\mathsf T},\qquad 2\le n\le m+1 .             \tag{4}
\]
Even the last equation uses only the two congruences on input \(m\).

In the **rank inequality** of (3) one may replace \(a_j\) by
\(s_{j+1}/(j+1)\). Indeed, for any left kernel vector let
\(P=\sum_{j=1}^{m-2}\lambda_j x^j\) be its polynomial, and let
\(s(x^j)=s_j,\ Jx^j=x^{j+1}/(j+1)\). Then
\(s(xQ)=t s(Q),\ s(JQ)=d s(Q)\) for \(Q=P,xP,JP\).
Since \(xJP=J(xP)+J^2P\), we get \(d^2s(P)=0\).
Thus this same vector kills the three added columns
\(d s_j,d s_{j+1},d s_{j+1}/(j+1)\). We keep the **original**
errors in the linear dependence assertion.

Three simple exclusions will be useful.

* The zero clock is unique if present and its \(u\)-entry is
  nonzero: a row killing \(X,u\) kills \(p_1\) and then every input.
* No three consecutive \(s_j\) vanish. The latter two inputs
  would be positive powers of \(X\) on the first, hence start at
  the same nonzero clock. Equation (4) requires distinct diagonal
  values there. When \(t=0\) even two consecutive zeros are
  impossible, since their inputs already start after the zero clock.
* Two disjoint pairs of consecutive zeros are also impossible.
  For each pair the successor is \(X\) times its predecessor.
  Both predecessors must therefore start at the unique zero clock
  or (4) already conflicts. Cancel their initial entries by a
  linear combination. At the first later nonzero entry of either
  predecessor, if both are nonzero compare (4) on their successors;
  if only one is nonzero compare the combination and its corresponding
  successor. Both comparisons impose distinct diagonals at a
  nonzero clock.

## Polynomial continuation

The [Lean scalar lemma](../lean/RKCert/ReviewedNative/Chronological/DIRKPolynomialContinuation.lean)
checks the continuation below from the row recurrences, paid samples,
and the failure of a lower-degree fit. The chronological rank cases
that supply the remaining hypotheses remain outside the certificate.
The [compressed-row client](../lean/RKCert/ReviewedNative/Chronological/DIRKPolynomialContinuationRows.lean)
derives the no-fit hypothesis from independence of the actual row
profiles and computes the polynomial from the primitive taps.

Suppose scalars \(v_1,\ldots,v_m\) satisfy
\[
 n v_{n-1}=(\gamma+\delta n)v_n\quad(2\le n\le m),\qquad
 s_{n-1}=L(n)v_{n-1}\quad(2\le n\le m+1).
\]
Suppose the first \(q+1\) rows of \(p_{n-1}\) are \(v_{n-1}\)
times a polynomial basis through degree \(q\), where
\(\deg L\le q\). For the next row of clock \(y\), assume at least
\(q+3\) of \(v_2,\ldots,v_m\) are nonzero, and \(L(0)\ne0\)
if \(y=0\). Then this row has the form \(R(n)v_{n-1}\) with
\(\deg R=q+1\) and
\[
 y\delta=1,\qquad
 n(R(n+1)-bL(n+1))=(\gamma+\delta n)(yR(n)-tb L(n)),                \tag{5}
\]
where \(b\) is its entry of \(u\). In particular
\[
 \gamma/\delta=q+1\quad
           \text{if } t\delta=1\ \text{or}\ \deg L<q .              \tag{6}
\]
This is the key conflict on consecutive rows.

Indeed, write \(z_j\) for the new row of \(p_j\), \(h_*\) for its
diagonal in \(\widehat B\), and \(Q\) for the preceding taps applied
to the polynomial basis, of degree at most \(q\). By (4)
\[
 D(n)z_{n-1}=F(n)v_{n-1},\qquad
 D(n)=y-nh_*,\quad F(n)=tbL(n)+nQ(n).
\]
The polynomial \(D\) is not identically zero: otherwise \(F\)
vanishes on at least \(q+3\) samples, contradicting
\(tbL(0)\ne0\) by the zero-clock condition.
Insert this expression into the clock advance, clearing
\(D(n),D(n+1)\) and cancelling the nonzero sample \(n\). This gives
\[
 (F(n+1)-bL(n+1)D(n+1))D(n)
   =(\gamma+\delta n)(yQ(n)+tbh_* L(n))D(n+1).
\]
Both sides have degree at most \(q+2\), and equality holds
wherever \(v_n\ne0,\ 2\le n\le m\), hence identically.

If \(h_*\ne0\), evaluating at \(n=y/h_*-1\) gives \(F(y/h_*)=0\).
Thus \(R=F/D\) is polynomial of degree at most \(q\) and satisfies
the polynomial identity in (5) by cancellation. The predicted
and actual rows can differ only at a root of \(D\), but their
difference propagates by multiplication by \(y\) via the clock
relation. When \(y\ne0\) a single exceptional entry is impossible;
when \(y=0\) the root is outside the samples. This contradicts
independence. Hence \(h_*=0,\ y\ne0\) and \(R=F/y\) has degree
exactly \(q+1\). Comparing leading coefficients gives \(y\delta=1\).
In the equation for \(n(R(n+1)-R(n))\), the correction from \(L\)
has degree below \(q+1\) in either case of (6), giving (6).

## When the errors are proportional

The [Lean opening contradiction](../lean/RKCert/ReviewedNative/Chronological/DIRKProportionalOpening.lean)
rules out four independent sampled rows in the six-input nondegenerate
proportional case, given the compressed causal taps and clock guard.
It derives the row fits before comparing the two continuation ratios.
The extraction from an actual tableau and the other rank cases remain separate.

First take \(m=5,6\) and suppose \(f_h-f_{h-1}=1\). For five
inputs also suppose \(f_h-f_{h-2}=2\), exactly the two equalities
needed to contradict a failure of the first line of (1).
Then the minor on \(w_j,w_{j+1},w_{j+1}/(j+1)\) in (3) gives
\[
          \Delta=w_1w_3w_4-3w_2^2w_4+2w_2w_3^2=0
                         \qquad(m=5).                           \tag{7}
\]

If all \(w_j=0\) through \(j=m-1\), then \(s_j\) is a nonzero
geometric progression with ratio \(t\). Apply (5) with \(v_j=s_j\),
\(L=1,\ \gamma=0,\ \delta=1/t,\ q=0\); (6) contradicts \(\gamma=0\).
Otherwise (3) gives \(a_j=\mu w_j\) through \(j=m-1\), so
\[
                 n(d-\mu t)s_{n-1}=(1-\mu n)s_n
                                  \quad(2\le n\le m).
\]
If \(d=\mu t\), only the first and at most one more entry of \(s\)
can survive. For six inputs this forces a zero triple or two
disjoint zero pairs. For five, only support contained in
\(\{1,3\}\) or \(\{1,4\}\) remains. Then \(t\ne0\) by the zero
pair, and (7) gives respectively \(2s_3^3t^2=0\) or
\(s_1s_4^2t^2=0\), forcing a zero triple.

Otherwise \(v_j=s_j\) satisfies the recurrence of (5) with
\(L=1,\ \gamma=1/(d-\mu t),\ \delta=-\mu\gamma\).
The entries \(s_3,\ldots,s_m\) are nonzero, since a zero would
propagate backwards to a zero triple. Apply (5) at \(q=0\).
For five inputs, normalize \(s_5=1\); substituting the recurrence
backwards gives
\[
       \Delta=-\gamma(\gamma+4\delta)(\gamma+5\delta)^2
                               (t\delta-1)^2/6000 .
\]
Thus \(t\delta=1\), and (6) at \(q=0\) forces \(\gamma/\delta=1\).
Now \(s_2\ne0\) as well, so (6) at \(q=1\) would give two instead.
For six inputs the four nonzero entries \(s_3,\ldots,s_6\)
already suffice at \(q=1\), giving \(\gamma/\delta=2\).
Then \(s_2\ne0\) and \(q=2\) gives three, again impossible.

## Six or seven inputs without proportionality

For six inputs suppose \(f_h-f_{h-2}\le3\). For seven make no
assumption on earlier gains. Only in the six-input case use the
following minor of (3), after the rank-preserving replacement:
\[
 M=\det\left(s_n-t s_{n-1},\,s_n/n,\,s_{n+1}/(n+1),\,
                    s_{n+1}/(n(n+1))\right)_{n=2}^5=0.            \tag{8}
\]

Write \(z_j=(p_j)_2,\ x=X_{22},\ b=u_2,\
c=\widehat B_{22},\ e=\widehat B_{21}\). By (4)
\[
              (x-nc)z_{n-1}=(tb+ne)s_{n-1}.
\]

**Independent affine factors.** If \(K=xe+tbc\ne0\),
the two factors have no common zero. For unique scalars \(v_j\)
we have
\[
 (s_{n-1},z_{n-1})=(x-nc,tb+ne)v_{n-1}.
\]
The second-row clock recurrence now gives
\[
 n v_{n-1}=(\gamma+\delta n)v_n,\qquad
 \delta=(e+bc)/K,\qquad \gamma=\delta+b(t-x)/K .
\]
As above \(v_3,\ldots,v_m\ne0\). The first two rows span affine
polynomials times these scalars, so apply (5) at \(q=1\)
with \(L(n)=x-nc\) (if the next clock is zero then \(x\ne0\)).
In particular \(\delta\ne0\).

For seven inputs we have five nonzero samples at \(q=2\).
Equation (6) gives \(\gamma/\delta=3\), hence \(v_2\ne0\).
The six samples now permit \(q=3\), which gives four instead.

For six inputs \(t\delta\ne1\): otherwise (6) at \(q=1\)
forces \(\gamma/\delta=2\), making \(v_2\ne0\), and (6) at
\(q=2\) would give three. But normalizing \(v_6=1\) yields
\[
 M=\frac{c^3\delta(\gamma+4\delta)(\gamma+5\delta)^2
       (\gamma+6\delta)^3(t\delta-1)(c\gamma-c\delta+\delta x)}
        {77760000}.
\]
The factors \(\gamma+k\delta\) for \(k=4,5,6\) are nonzero.
The last factor is
\[
 c(\gamma-\delta)+\delta x
 =\bigl(cb(t-x)+x(e+bc)\bigr)/K=1.
\]
Thus \(c=0\), and \(s_j=xv_j\) satisfies the same continuation
recurrence. The six-input argument with \(L=1\) now applies:
\(q=1,2\) prescribe incompatible ratios, even if the constant
coefficient of the recurrence vanishes.

**Dependent affine factors.** If \(x=c=0\), then \(tb\ne0\)
by the zero-clock condition, and \(s_j\) is supported in at most
one position, impossible. Otherwise \(K=0\) gives a scalar
\(\lambda\) with \(tb=\lambda x,\ e=-\lambda c\). Then
\(r_j=z_j-\lambda s_j\) is supported only at a single index
\(k\), where \(x=(k+1)c\ne0\); that entry must be nonzero by
independence. The clock recurrence gives
\[
              r_{j+1}-xr_j=(b-\lambda)s_{j+1}\quad(1\le j<m).
\]
Here \(b\ne\lambda\), since a nonzero geometric sequence of
nonzero ratio cannot have singleton support. Thus \(s_j\) is
supported in \(\{1,k,k+1\}\). Seven inputs force a zero triple
or two disjoint zero pairs. For six, only \(k=3,4\) avoid a
zero triple. In either case \(s_k=C,\ s_{k+1}=E\) are nonzero.
For \(k=3\), \(M=-CE^3t/288\); for \(k=4\),
\(M=s_1CE^2t/1200\) with \(s_1\ne0\).
Both require \(t=0\), which forbids the remaining consecutive
zeros. This proves (1).

The [Lean proof for the six-input case](../lean/RKCert/ReviewedNative/Chronological/DIRKDependentAffineSix.lean)
checks the dependent affine split and both literal minors. It takes
the compressed-row equations, the zero-pattern exclusions and
singularity of the displayed minor as hypotheses.
The [native forward-word minor lemma](../lean/RKCert/ReviewedNative/Chronological/DIRKWordSixMinor.lean)
derives that singularity from the two-grade dimension cap and
the existing six-column chronological compression. The compressed
zero-pattern exclusions are separate. The
[native common-exit lemma](../lean/RKCert/ReviewedNative/Chronological/DIRKWordSixExit.lean)
uses the same chronological compression and the one-dimensional exit cap
to derive both recurrences through the seventh output, the centered
primitive identity, and the later zero-clock guard.

## Count

With strict growth, (1) gives \(f_7-f_2\ge7\). For a cutoff
ending at six use \(f_6-f_2\ge5\). From grade eight onward
use the individual steps. Thus the
[balanced two-sided count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends)
can use second threshold **six** for both filtrations. Nothing
is added again for the rooted grade-six surplus. The word-only
stage floors at orders 12–20 are respectively
**15, 18, 20, 23, 25, 28, 30, 33, 35**, and at order 256
this argument alone gives **1,320**. The [third-rank theorem](DIRK-THIRD-GAIN.md#the-sharper-balanced-count)
raises it to **1,322** and improves the same count from order 40 onward. The [higher-rank extension](DIRK-HIGHER-GAIN.md#consequence-for-the-uniform-stage-count) raises it further to **1,330**. Passing to a maximal residue field
gives the same stage bounds over every nonzero commutative
unital ring admitting the method. All sample indices, differences,
denominators and determinant constants above require only prime
units at most \(p\).
