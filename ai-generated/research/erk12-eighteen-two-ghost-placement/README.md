# Literal placements and a seven-row reverse obstruction with two ERK12 zero weights

**Scope.** Let a real width-eighteen strict explicit tableau have
ordinary rooted order at least twelve and exactly two zero output
weights. Here a ghost is a physical zero-weight row, a living
row has nonzero weight, and grade is tree size minus one.

* Necessarily \(f_5=5,\ f_6\in\{6,7\}\).
* If \(f_6=7\), each internal ghost is a literal grade-six pure
  axis and has physical index at most 15. If the actual living
  suffix after the last internal ghost has distinct numerical
  clocks, that last ghost has physical index at most 10.
* If \(f_6=7,\ k=\dim(F_5\cap\ker B)=1\), and the full
  backward room \(W=\operatorname{Ann}(E_6)\) is not clock
  invariant, then the last internal ghost is at most 10
  **without a distinct-clock assumption**. The live quadratic
  defect vanishes, the true head has at least eleven distinct
  living effective labels, and the physical ghost set is
  \(\{1,2\}\) or \(\{2,g\}\) with \(3\le g\le10\).
  The origin-plus-internal case always satisfies the indicated
  backward noninvariance. If the two internal defect reads
  are both nonzero, their clocks and amplitudes are equal,
  and \(g\ne3\).
* If \(f_6=7,\ k=2\) and \(W\) is noninvariant, the live
  quadratic defect again vanishes. One of the two internal
  ghosts is physical 2. The same repetition-safe position
  bound applies when the live quartic head space has the
  full five-dimensional next clock spread, as specified in
  section 5.

This does not exclude all width-eighteen tableaux with two zero
weights and does not raise the unrestricted real lower bound.

## 1. Exact two-ghost ranks

Use the [paid order-twelve flag](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md)
notation \(c=A1,\ C=\operatorname{diag}(c),\ Y=I-C\),
\(B=\operatorname{diag}(b)\), with \(b\) a row. Set \(G=\ker B\),
\(G^\circ=G\cap\{x_1=0\}\), \(H_j=F_j\cap G\).
The last weight is live by trimming and the width-eighteen floor,
so at least one of the two ghosts is internal. The
[pure ghost ingress](../erk12-eighteen-pure-ghost-ingress/README.md)
gives \(H_5\ne0\), \(5\le f_5<f_6\le7\), and
\(\dim H_5\ge f_5+f_6-11\). Every pure has zero physical
origin read. Numerical \(E_6\) has rank \(7+f_6\), with
genuinely separated scalar models.

When \(f_6=7\) the full \(W=\operatorname{Ann}(E_6)=L_5\)
has rank four. All backward ranks through five are sharp,
\(bA=bY,\ c_{18}=1\), and
\[
 h=2bYA-bY^2,\qquad L_j=hP_{j-2}(c)\quad(2\le j\le5).
 \tag{1}
\]
Here \(P_a\) denotes the polynomials of degree at most \(a\).
For (1), use the sharp backward rank-one noninvariance
at \(L_2\) used in the
[six-pure-surplus packet](../erk12-eighteen-six-pure-surplus/README.md#1-the-full-sharp-terminal-chart-survives-one-extra-pure-dimension);
at \(L_3,L_4\) the paid outgoing Hermite gain rules out
invariance because only one new dimension is available. Those
comparisons give (1) even when \(L_5\) itself is clock invariant.
They make no all-live assumption.

If \(f_5=6\), the ingress requires \(H_5=G\) and both
ghosts internal. Then \(BF_5=W=hP_3(c)\). Were \(W\)
invariant, it would lift through \(G\subset F_5\), making
\(F_5\) invariant, contrary to the forward outgoing Hermite
gain. Thus \(h\) has at least five distinct active labels.
In \(hP_3(c)\) no nonzero row is supported on one clock:
its polynomial would have at least four other zeros. Any
nonzero invariant subspace of this row space would have
a clock-localized row, by finite diagonal interpolation.
Consequently the maximal invariant core \(U\subset F_5\)
is exactly \(G\), and \(r=6-\dim U=4\).
The already checked
[six-pure-surplus exclusion](../erk12-eighteen-six-pure-surplus/README.md)
rules out precisely that entire real \(r=4\) chart. This
proves \(f_5=5\).

At \(f_6=7\) with \(k=1\), \(BF_5=W\) vanishes on both
ghost coordinates. With \(k=2\), the literal plane
\(G=H_5\) is already contained in \(E_6\), so again \(W\)
vanishes on both ghosts. Thus **both ghost axes lie in
\(E_6\)** and \(h\) is zero on them, in either case.
Any internal such axis has zero scalar model: its origin
read and its six ordinary moments through degree five are
zero, so the fixed anchored Gram proves it is pure.
Also \(e_{18}\in E_6\) by (1) and its zero terminal reads.
Thus \(F_5\) vanishes at physical 18 by a paid product.

At \(f_6=6\), \(F_6=F_5+CF_5\) by pure noninvariance
and the one available dimension. For two internal ghosts,
\(\dim H_6\ge1\), and if it is one then \(H_5=H_6\)
is an invariant line. It is either a literal axis or
a mixed line at two equal numerical clocks. In particular
if a late ghost is not in \(H_6\) and the two clocks
are unequal, the other ghost's actual axis is already
in \(F_5\). For an origin-plus-internal pair \(H_5\)
and \(H_6\) are exactly the internal axis. The physical
origin need not lie in \(E_6\) in this \(f_6=6\) case.
In fact if \(bA=bY\) and \(\dim L_5=5\), it cannot:
then \(e_{18}\in E_6\) and the true \(F_5+CF_5\)
vanishes at the terminal, whereas an \(E_6\) physical
origin axis with \(b_1=0\) has model \(L_6\), the shifted
Legendre polynomial with \(L_6(0)=L_6(1)=1\).

A **literal** internal ghost axis in \(F_6\), at either
value of \(f_6\), must be at physical index at most 15.
Indeed \(bA e_g=bA^2e_g=0\). The
[weighted order-eleven support floor](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md)
applied to the real \(bA\) gives
\((bA)_{17}=b_{18}A_{18,17}\ne0\), ruling out \(g=17\).
At \(g=16\) the sole two-edge path is \(16\to17\to18\),
so \(A_{17,16}=0\), then \(A_{18,16}=0\) from \(bAe_{16}=0\).
The entirely zero outgoing column of a zero-weight row
can be deleted, contradicting the width floor. This reasoning
does not infer any earlier subdiagonal edge from a global rank.

## 2. Exact low operations on the true living reverse

Continue with \(f_6=7\). On the actual living submatrix,
reverse the physical order and write
\[
 T=B_L^{-1}A_{LL}^{\mathsf T}B_L,\qquad y=1-c,\qquad
 w_i=h_i/b_i .
\]
This matrix is strict in the reversed order, and the true
row sums are \(y\), since \(bA=bY\). Its first numerical
clock is \(y_{18}=0\) with \(w_{18}=0\). Physical 17 is
living, and \(y_{17}\ne0\) by
\(b_{17}y_{17}=(bA)_{17}\ne0\); hence
\(w_{17}=-y_{17}^2\ne0\) by the actual first reverse
quadratic read. The notation \(J\) below denotes primitive
from zero in the reverse scalar variable \(X\).

The identities used for the entire living reverse are
\[
 \begin{split}
   T p(y)&=(Jp)(y)+wQ(y) \quad(\deg p\le4),\\
   T(wq(y))&=wR(y) \quad(\deg q\le2).
 \end{split}                                                   \tag{2}
\]
If \(p\) is nonconstant one can take \(\deg Q\le\deg p-1\),
and \(Q=0\) for a constant; in the second line
\(\deg R\le\deg q+1\). These are the true scalar rows
\(bY^i A-bY^{i+1}/(i+1)\in L_{i+1}\) and true
\(hY^i A\in L_{i+3}\) of (1). Restriction really loses
no input to these rows since both \(b\) and \(h\) are
zero on the two ghosts. No claim of ordinary rooted
order twelve for \(T\) is made. The paid moments needed
below are \(bY^i1=1/(i+1)\) and \(bY^i w=0\), on
the living rows at all stated degrees.

We record a reusable precise reverse-prefix rule. Take a
physical initial segment of this strict living reverse.
Suppose a nonzero scalar polynomial \(R\) of degree at
most one and \(P\) of degree at most three satisfy
\(R(y)w=P(y)\) at every actual row in the segment.
Each of these alternatives is impossible:

1. At least seven numerical labels in the segment are distinct.
2. \(R\) is constant, \(\deg P\le2\), and the segment contains
   at least six distinct labels.
3. There are six distinct numerical labels in the segment,
   five represented once, and a single repeated pair at
   \(\rho\) with distinct actual amplitudes \(w\).
   Here \(R=X-\rho\), \(P=R\,Q\) with \(\deg Q\le2\).

In all uses the segment contains physical 18 and 17.
Neither the reverse clocks nor their ranges are ordered
numerically.

**Proof.** Since \(w_{18}=0\) we have \(P(0)=0\).
If \(P=0\), \(R\) must vanish at the first nonzero
reverse clock \(t=y_{17}\). At the first subsequent
nonzero clock \(x\ne t\) all earlier nonzero clocks
are \(t\), and this new row has \(w=0\).
Its exact scalar reads for \(X,X^2,X^3\) in (2), using
the pooled tap into the former clock \(t\), force both
\(t=2x/3\) and \(t^2=x^2/2\), incompatible.

For \(i=0,1\), define the genuine difference
\[
 T\big[y^i(R(y)w-P(y))\big]
            =w M_i(y)-J(X^iP)(y),\qquad \deg M_i\le i+2 .
\]
On the segment this is zero by numerical strictness.
Multiplication by \(R(y)\) gives the polynomial comparisons
\[
                    P M_i=R\,J(X^iP) \quad (i=0,1).          \tag{3}
\]
In case 1, the degrees are at most 5 and 6; in case 2,
at most 4 and 5. Hence these are true identities, not
just reads. In case 3, the distinct pair amplitudes
force \(M_i(\rho)=J(X^iP)(\rho)=0\), by subtracting
their two actual equations. At the five singleton
clocks use \(w=Q(y)\) instead. The polynomial
\(Q M_i-J(X^iP)\) has degree at most 4 and 5 and
vanishes at those five singletons and at \(\rho\);
thus (3) holds here too.

If \(P\) and \(R\) are coprime, \(P\mid JP\) in
(3) forces \(P\) to be a monomial. To see this, count
multiplicities in a splitting field. The zero root
of \(P\) gains one in \(JP\), and every nonzero root
would also gain one because \((JP)'=P\) and the
divisibility guarantees that \(JP\) vanishes there.
The primitive's degree allows just one extra root
multiplicity. This argument also covers a constant \(R\).

Otherwise \(R\) is affine. Scale it to be \(X-\rho\)
and write \(P=R\,Q\), \(\deg Q\le2\). The two equations
(3) give \(Q\mid JP,J(XP)\). If \(t\ne0\) is a root
of \(Q\), rescale \(X=tZ\). In the linear \(Q\) case
this says the affine \(R(tZ)\) is orthogonal through
degree one for the weight \(1-Z\), impossible by the
fixed two-by-two moment Gram. In the quadratic case,
with other root \(s\), it says \(R(tZ)(Z-s/t)\) is
orthogonal through degree one for that weight.
It is a nonzero quadratic proportional to
\(10Z^2-8Z+1\). In particular \(s/t\ne0\); repeating
at \(s\) says \(t/s\) is a root of the same polynomial.
The polynomial and its reciprocal have difference
\(9(Z^2-1)\) and neither \(1\) nor \(-1\) is a common
root. This excludes also repeated or nonreal roots
and uses no sign of the original clocks.

Therefore \(Q=\lambda X^q\). If \(P\) is not already
a monomial, then \(q=1\) or \(2\), and \(\rho\ne0\)
since \(P(0)=0\). At any actual pole row in the
initial segment there is still no amplitude exception.
Indeed (3) reads \(M_0=JP/Q\), while the original
numerical advance equality is \((w-Q)M_0=0\).
At \(X=\rho\) the scalar quotient is
\[
          (JP/Q)(\rho)=
             \rho^2\left(\frac1{q+2}-\frac1{q+1}\right)\ne0.
\]
So \(w=Q\) on the entire segment. There are at least
six distinct labels, and replacing \((R,P)\) by
\((1,Q)\) gives case 2 and its true comparisons.
Thus in every retained case one may take \(P=\lambda X^m\)
nonzero a monomial in (3).

Let \(Z=R(y)w-P(y)\). In that monomial case (3) for
\(i=1\) gives the actual global strict relation
\[
                   T(yZ)=\frac{y^2 Z}{m+2}.
\]
If \(yZ\) were nonzero at any row, its first reverse
physical nonzero read would violate this equality.
Then \(b(yZ)=0\), but \(b\,yR(y)w=0\) and
\(b\,y P(y)=\lambda/(m+2)\ne0\) by the true moments.
This final contradiction proves the rule. The entire
prefix rule works in characteristic zero, using the
fixed moment Gram and reciprocal calculation checked
in the scalar companion.

## 3. A tail support bound with and without clock repetitions

Let \(g\) be the latest physical internal ghost and
\(v=Ae_g\). This is genuine \(F_7\), supported on the
actual living suffix strictly after \(g\). The actual
observations are
\[
              bY^i v=0\quad(0\le i\le4),\qquad
              hY^i v=0\quad(0\le i\le2).                       \tag{4}
\]
The first is an ordinary mark on a grade-seven pure;
the second is the paid backward row of grade \(2+i\).
They are true observations of the column, not pooled
substitutes for actual matrix entries.

If the suffix has at most seven rows, and its clocks
are all distinct, write its hull \(H\) on the distinct
\(y\) labels. At most five sites imply \(v=0\) by the
first Vandermonde in (4). At six sites, a nonzero column
forces \(b_i v_i=\nu/H'(y_i)\), \(\nu\ne0\).
The three second tests force \(w=P(y)\) with \(\deg P\le2\).
Seven sites instead give
\[
 b_i v_i=R(y_i)/H'(y_i),\qquad
 b_i w_i v_i=P(y_i)/H'(y_i),\qquad
     0\ne R\in P_1,\quad P\in P_3 .
\]
Thus \(Rw=P\) on the entire actual reverse prefix,
even at a root of \(R\); no ratio at that root is
taken. The two cases are excluded by section 2.
The surviving possibility \(v=0\) would permit
deletion, so \(g\le10\) in the indicated distinct-suffix
chart. No clock assumption is used before this suffix.

The same bound is **repetition-safe** whenever the actual
living suffix has these local properties: each clock
has at most two physical living reads, and two have
unequal \(w\). If the suffix has at most five labels,
the first tests in (4) clear each pool of \(bv\).
Only pairs can remain, and there are at most three
pairs. Apply the second Vandermonde through degree two
to the pools of \(h_i v_i=b_i w_i v_i\). The two independent amplitudes
at each pair clear both actual coefficients. The same
argument works whenever all first pools vanish.
For at most seven actual rows the sole remaining
repetition is six distinct labels with one pair.
If the first pools do not all vanish, each is a
common nonzero multiple of \(1/H'\) on those six
labels. Dividing second by first pools defines the
pooled amplitude \(\bar w\), a polynomial of degree
at most two on these six labels by the same three
second moments. On each singleton \(\bar w=w\),
and \(R=X-\rho,\ P=R\bar w\) fits all seven actual
rows, where \(\rho\) is the pair's clock. Case 3 of
section 2 excludes it without discarding either peer.
This includes a pair at \(y=0\).

## 4. One grade-five ghost direction: exact heads and live defect

Assume \(f_6=7,\ k=1\). Then \(W=BF_5\). If one
ghost is the origin, \(H_5\) is the full internal
ghost line. Were \(W\) invariant, for each \(Cf\)
with \(f\in F_5\) its live read could be lifted back
to \(F_5\) and the difference would be in that same
internal line (both first coordinates are zero).
Thus \(F_5\) would be invariant, impossible. In the
two-internal case retain the noninvariance premise
of this section.

Now \(W=hP_3(c)\) has at least five distinct active
labels and no clock-localized rows. The living
restriction of \(F_5\) is \(wP_3(c)\); \(F_6\)
contains its first clock shift, with living reads
\(wP_4(c)\). With two internal ghosts, \(G\subset F_6\)
and dimensions give exactly
\[
                            F_6=G+wP_4(c) .
\]
Here choose the full coordinate \(w\) zero on ghosts.
The whole \(F_6\) is terminal-zero because \(h_{18}=0\)
and the two ghost axes are not terminal. Hence the true
\(e_{18}\) profile has normalized model \(XD(X)\),
with \(D=L_6'/42\) the degree-five fixed Lobatto factor.
The grade-six origin axis is genuine \(E_6\) since
\(W=BF_5\) vanishes at the literal origin. Its anchored
model likewise normalizes at terminal, though only the
terminal model is needed below.

With the origin ghost and the other internal,
\(F_6\) instead consists of the internal axis,
\(wP_4(c)\), and the true extra
\(\eta=e_1-L_6(c)\). The actual \(e_1\in E_6\)
has scalar model \(L_6\) because its six ordinary
moments are zero and its physical origin read is one.
In this case \(\eta_{18}=-1\);
the scalar model of \(e_{18}\) is \(\beta XD\),
\(\beta=42 b_{18}\ne0\), by the usual anchored moments.
Cancel its genuine excess \(\eta\)-coordinate.
In the two-internal case use the normalized terminal
profile directly. The resulting actual relation on
every living row except physical 18 is
\[
                  F(c_i)=w_i q(c_i),\qquad \deg q\le4,
       \quad F=\begin{cases}
                XD,&\text{two internal ghosts},\\
                \beta XD+(1-\beta)L_6,&\text{origin ghost}.
               \end{cases}                                  \tag{5}
\]
The sign of \(q\) absorbs the choice of pure remainder.
In both cases \(F\ne0\) has degree at most six.
The literal \(w=0\) terminal is never a head.

On every living numerical fibre the actual \(E_6\)
reads are spanned by \(1,w\): in the origin-ghost
case the extra \(\eta\) is constant on that fibre.
Since \(W\) has no clock-localized row, \(E_6\)
projects onto every literal fibre (and any live
subset thereof). Thus there are at most two living
rows per fibre, with unequal \(w\) at a pair.
This meets the repetition-safe condition of section 3.

Let \(N\) be the number of distinct living labels
where \(w\ne0\). Correct first and square head
moments are
\[
               bC^j w=0\ (0\le j\le9),\qquad
               bC^j w^2=0\ (0\le j\le7).
\]
Use the genuine \(wP_3\) lifts in \(F_5\), not a
pointwise extension of arbitrary higher-grade vectors;
both ghost weights vanish. If \(N\le8\), both pools
vanish at each head label. Each nonzero coincident
\(h\) support row at that label then annihilates
\(E_6\) by the fibre span \(1,w\). This gives \(N\ge5\)
independent rows in a rank-four annihilator, impossible.
If \(N=9\) or 10, the first pools still vanish. The
quadratic pools are a nonzero polynomial of degree at
most \(N-9\le1\) divided by their head hull derivative:
if identically zero the same disjoint rows contradict
rank four. Pair (5) at each head label with \(h\).
It gives \(q\) times the square pool zero. At least
eight nonzero pools force \(q=0\), then all \(N\)
head labels would be roots of the nonzero \(F\) of
degree at most six. Therefore \(N\ge11\).

Let \(d=Ac-c^2/2\). If \(Bd\ne0\), comparing
\(d,Cd,C^2d,C^3d\) in the true \(F_5\) live bank
shows \(d\) is a nonzero constant times \(w\) there
(the comparison degrees are at most four on \(N\)
distinct labels). Rescale this head to agree with
\(d\); the genuine \(d^2,Cd^2\) then fit the head
by a scalar polynomial \(P\) of degree at most two.
The exact \(P\)-weighted rule on living dormant rows
(with \(w=0\)) holds through degree nine by \(P-d\)
and the genuine original moments. There are at least
five distinct such clocks. Otherwise their hull \(K\)
has degree at most four and includes \(1\); \(PK\)
is orthogonal through degree \(9-\deg K\). Below
degree four this contradicts the nonsingular scalar
Gram; at degree four the sole possible degree-six
model is proportional to the ordinary \(L_6\) and
cannot vanish at \(1\). Since there are sixteen living
physical rows and \(N\ge11\), there are exactly eleven
head singletons and five dormant singletons, distinct
within each kind.

The living reverse (2) pays the primitive for every
input \(Y^j(P(1-Y)-w)\) with \(j=1,2\) at its
dormants. The harmless nonzero head rescaling changes
the pure coefficients in (2), not their grades or zeros.
At the first nonzero reverse dormant clock \(a\), strict
predecessor reads are zero and these two integrals
calibrate the reflected polynomial, up to nonzero scale:
\[
                    P_a(Y)=Y^2-\frac65 aY+\frac3{10}a^2 .
\]
At the next reverse dormant clock the true input
\(Y(Y-a)(P_a-w_{\rm scaled})\) gives the next clock
\(3a/4\), by the explicit primitive
\(Y^2(Y-a)^2(4Y-3a)/20\).
All these are strict reads on the living reverse;
no other ghost correction or weighted transpose through
a zero weight is used.

For two internal ghosts the five dormant labels include
the two literal endpoints. Their hull has form
\(X(X-1)S_3\); the exact \(P\)-weighted rule forces
\(P S_3\) proportional to the fixed \(D\) by the
five Jacobi orthogonality tests. The first nonzero
reverse dormant is a fixed omitted root, since
\(P_a(a)\ne0\). Its first integral contradicts the
[fixed omitted-factor gate](../erk12-eighteen-aligned-endpoint-fit/README.md).
For an origin ghost, (5) shows \(P\mid F\) by polynomial
comparison on the eleven head labels and \(F=0\) at
both calibrated nonterminal dormant rows. Reflecting
the coordinate preserves the three-dimensional space
\(\langle L_6,D,XD\rangle\) containing \(F\).
Thus \(P_a\) divides a nonzero polynomial in that
space vanishing at \(a,3a/4\), precisely the two
degree-twelve coprime minor tests in the
[seven-live-defect exit](../erk12-eighteen-sole-ghost-seven-live-defect/README.md#3-the-exact-small-and-large-head-exits).
They apply to this scalar configuration without an
origin weight premise. Hence \(Bd=0\) in both placements.

The true \(d_2=-c_2^2/2\ne0\), since otherwise physical
2 duplicates the origin. Thus physical 2 is a ghost.
If the origin is also a ghost the set is \(\{1,2\}\).
Otherwise section 3 gives the other ghost \(g\le10\).
If \(d\) is nonzero at both ghosts, \(d,Cd\in H_5\)
force equal clocks and \(d,d^2\in H_5\) force equal
nonzero amplitudes. Such a pair at physical 2,3 would
have \(A_{32}c_2=0\), hence \(A_{32}=0\) and equal
literal incoming rows, so one would be deletable.
This rules out \(g=3\) in this two-active-read subcase.

## 5. Other \(f_6=7\) rank alternatives

At \(k=2\), both ghosts are internal and \(G\subset F_5\).
If \(W\) is noninvariant, at least five living \(h\)
labels make the coefficient representation injective.
The living \(F_5\) is \(wS\), with \(S\subset P_3\)
of dimension three. If \(Bd\ne0\) the same first three
clock comparisons force its head coefficient to be a
nonzero constant, yet all four independent powers
\(1,X,X^2,X^3\) would then belong to \(S\).
Thus \(Bd=0\) and physical 2 is a ghost.
If \(S+XS=P_4\), dimensions give the exact same
\(F_6=G+wP_4(c)\) and living fibre separation as in
section 4, so the late-ghost bound 10 is unconditional
on suffix repetitions in that subcase. If
\(\dim(S+XS)=4\), the rank-one polynomial escape lemma
gives \(S=R P_2\) for a nonzero \(\deg R\le1\):
no finite nonzero polynomial subspace is invariant under
multiplication by \(X\). That alternative need not have
the same local \(E_6\) fibre rank and is not covered by
the repetition-safe conclusion unless it proves the
separate two-read condition of section 3.

If \(W\) is invariant, the origin-plus-internal case was
excluded at the start of section 4, so both ghosts are
internal. Then
\[
              F_5+CF_5=B^{-1}(W)
\]
as a numerical subspace, of rank six. Indeed the left
side maps into \(W\), whose dimension is four, with
kernel of dimension at most two; it has rank at least
six by pure noninvariance. The right side has rank six
because \(W\) is entirely living. This is an invariant
rank-six **genuine grade-six** bank. The outgoing
grade-six Hermite gain yields \(f_7\ge9\).
Since \(E_7\) has rank at most fifteen from \(L_4\)
and \(P_6(c)\cap F_7\) has dimension at most one
(origin anchor and the five ordinary moments), this
forces \(f_7=9,\ \dim E_7=15\). The nonzero intersection
is exactly the numerical polynomial \(XJ_5(c)\), with
\(J_5\) the degree-five monic Jacobi polynomial for
\(X\,dX\). This is a measured grade-seven pure, not
a claimed polynomial separation at grade seven.
Clock-invariant \(W\), lower-spread \(k=2\) with repeat
tails, and the general \(f_6=6\) charts remain open.

## 6. Verification and field scope

The written RK argument uses the real upstream stage-floor
and \(r=4\) results. The new annihilator ranks, literal
terminal path tests, and reverse-prefix/tail lemma themselves
use only the indicated characteristic-zero inputs. In
particular the quadratic reciprocal check in section 2 works
over a splitting field, not by imposing positivity on numerical
clocks. The only distinct-clock assumptions are identified
where a Vandermonde is applied to distinct labels or to the
stated distinct suffix; the repeated-pair proof uses their
literal two amplitudes.

Run **python replay.py** for the exact rational two-by-two
Gram, reciprocal and primitive coefficient checks. The
standalone module **ScalarCertificate.lean** checks the
corresponding integer-scaled identities with stock Init.
It does not formalize the RK flags or linear-algebra
reduction. The total two-zero and unrestricted width-eighteen
nonexistence questions remain unsettled.
