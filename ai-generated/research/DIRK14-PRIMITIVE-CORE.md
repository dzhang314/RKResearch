# A primitive-advance obstruction and stronger DIRK stage bounds

The six-dimensional lemma is independent of tableaux, field ordering,
and terminal normalization. It gives a width-free DIRK14 cut in
characteristic zero and, after shifting the primitive advance,
[stage lower bounds over arbitrary rings](#consequence-for-dirk-stage-counts).
These are written proofs with exact symbolic replays, not Lean certificates.

### A one-dimensional error space forces evaluation at zero

**Lemma.** Over any field of characteristic zero let \(B\) be
lower triangular of size six, \(X\) diagonal with entries \(x_i\),
and \(u,p_0,\ldots,p_7\) columns. Assume that \(p_0,\ldots,p_6\)
span and
\[
 Xp_k\equiv p_{k+1},\qquad Bp_k\equiv p_{k+1}/(k+1)
      \pmod{\mathbb F u}\qquad(0\le k\le6).
\]
Then some row \(\lambda\) satisfies
\[
 \lambda B=\lambda X=0,\qquad \lambda u=0,\qquad
 \lambda p_0=1,\qquad\lambda p_j=0\quad(1\le j\le7).
\]
In particular any polynomial \(G\) through degree seven with
\(\sum G_jp_j\in\mathbb F u\) has \(G(0)=0\). No terminal
mark, polynomial orthogonality or RK hypotheses enter the lemma.

**Proof.** A nonzero row killing \(u,B\) suffices: the primitive
advance kills \(p_1,\ldots,p_7\) under this row, and the clock
advance then gives the other assertions after rescaling.
Assume no such row exists. This passes to any leading block by
extension by zero. Write \(P_i(x^j)\) for \(p_j\) on the first
\(i\) rows; within such a block restrict all column and matrix
operations accordingly. Let \(Jx^j=x^{j+1}/(j+1)\).

The first entry of \(u\) is nonzero. Otherwise the first entries
would satisfy \((p_{k+1})_1=x_1(p_k)_1=(k+1)B_{11}(p_k)_1\).
Spanning forces \((p_0)_1\ne0\), then \(x_1=B_{11}=0\) by the
first two steps, a forbidden left kernel row. Any row supported
on one clock and killing \(u\) has its values on \(p_0,\ldots,p_6\)
determined by its value on \(p_0\). Hence the clock multiplicity
is at most two. At clock zero such a row would kill \(p_1,\ldots,p_7\),
hence \(B\) by the primitive advance and spanning. Thus at most one
clock is zero, with nonzero entry in \(u\).

Every singular leading block has nullity one, and \(u\) is not in
its image. After eliminating the nonzero diagonals of \(B\), the
strictly lower triangular matrix on the zero positions has nonzero
consecutive lower links, since otherwise it loses rank. In particular
a nonzero right kernel column starts at the last zero diagonal.

The [three-row argument](DIRK14-STRICT-EIGHTH-RANK.md#a-further-zero-if-both-rows-8-and-9-have-zero-diagonal)
gives \(u_1u_2(x_2-x_1)\ne0\). It needs only independence of the
first three rows across the input columns, the two advances,
\(u_1\ne0\) and the zero-clock observation. Here the input indices
are \(k=0,\ldots,6\), so its \(n=k+1\) ranges from 1 to 7 and the
degree-four identity holds at six points instead of five.
There is no evaluation at denominator zero.

**A short Newton obstruction.** If the first four clocks are
distinct and all four entries of \(u\) nonzero, then
\(p_a\) on those four rows cannot be a nonzero multiple of
\(u\) for \(0\le a\le2\). Indeed, the clock recurrence gives
\((p_{a+j})_i=t u_i H_j(x_i)\) through \(j=5\), with \(t\ne0\)
and \(H_j=x^j+h_1x^{j-1}+\cdots+h_j\). After conjugation by the
diagonal of \(u\), the primitive advance acts on evaluations by
\[
 FH_j=H_{j+1}/(j+D)+\text{constant},\quad 0\le j\le4,\quad D=a+1 .
\]
For \(j=2,3,4\), triangularity applied to \(U_j=\prod_{i\le j}(x-x_i)\)
forces \(FU_j=U_j(x)(x-\rho_j)/(j+D)\). The
[Newton coefficient comparison](DIRK14-STRICT-EIGHTH-RANK.md#three-or-more-zeros-the-newton-comparison)
gives
\[
 \sum_{i\le j}x_i+h_1=(j+D-1)\rho_j,\qquad
 \sum_{i\le j}x_i^2+2h_2-h_1^2=(j+D-1)\rho_j^2.
\]
Subtract consecutive equations and eliminate the new mean:
\((j+D-1)(x_{j+1}-\rho_j)^2=0\) for \(j=2,3\).
Hence \(x_3=\rho_2=\rho_3=x_4\), impossible. This uses no ordering
of the field; the largest input index is \(a+4\le6\).

**Earn a nonmonomial sextic.** The map \(P_6\) through degree six
has a one-dimensional kernel. The [commutator calculation](DIRK14-STRICT-EIGHTH-RANK.md#two-zero-diagonals-in-rows-8-through-12)
maps the image through degree five under \(L=XB-BX-B^2\) into
\(W=\operatorname{span}(u,Xu,Bu)\). This uses advances only
through input six. If that image has dimension five, choose a
nonzero kernel polynomial \(g\) through degree five. Then
\(P_6(xg)\ne0\), since \(g,xg\) are independent, and both
\(P_6(xg),P_6(Jg)\) lie on the line of \(u\). A combination
\(Jg-\mu xg\) in the kernel must vanish by its lowest degree,
so \(g\) is monomial. The same commutator congruence on \(g\)
gives a nontrivial dependence among \(u,Xu,Bu\), since its clock
correction is nonzero. Thus \(L\) has rank at most three whether
the image has dimension five or six. Its diagonal is \(-B_{ii}^2\),
so at least three diagonals of \(B\) vanish.

Suppose \(p_m=0\), \(0\le m\le6\). If \(m\ge1\), then
\(Bp_{m-1},Xp_{m-1}\in\mathbb F u\), hence \(Bp_{m-1}=0\).
The right kernel starts at the last zero diagonal \(l\ge3\).
Thus \((p_{m-1})_1=0\), forcing \(Xp_{m-1}=0\). This makes
\(p_{m-1}\) a nonzero multiple of \(\mathbf e_l\), with \(x_l=0\).
If \(m\ge2\), repeat on the crop ending just before \(l\), where
at least two zero diagonals remain: \((p_{m-2})_1=0\).
Thus \(Xp_{m-2}=p_{m-1}\) on all six rows, impossible at \(l\).

For \(m=0\), the columns \(p_1,\ldots,p_6\) span all rows. For
\(m=1\), the columns \(p_2,\ldots,p_6\) span the five rows other
than \(l\). In either case the clock recurrence forces
\(p_{m+1}\) to be a nonzero multiple of \(u\), the clocks on the
spanned rows distinct and the entries of \(u\) nonzero there.
The omitted clock, if any, is the unique zero and has nonzero
entry of \(u\). Thus the Newton obstruction applies on the
original first four rows with \(a=m+1\), impossible.

Consequently \(p_0,\ldots,p_5\) are a basis and the kernel
sextic \(q\) is nonmonomial. Its constant coefficient is nonzero:
otherwise a nonzero row annihilating \(p_1,\ldots,p_6\) cannot
kill \(u\), since the primitive advances on this basis would make
it kill \(B\). Yet \(P_6(xq-7Jq)\) lies on the line of \(u\)
and in the span of \(p_1,\ldots,p_6\), so vanishes. This makes
\(xq-7Jq\) proportional to \(q\), impossible by lowest degrees.

We also have \(B_{66}=0\). Otherwise \(L\mathbf e_6\) spans
the sixth axis so \(W\) restricts to at most two dimensions on
the first five rows. These are spanned by \(u,Xu\), already
independent on two rows. Columns 3,4,5 of the leading five-row
commutator then vanish by triangularity. This forces zero
diagonals at those indices; the consecutive links are nonzero,
so the vanishing commutator entries there force a triple clock.

**First descent.** For \(i=3,4,5,6\) let \(K_i\) be the kernel
of \(P_i\) modulo \(u\) through degree \(i+1\). We use \(K_i\)
only after earning rank \(i\) through that degree, so that
\(\dim K_i=(i+2)-(i-1)=3\). For nonmonomial \(f\), the three
polynomials \(f,xf,Jf\) are independent by lowest degrees and two
exponents. In particular \(K_6=\operatorname{span}(q,xq,Jq)\).

Choose \(r\) through degree five with \(P_6(r)=\mathbf e_6\).
If \(r\) is monomial, \(Jr\in K_6\) by \(B_{66}=0\). Its zero
constant term puts it in the span of \(xq,Jq\). Such a combination
can remove at most one exponent of \(q\) via its multipliers
\(a+b/(j+1)\). Thus \(q\) has just its constant and sextic terms.
Now \(xq-7Jq\in K_6\) gives \(p_1\in\mathbb F u\). If \(r\)
has exponent \(m\), then \(p_{m+1}\in\mathbb F u\) too. Since
\(p_6\) is a nonzero multiple of \(p_0\), the basis forces \(m=0\).
Then \(p_0\) is supported at 6. On the first five rows
\(p_1,\ldots,p_5\) span, forcing distinct clocks with nonzero
entries of \(u\) by the clock recurrence from \(p_1\); apply the
Newton obstruction with \(a=1\).

Thus \(r,xr,Jr\) span \(K_5\), containing \(q,xq-7Jq\).
In particular \(r\) has degree five with \(r_0\ne0\).
Write \(y=x_6\). Modulo \(u\) the images on six rows of
\(r,xr,Jr\) are \(\mathbf e_6,y\mathbf e_6,0\); the first is
nonzero by \(u_1\ne0\). The coefficient of \(r\) in \(q\)
is nonzero by its constant term. Thus \(y\ne0\) and, rescaling \(q\),
\[
 q=(x-y)r+dJr,\qquad xq-7Jq=6yJr .
\]
The second left side has no constant term and has zero image
modulo \(u\); its linear coefficient gives the factor \(6y\).
Consequently
\[
 (j-6)q_j=6yr_j,\quad
 yj^2r_j=(j-6)(j+d)r_{j-1},\quad
 yj^2q_j=(j-7)(j+d)q_{j-1}.
\]
Use these respectively for \(0\le j\le6\) with \(r_6=0\),
\(1\le j\le5\), and \(1\le j\le6\), including
\(q_6=(6+d)r_5/6\). No \(j+d\) for \(1\le j\le6\) vanishes:
a zero propagates to \(q_6\), impossible. Thus all coefficients
of \(q,r\) are nonzero. Also \(d\ne0\). Otherwise
\(xq-7Jq=y(q-q_0)\) by the recurrence, giving
\(p_0\in\mathbb F u\), and the basis forces distinct clocks
with nonzero entries of \(u\); apply Newton with \(a=0\).

**Repeat twice.** For \(n=5\), then \(n=4\), use a polynomial
\(Q\) of degree \(n\) with nonzero coefficients, \(P_n(Q)=0\),
a basis \(p_0,\ldots,p_{n-1}\) on those rows and
\[
 yj^2Q_j=(j-n-1)(j+d)Q_{j-1}\qquad(1\le j\le n).
\]
Start with \(Q=r\); it gives the basis since its leading
coefficient is nonzero and it mapped to \(\mathbf e_6\).

Choose \(h\) through degree \(n-1\) with \(P_n(h)=\mathbf e_n\).
Then \(Q,xQ-(n+1)JQ\in K_{n-1}\). If \(h\) is a monomial of
exponent \(m\), this space has basis \(x^m,x^{m+1},Q\).
Thus \(xQ-(n+1)JQ\) is proportional to \(Q\) outside
\(m,m+1\). But the ratios at \(1\le j\le n\) are \(yj/(j+d)\),
all distinct since \(d\ne0\).

Otherwise \(h,xh,Jh\) form a basis of \(K_{n-1}\); hence \(h\)
has degree \(n-1\) with \(h_0\ne0\).
Writing \(\xi=x_n,\delta=B_{nn}\), take images modulo \(u\)
on \(n\) rows to obtain
\[
 Q=(wx-\tau)h+vJh,\quad \tau=w\xi+v\delta\ne0,
 \qquad xQ-(n+1)JQ=\alpha xh+\beta Jh,
 \quad \alpha\xi+\beta\delta=0 .
\]
The constant terms give \(\tau\ne0\) and remove the \(h\) term
from the second expansion. Put \(\ell_j=\alpha(j+1)+\beta\).
Coefficient comparison gives
\[
 (j-n)Q_j=\ell_j h_j\quad(0\le j<n),\qquad
 \ell_0=n\tau,\qquad
 j^2(\alpha+\tau)h_j=(j-n)(wj+v)h_{j-1}\quad(1\le j<n).
\]
Thus all used \(\ell_j,h_j\) are nonzero. Substitute the first
identity in the last and use the recurrence of \(Q\):
\[
 y(wj+v)(\alpha(j+1)+\beta)
 =(\alpha+\tau)(j+d)(\alpha j+\beta)\quad(1\le j<n).
\]
This is a quadratic identity even at \(n=4\), since there are
still three paid evaluations. If \(\alpha\ne0\), evaluation at
\(-\beta/\alpha\) gives \(v=w\beta/\alpha\), forcing \(\tau=0\).
Thus \(\alpha=0\), so \(\beta=n\tau\ne0\), \(\delta=0\),
\(yw=\tau\) and \(yv=\tau d\). In particular \(\xi=y\);
the recurrence transfers to \(h\) with \(n\) replaced by \(n-1\).
Its leading coefficient gives the next basis as before.
Hence \(x_5=x_4=x_6\), the forbidden triple clock. This proves the lemma.

### Two consequences at order fourteen

**Claim.** Over a field of characteristic zero, let an ordinary
lower triangular method of order at least fourteen and arbitrary
width \(s\) have \(f_7=f_6+1\). Then

1. The scalar split is direct at seven: \(e_7=f_7+8\).
2. If \(b_s\ne0\) and \(c_s=1\), then \(\mathbf e_s\notin E_7\).

We prove the two assertions without normalizing the tableau or
assuming anything about the first row. Write \(C\) for the clock
and \(L_7\) for the shifted Legendre polynomial with \(L_7(1)=1\).
The degree-six Hilbert matrix is nonsingular, so the scalar split
through six is direct. Pairing a scalar relation at grade seven
with the clock powers through degree six gives orthogonality to
every polynomial of degree at most six. Thus a nontrivial relation
would give \(L_7(\mathbf c)\in F_7\).
For claim 2, \(\mathbf e_s\notin E_6\) by the weighted Gram test:
if the axis had model \(g\), pairing with
\((I-C)q(C)\mathbf b\) for \(\deg q\le6\) would give
\(\int_0^1(1-x)g(x)q(x)\,dx=0\). Hence \(g=0\), contradicting
\(b_s\ne0\). Both Gram matrices have rational entries and nonzero
determinants by positivity over the rationals; this is not a
positivity assumption on the coefficient field.

**Two chronological projections.** Scan all physical rows for
the earliest independent evaluation rows on \(F_6\). For a column
\(v\), subtract its unique interpolant \(\widehat v\in F_6\)
agreeing at those pivots, and restrict to the nonpivots. Denote
the resulting map by \(\pi\), and reinsert zeros at the pivots
by \(S\). Thus \(S\pi v=v-\widehat v\). At a retained row the
interpolant uses only earlier pivot values, so \(B=\pi A S\) is
lower triangular and \(X=\pi C S\) is the retained diagonal clock.
For the first claim take all projected rows; for the second omit
the last physical row if retained. This gives a leading block.
Put \(p_k=\pi\mathbf c^{\odot k}\) for \(0\le k\le7\) and
let \(u\) be the projected generator of \(F_7/F_6\), restricting
to the same block. The columns through \(p_6\) are independent:
a combination vanishing there, lifted by subtracting the pure
interpolant, would be in \(E_6\) and supported at most on the
omitted terminal axis, so zero. Now apply scalar separation.

The clock and primitive advances hold on this block modulo
\(\mathbb F u\) through input six. Indeed both advances of the
interpolant are in \(F_7\), as is the primitive discrepancy for
each scalar input used. Scan the seven-column input matrix
\((p_0,\ldots,p_6)\) for its earliest independent **rows**. Let
\(T\) retain them and \(R\) reinsert each other row as the
corresponding combination of earlier retained rows (possibly zero).
Then \(TR=I\), and \(RTp_j=p_j\) for \(0\le j\le6\). Replace
the matrices by \(TBR,TXR\), and the columns by \(Tp_k,Tu\).
The matrices remain lower triangular and diagonal respectively,
and every advance survives: \(p_7,u\) are only outputs, so neither
needs interpolation. The seven inputs are now a basis.

**Recover evaluation at zero.** Apply the preceding lemma on
the first six rows, extending its row \(\lambda\) by zero to
the seventh. It gives \(\lambda P(g)=g(0)\) through degree
seven, with \(P(x^j)=p_j\). Under the contrary hypothesis of
claim 1, \(P(L_7)\in\mathbb F u\) by projection, impossible
since \(L_7(0)=-1\). This proves claim 1.

For claim 2, suppose \(\mathbf e_s\in E_7\), with its now unique
scalar model \(G\). Then \(P(G)\in\mathbb F u\) since the axis
projects to zero on the chosen rows. Thus \(G(0)=0\). Also
\(\int_0^1 G(x)\,dx=b_s\ne0\) and
\(\int_0^1 (1-x)G(x)x^j\,dx=0\) for \(0\le j\le5\);
the highest grade is \(7+1+5=13\). Thus \(G/x\) is proportional
to the monic sixth orthogonal polynomial for \(x(1-x)\,dx\),
by the same rational Gram argument. This is precisely the
[anchored terminal polynomial](DIRK14-STRICT-EIGHTH-RANK.md#the-terminal-axis-excludes-the-monomial-kernel).
In particular we do not need to assume \(F_7\) terminal-zero.

The six independent columns \(p_1,\ldots,p_6\) span
\(\ker\lambda\), which contains \(u,p_7\) and is preserved by
\(B,X\) because \(\lambda B=\lambda X=0\). Delete the last
support coordinate of \(\lambda\) on this hyperplane, recovering
it from earlier coordinates by \(\lambda v=0\). In these six
coordinates \(B\) remains lower triangular and \(X\) diagonal.
The advances for \(1\le k\le6\) and relation \(P(G)\in\mathbb F u\)
persist, since \(G(0)=0\). At zero clocks \(p_1\) agrees with a
single multiple of \(u\) by restricting the original advance of
\(p_0\); no assertion that \(p_0\in\ker\lambda\) is needed.
These are exactly the [anchored obstruction inputs](DIRK14-STRICT-EIGHTH-RANK.md#chronological-pure-pivots-remove-the-weight-mask-hypothesis)
from the first-entry test onwards. Those calculations hold over
any characteristic-zero field: the elementary rational resultants
stay nonzero, and the Newton comparison requires only that a
square-zero field element be zero. This contradiction proves claim 2.

The [exact symbolic replay](dirk14-abstract-primitive-replay.py) checks the coefficient comparisons in the stand-alone lemma. Run it with Python 3 and SymPy. It is not a check of the entire proof.

### The same obstruction after removing the constant monomial

**Shifted lemma.** The conclusion of the six-row primitive
lemma remains true if its primitive advance is replaced by
\[
             Bp_k\equiv p_{k+1}/(k+1+t)\pmod{\mathbb F u}
             \quad(0\le k\le6),
\]
for any fixed nonnegative integer \(t\). The case \(t=1\)
will suffice. Here are all changes to its proof.

Use \(J_t x^k=x^{k+1}/(k+1+t)\); it still obeys
\(xJ_t-J_t x=J_t^2\). The first-coordinate argument compares
\(t+1,t+2\). The three-row calculation uses \(n=k+1+t\) and
\(v_n=x^{n-t}/n\). Its two normalized recurrences are unchanged
since \(v_{n+1}/v_n=xn/(n+1)\). The polynomial identity uses
\(n=t+1,\ldots,t+6\). The Newton comparison uses \(D=a+1+t\).
The kernel argument, including the predecessor and zero-clock
tests, is unchanged; whenever the highest term of a degree-\(n\)
polynomial \(Q\) is canceled, use \(xQ-(n+1+t)J_tQ\).
In particular, if \(r\) is monomial the multipliers become
\(a+b/(j+1+t)\), and the surviving linear coefficient of
\(xq-(7+t)J_tq\) is \(-6q_0/(1+t)\).

The first descent now gives
\[
 q=(x-y)r+(d-t)J_t r,\qquad xq-(7+t)J_tq=6yJ_t r .
\]
Compare coefficients as before:
\[
 (j-6)q_j=6yr_j,\quad
 yj(j+t)r_j=(j-6)(j+d)r_{j-1},\qquad
 yj(j+t)q_j=(j-7)(j+d)q_{j-1}.
\]
The last endpoint uses \(q_6=(6+d)r_5/(6+t)\). Thus again
\(j+d\ne0\) for \(1\le j\le6\), and \(d=0\) would give
\(xq-(7+t)J_tq=y(q-q_0)\), impossible by Newton.

For the two remaining descents to degrees four and three,
replace \(j^2\) by \(j(j+t)\) in the hypothesis. The monomial
exception ratios are unchanged, \(yj/(j+d)\). The two expansions
in \(h\) use \(J_t\) and the same scalars; write
\(\ell_j=\alpha(j+1+t)+\beta\). Then
\[
 (j-n)Q_j=\ell_j h_j,\qquad \ell_0=n\tau,\qquad
 j(j+t)(\alpha+\tau)h_j=(j-n)(w(j+t)+v)h_{j-1}.
\]
Substitution yields the quadratic identity
\[
 y(w(j+t)+v)(\alpha(j+1+t)+\beta)
     =(\alpha+\tau)(j+d)(\alpha(j+t)+\beta),
\]
still with evaluations \(1\le j<n\), at least three.
If \(\alpha\ne0\), evaluate at \(-t-\beta/\alpha\), with
the same contradiction. Otherwise \(\beta=n\tau\ne0\),
\(\delta=0\), \(yw=\tau\) and \(yv=\tau(d-t)\), so
\(\xi=y\) and the shifted recurrence transfers. This again
forces the forbidden triple clock.

### A double pure gain on every interior grade

Over a characteristic-zero field, any lower triangular tableau of
order \(p\ge13\) satisfies
\[
                  f_{j+1}\ge f_j+2\qquad(7\le j\le p-6).
\]
Only the linear clock and primitive advances and the scalar
pairings are required; in particular the inequality also holds
using the pure spaces of time-dependent affine word conditions.

Suppose instead the gain is at most one. Project chronologically
along \(F_j\), as in the two-projection proof. Write \(u\) for
a generator of the projected \(F_{j+1}\), or zero if it vanishes.
Let \(p_k=\pi\mathbf c^{\odot(k+1)}\), \(0\le k\le7\).
The two advances hold with shift \(t=1\): both lifts of a
subtracted pure column lie in \(F_{j+1}\), as do the scalar
primitive discrepancies for inputs of degrees one through seven,
since \(j\ge7\).
The first six columns are independent. A combination projecting
to zero belongs to \(F_j\), hence pairing against the ordinary
weights times powers zero through five gives zero, paid by
\(j+5\le p-1\). But the resulting matrix is the Gram matrix
of \(x\,dx\) through degree five, invertible over the rationals.

Keep the earliest six independent rows of the input matrix
\((p_0,\ldots,p_6)\), truncating immediately after the last
chosen row. Each earlier skipped row is a combination of earlier
chosen rows. The second chronological projection thus preserves
the advances, giving a six-row shifted bank. The shifted lemma
gives \(\lambda X=0,\ \lambda u=0,\ \lambda p_0=1\).
Yet before the second projection, the clock advance of the
constant gives \(p_0\equiv X\pi\mathbf1\pmod{\mathbb F u}\).
This identity survives by row restriction alone because \(X\)
is diagonal. Contradiction.

The same double gain holds for \(M_j=\operatorname{Ann}E_{p-1-j}\):
use the reversed transpose, clock \(I-C\), and scalar columns
\((I-C)^k\mathbf b\), read in reverse order. Its pure defects
belong to \(M_j\) by integration by parts, and the two advances
hold by transposition. Pair against the reflected powers of the
clock, degrees zero through five, with no additional weights:
these lie in \(E_{p-1-j}\), and the scalar Gram is identical.
Thus \(e_{p-1-j}-e_{p-2-j}\ge2\) in the same range.

### Finite-characteristic audit of the shifted lemma

For the stage bounds below use **only** the six-row primitive
lemma and its shift \(t=1\). Neither an anchored terminal
polynomial nor a resultant is used. They work over any field
in which \(p!\ne0\), \(p\ge13\). The unshifted argument is only
used as a template, not as a black-box characteristic-zero theorem.
Here are the integer guards.

* The two primitive advances, the commutator and the subtracted
  highest powers use denominators \(k+2\) for \(0\le k\le6\).
  Differences of distinct reciprocals are nonzero. If simultaneous
  first-row equalities require \(x=2B_{11}=3B_{11}\), the conclusion
  is \(x=B_{11}=0\). Kernel and Schur-complement pivots are used
  only when independently nonzero.
* In the [three-row argument](DIRK14-STRICT-EIGHTH-RANK.md#a-further-zero-if-both-rows-8-and-9-have-zero-diagonal)
  use \(n=k+2\) and \(v_n=x^{n-1}/n\) for \(2\le n\le8\),
  with \(x\ne0\) by the zero-clock test. The degree-four identity
  holds at the **six distinct** points \(2,\ldots,7\) before
  division by its linear denominator \(Q(n)\). If its constant
  parameter \(b\ne0\), then \(P(0)=-b\ne0\) and \(Q\not\equiv0\).
  Evaluation at \(-1\) forces \(Q(-1)=0\); at \(-2\), since
  \(Q(-2)\ne0\), it forces \(P(-1)=0\). Thus cancellation gives
  an affine expression at *all* indices used: \(n+1\) ranges
  from 3 through 9. If \(b=0\), the geometric comparison has
  nonzero \(P,Q\) and compares leading coefficients without
  division at a possible root. These steps use no order relation.
* Newton uses \(a=0,1,2\), \(D=a+2\), \(j=2,3,4\). Its
  denominators \(j+D-2,j+D-1,j+D\) lie between 2 and 8.
  The difference of the two moment comparisons gives a nonzero
  integer factor times a square, not a positivity inequality.
* In the descents, the integer multipliers \(j,j+1,n,6\) and
  nonzero differences of the exponents are all units. The
  recurrence through \(q_6\) is cross-multiplied first:
  any vanishing \(j+d\), \(1\le j\le6\), would propagate a
  zero to \(q_6\ne0\). The ratio comparison uses \(d\ne0\),
  already earned by Newton. The factors \(\ell_j\ne0\) follow
  from the nonzero coefficients of \(Q\); no division by
  \(\alpha+\tau\) is needed. The quadratic comparison has at
  least the distinct points \(1,2,3\) and divides by \(\alpha\)
  only in its nonzero branch.
* The six input columns modulo the pure space are independent
  by the shifted Cauchy matrix \((1/(i+l+2))_{0\le i,l<6}\):
  denominators at most 12, nonzero Vandermonde differences at
  most 5 in absolute value. The physical pairing grade is at
  most \(j+5\le p-1\). The largest primitive input degree is
  seven, permitted since \(j\ge7\).

Consequently the double-gain statement on \(7\le j\le p-6\)
holds over these fields. It applies equally to the forward and
backward **word** defect spaces \(F_j^+,F_j^-\) of the
[two-sided bound](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations):
the latter contain every reflected primitive discrepancy and
both advances by their definition as vector-polynomial pairs.
The backward scalar columns are \((I-C)^k\mathbf b\), with
physical rows reversed to keep triangularity. Their six tests
are the unweighted reflected clock powers on the forward side.
After the change of variable \(x\mapsto1-x\) the same shifted
Cauchy matrix results. Replacing forward words by ordinary rooted
profiles does not change either scalar test.

### Consequence for DIRK stage counts

**Written bound, not a new Lean certificate.** For a nonzero
commutative unital ring, the denominator-cleared order-\(p\)
conditions on time-dependent linear systems force any lower
triangular tableau to have, for \(p\ge4\),
\[
 s\ge L(p)\coloneqq \left\lceil p/2\right\rceil+1+
                \sum_{d_k\le\lfloor p/2\rfloor}(p+1-2d_k),
 \qquad d_1=3,\quad d_2=8,\quad d_k=2k^2+k\ (k\ge3).
\]
The full rooted conditions imply \(s\ge L(p)+1\) for \(p\ge12\).

Indeed the tall word makes \(p!\) a unit. Pass to a maximal
residue field, preserving every cleared equation and the number
of rows; all ranks are computed only there. At
\(q=\lfloor p/2\rfloor,v=p-1-q\), use the existing
[two-sided rank count and endpoint tests](DIRK-LINEAR-WORD-BOUND.md#physical-dimensions-at-the-middle).
Change only the second threshold from ten to eight. Every new
step \(7\le j<q\) or \(7\le j<v\) is covered by the double
gain since it requires \(p\ge16\) and \(j+5\le p-1\).
Larger gains already imply the double gain; nothing is added on
top of them. Thus precisely \(p+1-16\) dimensions count in the
second layer when \(p\ge16\). For ordinary rooted conditions,
the [paid grade-six inequality](../lower-bounds/paid-beta/DIRK-PAID-GRADE-SIX.md)
\(f_6^+\ge f_3^++4\) gives one more dimension: only three
single steps were counted from grades three to six. This leaves
the early endpoint reserves unchanged. No analogous extra
backward or word-only surplus is asserted.

| Order | Prior Lean word bound | New word bound | New rooted bound | Prior best rooted, ring / char. 0 / ordered |
|---:|---:|---:|---:|:---:|
| 12 | 14 | 14 | 15 | 15 / 15 / 15 |
| 13 | 16 | 16 | 17 | 17 / 18 / 18 |
| 14 | 17 | 17 | 18 | 19 / 19 / 20 |
| 15 | 19 | 19 | 20 | 20 / 21 / 21 |
| 16 | 20 | 21 | 22 | 21 / 22 / 22 |
| 17 | 22 | 24 | 25 | 23 / 24 / 24 |
| 18 | 23 | 26 | 27 | 25 / 25 / 25 |
| 19 | 25 | 29 | 30 | 27 / 27 / 27 |
| 20 | 27 | 31 | 32 | 28 / 29 / 29 |
| 256 | 1312 | 1316 | 1317 | — |

Here the prior domain columns are the
[pre-change table](https://github.com/dzhang314/RKResearch/blob/41d8b08cb14c7437ff0fcebadaf51f76f7d8c986/ai-generated/lower-bounds/README.md).
The shifted lemma gives interior gains already at orders 13–15,
but the balanced count does not use one before order 16. Thus
there is no claim of a new best bound through order 15.
The word improvement is \(1,2,3\) at orders 16,17,18 and exactly
four at all orders from 19 onward. In particular the leading
asymptotic coefficient does not change. The ERK and strict SDIRK
bounds are not improved by this count.

### An additional stage at every even order from fourteen

For ordinary rooted order \(p\ge14\) over an ordered field,
\[
 s\ge L(p)+1+\mathbf 1_{\{p\ \mathrm{even}\}},
\]
where \(L\) uses the DIRK second threshold eight above. This is
a written result. It gives **23, 28, 33** at orders **16, 18, 20**
and **1,318** at order **256**. The odd-order count stays the
same as in the all-ring proof. At order fourteen it gives 19,
weaker than the separate ordered-field bound 20.

**The extra reflected dimension.** Work first over the reals.
Delete trailing zero-weight stages, which preserves every order
condition by lower triangularity. We use the actual remaining
tableau, with \(b_s\ne0\); no change of coefficients or terminal
normalization is needed. In forward indices write
\[
 Y=I-C,\qquad N=A^{\mathsf T},\qquad
 D_i=NY^{i-1}\mathbf b-Y^i\mathbf b/i,\qquad
 M_j=\operatorname{Ann} E_{p-1-j},\qquad m_j=\dim M_j.
\]
In reverse chronology \(N\) is lower triangular. We have
\(D_i\in M_i\) by integration by parts and
\(YM_j,NM_j\subset M_{j+1}\). We claim \(m_6\ge5\).

If \(D_1\) or \(D_2\) is nonzero, then \(m_2\ge1\). Four
strict gains suffice. Indeed any plateau starting at
\(2\le j\le5\) gives an invariant space containing
\(D_2,D_3\) and killed by summation. The causal same-clock
quotient in the [paid no-plateau argument](../lower-bounds/paid-beta/DIRK-PAID-GRADE-SIX.md#weighted-gram-and-triangular-rank-inputs)
would have distinct diagonal requirements \(y/2,y/3\) at the
first nonzero entry of its projected \(Y\mathbf b\), which
survives since its sum is \(1/2\).

If both vanish, the terminal equations give
\(a_{ss}=1-c_s\) and \((1-c_s)^2=0\), so the first reverse
clock and the entire first reverse row are zero. Apply the
[width-independent signed cubic obstruction](dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md#1-a-genuinely-saturated-terminal-zero-cubic-flag-is-impossible-at-any-size)
to \(M_j^0=M_j\cap\{z_s=0\}\) for \(3\le j\le6\).
The reflected seed has nonzero first entry \(b_s\); the first
two defects vanish; all reflected defects are terminal-zero;
the two genuine advances preserve the terminal-zero condition.
These spaces kill summation and the original reflected moments
through degree twelve are exact. Those are precisely the inputs
of that cubic obstruction: the ranks \(1,2,3,4\) that
\(\dim M_6^0\le4\) would force are impossible. Hence
\(m_6\ge\dim M_6^0\ge5\) in this case too. This invocation
uses the real signed chronology, not just a rational Gram check.

**Counting through the middle.** Write \(q=\lfloor p/2\rfloor\),
\(v=p-1-q\), and
\(H(r)=\sum_{d_k\le r}(r+1-d_k)\).
For \(6\le j<v\) the two-sided word proof's local gains also
hold for \(M_j\). In detail take \(U=0\oplus M_j\) and
\(V=0\oplus M_{j+1}\) in its
[one-step matrix argument](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption).
The advances and all scalar primitive defects needed through
degree \(d_k\le j+1\) have just been verified. If an augmented
scalar column of degree at most \(d_k\) lies in \(U\), its
constant term is zero and the physical column annihilates all
reflected powers of degrees below \(d_k\), since
\(d_k-1\le p-1-j\). Thus the same shifted Gram is invertible.
This justifies the existing thresholds for the **actual**
annihilators, not merely their word subspaces. The new
second threshold uses the preceding shifted lemma directly on
\(M_j\) for \(7\le j<v\). Since \(H(6)=4\), we have
\[
 m_v\ge H(v)+1.
\]

On the forward side \(f_q\ge H(q)+1+\epsilon\) by the paid
rooted grade-six surplus, where \(\epsilon=1\) if \(C(2)\)
fails, zero otherwise. For odd \(p\), scalar separation through
degree \(q\) is direct by the ordinary Gram. For even \(p\)
and \(\epsilon=0\) the true first row is zero; a scalar
relation has zero constant term and the shifted Gram through
degree \(q-1\) again gives direct separation. For even \(p\)
and \(\epsilon=1\) use scalar degrees only through \(q-1\);
the lost dimension is paid by \(\epsilon\). Thus
\[
 e_q\ge H(q)+q+2,\qquad
 s=e_q+m_v\ge H(q)+H(v)+q+3.
\]
This is the stated formula. In particular \(H(128)=597\) and
\(H(127)=590\) at order 256.

Finally the nonexistence statement at each fixed order and
width is a finite first-order assertion over the rationals
using the cleared rooted equations. Completeness of real closed
fields and embedding an ordered field into its real closure
extend the real lower bound to every ordered field. This does
not transfer it to every characteristic-zero field.

**Characteristic-zero extension.** The same extra stage holds
over any characteristic-zero field, hence over any nonzero
characteristic-zero commutative unital ring. The only remaining issue
is the signed cubic obstruction when \(D_1=D_2=0\). Use
[items 2–4 of the coefficient-field audit](dirk13-characteristic-zero-eighteen-lower/README.md)
on the following local hypotheses; no reduction to seventeen
stages or ordered-field transfer is involved.

Indeed put \(d=D_3\). At the first nonzero entry of \(Y\mathbf b\)
in reverse order, \(D_2=0\) forces the diagonal \(y/2\), so
\(d\ne0\). If \(\dim M_6^0\le4\), the same strict gains give
ranks \(1,2,3,4\) through \(M_3^0,\ldots,M_6^0\). At least seven
clock labels carry nonzero pooled scalar mass: otherwise their
monic hull would be orthogonal to **all** degree-six polynomials
by degree-twelve quadrature, violating the nonsingular rational
Gram. Now distinguish the number of labels supporting \(d\).

* At four or more, Vandermonde gives
  \(M_j^0=d\mathcal P_{j-3}(Y)\) for \(3\le j\le6\).
  These spaces give the [nine physical identities](dirk13-real-forward-grade-six-four-impossible/README.md)
  directly: the scalar primitive discrepancies through input
  degree five lie in the corresponding spaces, as do
  \(N(Y^k d)\) for \(0\le k\le2\). The literal zero first
  reverse row and clock, nonzero first seed entry, seven pooled
  labels and vanishing sums of \(d,Yd\) are exactly the global
  data of the signed chronology. Item 4 supplies the characteristic-zero
  local eliminations, replacing a sign test by the full family
  of scaled polynomial tests, not by a single square.
* At two or three, the same powers fill \(M_4^0\) or \(M_5^0\),
  making that space \(Y\)-invariant. The [two-detector argument](dirk13-real-seventeen-forces-c2/README.md#weighted-two-detector-gain-with-arbitrary-singular-physical-observations)
  of item 3 contradicts the next unit gain: its primitive of
  degree at most five has double roots at three distinct sites.
* At one, the same noninvariance of \(M_4^0,M_5^0\) forces
  \(M_j^0=\mathbb Fd+h\mathcal P_{j-4}(Y)\), \(4\le j\le6\),
  for any complement \(h\) of \(d\) in \(M_4^0\).
  Apply [the local four-knot projection](../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md)
  as audited in item 3: deleting the first pivot of \(d\)
  preserves the clock and summation, and the corrections
  \(Nd,YNd,N^2d\) are paid in grades four and five. At most
  three distinct nonzero scalar labels could survive, whereas
  even quadrature through degree seven forces four by the
  \(x\)-weighted degree-three Gram.

Thus \(m_6\ge5\) without an ordering. For a characteristic-zero
ring first invert all nonzero integers (the localization is
nonzero), then pass to a maximal residue field. The cleared
equations and width survive. This does not assert the extra
even-order stage in every positive characteristic.

### Why simply dropping the last shifted advance is insufficient

The same abstract argument cannot prove the grade-seven gain by
shortening the shifted input bank by one. The
[exact rational example](dirk-grade-seven-bank-counterexample.py)
has lower triangular \(B\), **invertible diagonal** \(X\),
nonzero \(u\), and a basis \(p_1,\ldots,p_6\) with an extra
column \(p_7\), satisfying
\[
  Xp_k\equiv p_{k+1},\qquad Bp_k\equiv p_{k+1}/(k+1)
       \pmod{\mathbb Q u}\qquad (1\le k\le6).
\]
Also \(Xq_0=p_1\) for a column \(q_0\). This rules out
forcing a left annihilator of \(X\) with just those hypotheses.

The example is constructed in triangular coordinates. Let \(M\)
be lower bidiagonal with unit subdiagonal and diagonal
\((-1,-2,0,0,-2,-1)\), \(w=e_1\), and
\(v(t)=(I-tM)^{-1}w\). The rational triangular matrix \(Y\) in
the replay satisfies
\[
 Yv(t+1)\equiv d_t v(t)\pmod{\mathbb Q w},\qquad
 d_t=\frac{(t+1)(2t+1)(t+3)}{t(t+2)(2t+3)},\quad 2\le t\le6.
\]
Take \(X=Y^{-1},\ B=Y^{-1}M,\ u=Y^{-1}w\), and scale
\(p_k=\rho_kv(k+1)\) with \(\rho_1=1\) and
\(\rho_{k+1}=\rho_k/d_{k+1}\) through \(p_6\). Use
\(p_7=Xp_6\). The clock relation is the displayed identity
after applying \(Y^{-1}\), and the primitive relation follows
from \(Mv(t)=(v(t)-w)/t\). The determinant of the first six
columns is nonzero by exact arithmetic. The lower triangular
change of basis in the replay diagonalizes \(Y\) and retains
lower triangularity of \(B\). It also checks a seven-row
unshifted lift with a zero first row.

This is not an RK tableau or a counterexample to the true
grade-seven double gain. It shows that a proof at grade seven
needs more than the stated truncated advances, triangularity,
and basis ranks. In particular the replay does not assert
realization by causal projection of actual RK profiles or
their forward–adjoint moment pairings.

The [shared-source proof](DIRK-GRADE-SEVEN-SHARED-SOURCE.md) exploits
that missing interpolation structure to pay the second rank layer
through grade seven cumulatively.
