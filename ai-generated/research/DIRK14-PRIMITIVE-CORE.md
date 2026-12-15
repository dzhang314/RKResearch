# A shared primitive-advance obstruction for DIRK14

This is a written proof over characteristic-zero fields, not a Lean certificate. The stand-alone six-dimensional lemma does not assume a tableau, an ordering of the field, or terminal normalization.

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
