# A purely raw invariant rank-three head cannot be nonaligned

**Result.** A strict real width-eighteen ERK tableau of ordinary rooted
order at least twelve cannot have all of the following:
\(f_5=5,\ f_6=6\), a forward one-escape length \(r=3\), a nonzero true
first adjoint discrepancy \(\ell_1=bA-b(I-C)\), and an invariant
core \(U=F_5\cap\ker B\) of dimension two. No bound on the number of
zero weights or hypothesis about the literal origin is imposed.
In particular this closes the last nonaligned \(r=3\) case with
exactly three zero weights and \(\dim(F_5\cap\ker B)=2\).
The aligned and other core ranks are separate.

Grades equal rooted sizes minus one. Use the actual numerical
and zero-model banks \(E_j,F_j\), the actual adjoint rooms \(L_j\),
\(C=\operatorname{diag}(c)\), \(B=\operatorname{diag}(b)\), and
\(P_j\) for scalar polynomials through degree \(j\).
The actual one-escape form is
\[
       F_5=U+wP_2,\quad F_6=U+wP_3,\quad CU\subset U
                 \quad\text{and}\quad BU=0 .
\]
For the stated three-zero consequence this is guaranteed by the
[three-zero pure-core ingress](../erk12-eighteen-three-zero-f6six-pure-core/README.md):
the invariant two-dimensional \(F_5\cap G\) is in \(U\), which here
has dimension two, hence equality. The current proof uses only
\(U=F_5\cap G\), not any hypothesis on \(F_6\cap G\).

## 1. Exact comparison and scalar leakage without a literal origin marker

Nonzero \(\ell_1\) forces the full actual \(L_j\) ranks \(j\);
the noninvariant spaces \(L_5,L_4,L_3\) (lagged and outgoing
Hermite gains) give the tight numerical clock band
\[
 E_j=P_j(c)+U+wP_{j-3}(c),\quad \dim E_j=j+7\quad(6\le j\le9).
\]
These are the [same rank arguments](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#1-when-the-true-tight-comparison-is-earned)
at nonzero first residual; they use no inverse output weights.
At least five distinct effective head labels are needed for
noninvariant \(F_6\), so the first one-dimensional formal kernel
at \(E_7\) has a nonzero scalar part. Its relation has
\[
     F(c)=u_0+wQ(c),\qquad F=XP_*,\quad \deg Q\le4 .
\]
The original origin anchor and five true moments make \(P_*\)
proportional to the fixed monic Jacobi \(J_5\) or to its degree-six
pencil \(J_6+\tau J_5\), for weight \(X\,dX\). This does **not**
require the literal \(e_1\in E_6\).
Shifting the first relation once and twice exhausts the formal
kernels at grades eight and nine by their distinct scalar
leading degrees. In particular there are at least seven distinct
effective head labels modulo \(U\): a polynomial of degree at most
six cannot give an additional pure-head relation in \(E_9\).

Use the [established three-shift leakage rule](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#2-measured-comparison-rooms-and-the-two-leakage-budgets).
A vector and its two next clock shifts all genuinely in \(F_8\)
belong numerically to \(U+wP_5\). Its guards are exactly the
measured formal kernels above and the paid four scalar moments,
not a separation assertion beyond grade six. In particular for
a localized genuine product whose shifts are all in \(F_8\),
the head coefficient would have to vanish on at least six other
effective labels. It has degree at most five, so the product
belongs to the actual \(U\).

## 2. Actual three-shift head fit at each quartic rank

Since \(d=Ac-c^2/2\) has three genuine clock marks in \(F_5\),
comparison puts \(d\in U\). The possible quartic ranks are
three and four; \(F_4\subset U+wP_1\) by its first clock mark.

If \(f_4=4\), \(F_4=U+wP_1\). Apply the preceding localized
product rule to \(U\cdot U\) and \(U\cdot w\): the localized
factor's two clock shifts are already in \(U\subset F_4\).
This makes \(U\) a pointwise coordinate subalgebra, with two
uniform disjoint raw masks by interpolation of its nonzero
amplitudes. Their indicators may use more than one raw stage;
each lies at one numerical clock by \(CU\subset U\).
The same products clear \(w\) on both actual masks; this
gauge keeps \(w,Cw\) through grade four.
The square \(w^2\) and its next two clock shifts all belong
to \(F_8\) by distributing the two marks over its factors.
Their three leakage-free coefficients in \(wP_5\) have no
\(U\) terms (the square and head vanish on both masks).
Compare consecutive shifts on the seven effective labels;
since the compared degrees are at most six, this gives one
polynomial \(P\) of degree at most three with \(w^2=wP(c)\)
on all actual physical rows.

If \(f_4=3\), \(f_3=2\). The quadratic \(d\) has only one
nonzero numerical clock: otherwise \(d,Cd\) span the invariant
\(F_3=U\), whose outgoing Hermite gain is two rather than one.
The true \(v=Ad\) is nonzero. Indeed \(d_2=-c_2^2/2\ne0\) by
absence of a strict origin duplicate; if \(Ad_3=0\) then
\(A_{32}=0\). Its only allowable clocks from the single
\(d\)-clock assumption are then 0 or \(c_2\), making physical
3 a literal duplicate of 1 or 2. Now \(d,v\) span \(F_3\)
by their distinct first reads, so \(v\notin U\), again by
outgoing gain from an invariant \(F_3\). Two consecutive
clock marks in \(F_5\) make the head coefficient of \(v\)
constant and nonzero.
For each localized \(u\in U\), \(vu\) and its two next
clock shifts are truly through grade eight (grades \(3+5\),
shifting \(u\) inside \(U\)). The localized product rule
therefore gives \(vU\subset U\).
Choose the actual complement to \(U\) on the joint
\((c,v)\) blocks and use \(w=v-u_v\) in that complement as
head gauge. Both clock and \(v\) multiplication preserve the
complement, because they are scalar on each joint block.
The vectors \(vw,Cvw,C^2vw\) are genuinely through grade
eight, using \(w,Cw,C^2w\in F_5\) and \(v\in F_3\).
The same three comparisons now give \(vw=wP(c)\) with
\(\deg P\le3\), the \(U\) parts zero by the complement.
Thus on every joint block with nonzero head, the actual
\(v\) is constant and equals the fitted value \(P(c)\).
On a block where \(w=0\), \(v\) belongs to the local \(U\)
read. No raw taps have been replaced by an idealized node.

## 3. Actual living rank and the Jacobi contradiction

On living rows, the head is in either case equal to \(P(c)\)
when nonzero: in the cubic construction \(w=v\) there since
\(BU=0\). There are at least **three** distinct living head
labels, since \(\dim BF_5=3\) and \(BF_5=(Bw)P_2\).
In the quartic construction the first head moments \(bwP_8=0\)
are paid using the real \(w,Cw\in F_4\); in the cubic
construction use the real \(v\in F_3\) and \(bvP_8=0\).
If there were at most nine living head labels, Vandermonde
would make each first head pool separately zero. Every such
label then needs at least two living peers of identical
\(w=P(c)\) and same \(c\). They have identical \(\,E_9\) reads
since \(U\) is raw; one independent localized coordinate
contrast per label gives at least three annihilators of the
rank-sixteen \(E_9\), impossible. Thus there are at least
ten **distinct living head labels**; no assumption was made
that the original rows or original raw peers had distinct
clocks. Substituting them in \(F(c)=u_0+wQ(c)\) gives
the exact polynomial identity \(F=PQ\) (both degrees at
most seven).

Let \(M=X\) if \(P(0)\ne0\), and \(M=1\) otherwise.
Use the true anchored input \(M(P-w)\) in the quartic
mask case, or \(M(P-v)\) in the cubic joint-block case,
and its first clock mark. Both fit grade five, by the
listed payments on \(w,Cw\) or \(v\), plus the invariance of
the true grade-five core for the corrections below.
The scalar model \(MP\) is nonzero, so separation through
grade five gives a first physical prefix not clearable by
\(U\). In the quartic case clear the two actual masks;
the first remaining nonzero read is offmask and offhead.
In the cubic case the contrast is zero on every effective
head block, and elsewhere \(v\) is local \(U\). Choose an
actual detector at the first failed joint block, killing
its restricted \(U\) and with nonzero constant read. Such a
detector exists because the contrast on that block is
constant modulo \(U\). Independently correct all strict
predecessors by one actual \(U\) vector; the second
contrast uses its genuine \(C\)-mark.
In both cases the failed read is at some \(x\ne0\) with
\(P(x)\ne0,\ F(x)=0\): zero is anchored or clear, and
the relation for \(F\) on the dormant block lies in \(U\).
The detector kills \(F_6=U+wP_3\) there.
Both strict advances have zero numerical detector read,
so their true primitive models give
\[
                             J[MP](x)=J[XMP](x)=0 .
\]
If \(M=X\), use the factor \(P\mid P_*\); if \(M=1\),
use \(P/X\mid P_*\). Both have degree at most three,
and \(x\) is an omitted nonzero root. The
[checked two-primitive Jacobi gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model)
contradicts the two equalities. It applies to both the fixed
\(J_5\) and the real degree-six pencil. Its exact fixed and
variable arithmetic replay is unchanged.

The companion module checks the new rank and grade budgets.
The full structural deduction is written, not a new native
Lean tableau theorem. In particular it is a guarded exit for
any number of ghosts, not an unrestricted width-eighteen
ERK12 exclusion.
