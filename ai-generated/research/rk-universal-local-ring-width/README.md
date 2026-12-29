# Universal finite-prefix width over local rings

The earlier [height-grid theorem](../rk-universal-height-grid/README.md)
establishes the exact count when sufficiently many unit-separated
scalars exist. There is a different general principle that needs no
such grid, and that accommodates nonreduced rings and small residue
fields.

Let $R\ne0$ be a commutative local ring with maximal ideal
$\mathfrak m$ and residue field $k=R/\mathfrak m$.
Let $U_p\subset R^{T_p}$ be the recursively feasible prefix module.
Suppose $U_p$ is finitely generated. Then the minimum width of a
single fixed stage matrix realizing every element of $U_p$ by varying
the output coefficients is

$$
 \boxed{\dim_k(U_p/\mathfrak m U_p).}
\tag{1}
$$

This is the same for unrestricted RK, ERK, DIRK and each prescribed
common diagonal. If $U_p$ is not finitely generated, no finite
universal-stage matrix exists, though individual feasible assignments
still have finite realizations.

## Proof

Restriction to trees through order $p-1$ defines a surjective map
$U_p\to U_{p-1}$, because every feasible lower prefix has a finite
tableau and therefore some higher prefix. Thus all preceding modules
are finitely generated. Induct on the cutoff, starting at the empty
prefix with no stages. Start the order-$p$ construction with an
optimal explicit tableau for $U_{p-1}$ having
$\dim_k(U_{p-1}/\mathfrak m U_{p-1})$ stages.

The old stage rows, regarded as elements of $U_p$, are independent
modulo $\mathfrak m U_p$: their images in
$U_{p-1}/\mathfrak m U_{p-1}$ form a basis by the induction
hypothesis. By the recursive tree-row theorem the rows
$$
 m_p(z)_{[u_1,\ldots,u_\ell]}=\prod_j z_{u_j},
 \qquad z\in U_{p-1},
$$
span $U_p$. Each can be realized as a new actual stage reading only
from the old tableau, because its extension data $z$ can be obtained
by choosing output coefficients of the old universal matrix.
Select just enough new rows so that the old and new residues form a
basis of $U_p/\mathfrak m U_p$. Nakayama's lemma now implies that
the actual stage rows generate $U_p$. The new stages read only the
old stages, so the tableau is explicit and has exactly (1) stages.

Any universal stage matrix with $s$ stages gives a surjective map
$R^s\to U_p$. Reduction modulo the maximal ideal gives
$k^s\to U_p/\mathfrak m U_p$, so $s$ cannot be smaller than (1).
Finally simultaneous diagonal translation preserves the feasible
prefix space, with no increase in width.

For a finite product of local rings, combine the constructions
componentwise, padding all to the maximum of their widths; projection
gives the matching lower bound. In particular, every finite
commutative ring is covered by this exact criterion. The residue
quotient in (1) is a quotient of the feasible module, **not its
coordinatewise reduction**. These differ for nonreduced rings.


## Exact semilocal extension without a Noetherian assumption

More generally let $R$ be semilocal, with finitely many maximal ideals
$\mathfrak m_1,\ldots,\mathfrak m_t$, and suppose $U_p$ is finitely
generated. The optimal common universal stage width is

$$
\max_i\dim_{R/\mathfrak m_i}(U_p/\mathfrak m_i U_p).
$$

To patch the local tableaux one needs a stronger congruence than
coordinatewise reduction. The following elementary lemma supplies it.

**Polynomial congruence.** Let $V$ be an $R$-module and $U\subseteq V$
a submodule. If $F(z)=v_0+zv_1+\cdots+z^d v_d$ takes all scalar
values in $U$ and $b\in I$ for an ideal $I$, then
$F(b^d)-F(0)\in IU$. The individual coefficients need not lie in $U$.

Indeed put $g_j=F(b^j)-F(0)=\sum_{k=1}^d b^{kj}v_k$.
The difference operator $g_{j+1}-b g_j$ eliminates the first
geometric power, and inductively the operators with factors
$b^2,\ldots,b^d$ eliminate all the others. Each elimination preserves
membership in $U$ and is congruent to a forward shift modulo $IU$.
After $d$ steps the resulting value is zero, so $g_d\in IU$.
In fact only membership of the constant value and of the first
$d+1$ sampled values is needed. If $D\ge d$, apply the lemma to
$z\mapsto F(b^{D-d}z)$ to get the same assertion for $F(b^D)$.

For RK stage rows through order $p$, apply this to the polynomial
in $z$ given by the actual tableau $A+zB$: each coordinate has
degree at most $p-1$ and every evaluation is a feasible stage row.
Thus

$$
  W_i(A+b^{p-1}B)-W_i(A)\in I U_p\qquad(b\in I).
$$

This argument works even when the ambient prefix module is not
Noetherian, and avoids assuming that reduction on $U_p$ is saturated.

For the semilocal theorem take local optimal explicit matrices of
width at most $s=$ the displayed maximum, using localization of
the feasible prefix module and the local theorem. Pad to width $s$.
Each local tableau can be written $A_i=C_i/d_i$ for a global
strictly lower triangular matrix $C_i$ and $d_i\notin\mathfrak m_i$.
Choose $v_i$ globally with $b_i=1-d_i v_i\in\mathfrak m_i$. Set
$D=\max(1,p-1)$ and replace the local stage matrix by the global
matrix

$$
 \widetilde A_i=C_i v_i\sum_{j=0}^{D-1}b_i^j.
$$

In the localization this is $(1-b_i^D)A_i$, so its stage rows
have the same image modulo $\mathfrak m_i U_p$ by polynomial
congruence. By the Chinese remainder theorem choose scalars $e_i$
equal to one modulo $\mathfrak m_i$ and zero modulo every other
maximal ideal. The binomial expansion of
$1=(e_i+(1-e_i))^{2D-1}$ splits into a sum
$\chi_i+(1-\chi_i)$ with $\chi_i$ divisible by $e_i^D$
and $1-\chi_i$ divisible by $(1-e_i)^D$. Put

$$
 A=\sum_i\chi_i\widetilde A_i.
$$

For each $i$ the difference $A-\widetilde A_i$ is a sum of
matrix perturbations divisible by a $D$-th power of an element
of $\mathfrak m_i$. Polynomial congruence applied successively
shows their stage rows agree modulo that ideal times the feasible
module. Nakayama's lemma in each localization gives local
generation; hence the global rows generate $U_p$. The global
matrix is explicit because every summand is. The local generator
counts give the matching lower bound. A simultaneous diagonal
shift again preserves the optimal width.

This patching argument does not require Artin–Rees or any assumption
on how the feasible module sits inside the ambient prefix space.

## Exact low-order feasible modules over arbitrary rings

Let $R$ be any commutative ring. Define the ideals

$$
 I=\langle x^2-x:x\in R\rangle,\qquad
 J=\langle x(x-1)(x-2):x\in R\rangle.
$$

Through order three there are four ordinary rooted trees. In order
(leaf, two-vertex chain, three-vertex bush, three-vertex chain), the
recursive root row is $(1,x,x^2,y)$ for arbitrary $x,y\in R$.
Subtract the first two basic rows to isolate
$(0,0,x^2-x,0)$, and use $x=0,y=1$ to separate the final
coordinate. Thus

$$
 U_3\simeq R^3\oplus I,
 \qquad f(\text{bush}_3)-f(\text{chain}_2)\in I.
\tag{2}
$$

The equivalence, not just necessity, holds. In particular a finite
fixed universal matrix exists through order three exactly when the
Boolean-defect ideal $I$ is finitely generated.

Through order four the eight ordinary coordinates may be listed as
$(1,x,x^2,y,x^3,xy,z,w)$ in a root row. Here the fifth coordinate
is the four-vertex bush, the sixth is the root with one leaf and one
two-vertex chain as children, the seventh extends the three-vertex
bush, and the eighth is the four-vertex chain. The extension
parameters obey $z-y\in I$, with $x,y,w$ arbitrary.
The exact feasible module is

$$
 U_4\simeq R^5\oplus I\oplus J\oplus I.
\tag{3}
$$

The three constrained coordinates, in triangular Newton coordinates,
are the three-vertex bush minus the two-vertex chain, the four-vertex
bush minus three times the three-vertex bush plus twice the two-vertex
chain, and the four-vertex extension of the bush minus the
three-vertex chain. They belong to $I,J,I$, respectively.

To see sufficiency, choose $x,y=0,1$, $z=y$, and vary $w$ to
isolate the five unconstrained coordinates (the product coordinate
$xy$ is separated by the ordinary two-variable inclusion-exclusion
difference). Vary $z-y$ independently in $I$. The remaining
two Newton coordinates have generators
$$
 r(x)=(d(x),b(x)),\qquad d(x)=x^2-x,\quad b(x)=x(x-1)(x-2).
$$
They generate $I\oplus J$, because
$$
\begin{aligned}
 r(3)-3r(2)&=(0,6),\\
 r(x+1)-r(x)-x r(2)&=(0,3d(x)),\\
 r(-x)-r(x)-x r(2)&=(0,-2b(x)-6x^2).
\end{aligned}
$$
The first two identities give $(0,6x^2)$ and
$(0,3b(x))$, using $b(x)=(x-2)d(x)$. The third then
gives $(0,2b(x))$. Subtraction gives $(0,b(x))$, leaving
$(d(x),0)$. All steps are ring identities, including in
characteristics two and three. This proves (3).

These decompositions are not expected to extend mechanically to
higher grades: over $\mathbb F_4$, for example, the degree-four
falling-factorial coordinate is not the zero function but the
five scalar monomials through degree four are dependent.

## Consequences and examples

For a local ring, if the residue field differs from $\mathbb F_2$,
the ideal $I$ is the whole ring (lift a residue not zero or one).
If the residue field is $\mathbb F_2$, $I=\mathfrak m$: every
Boolean defect lies in $\mathfrak m$, and for $x\in\mathfrak m$
the element $x-1$ is a unit, so $x\in I$. When finitely generated,
the exact width through order three is therefore
$$
 3+\dim_k(I/\mathfrak m I).
$$
In particular for $R=\mathbb F_2\ltimes\mathbb F_2^r$, the radical
has square zero and dimension $r$, so the width is exactly $r+3$.
Equation (3) gives width $3r+5$ through order four, since
$I=J=\mathfrak m$. These widths grow without bound at fixed
cutoff as the nonreduced ring varies, even though each ring is finite.

Over an arbitrary ring there is a fixed **four-stage explicit**
tableau realizing every ordinary order-three assignment exactly iff
there exist $x,y,a,b\in R$ with
$$
 a(x^2-x)+b(y^2-y)=1.
\tag{4}
$$
For necessity, a four-stage explicit matrix has coordinate determinant
$c_2[c_3(c_3-c_2)(A\mathbf c)_4-
c_4(c_4-c_2)(A\mathbf c)_3]$.
If it is a unit, $c_2$ is a unit; divide the clocks by it and absorb
unit factors into the coefficients to obtain (4). For sufficiency use
$$
 A=\begin{pmatrix}
 0&0&0&0\\1&0&0&0\\x+b&-b&0&0\\y-a&a&0&0
 \end{pmatrix}.
$$
Its coordinate determinant is the left side of (4). A common diagonal
shift preserves this criterion for prescribed SDIRK. This does not
assert that the same criterion is necessary for general DIRK.

Finally $R=\mathbb F_2[X_0,X_1,\ldots]$ has non-finitely generated
$I$. If a finite generator family existed, choose an indeterminate
not occurring in any generator and specialize all the others to zero.
The family maps to zero (its constant coefficients are zero in
$\mathbb F_2$) but the selected indeterminate's Boolean defect maps
to $X^2-X\ne0$. This contradicts generation. Therefore **no finite
universal fixed stage matrix exists** even through order three over
this ring, though every individually feasible assignment has one.

## Verification scope

The general local and semilocal width theorems and order-four
decomposition are written arguments. The order-three decomposition,
fixed-ERK four-stage determinant criterion, infinite-variable
obstruction and exact $r+3$ width over the square-zero rings are
certified in Lean. The general polynomial congruence lemma and its
application to actual stage-prefix rows are also Lean-certified,
including over arbitrary commutative rings. The exact replay checks
feasible modules over integer residue rings and square-zero finite
rings, the explicit four-stage chart and module-valued congruences.
These results concern arbitrary prescribed prefix values, not
classical RK order conditions or new minima for orders 1–20.
