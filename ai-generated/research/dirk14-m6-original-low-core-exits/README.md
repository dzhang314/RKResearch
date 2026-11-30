# Real DIRK14 width nineteen: four exact exits from the original M6 gain

**Scope.** An original real ordinary lower triangular order-14 RK tableau
with 19 physical stages, full `E11` and the actual double gain at
`E7 → E8` is assumed. Its ordinary ranks from seven to eleven are
`14,16,17,18,19`. We exclude \(k=3\), every \(z=0\), every nonlocal
forward cubic at \(z=1\), and \(k=2,z=1\) with all numerical \(q\) pools
zero. Here \(k,z\) are the reverse and forward invariant-core dimensions,
not numbers of zero individual output weights. This is **not** a whole
\(M_6\) exclusion. The two other remaining rank gains \(M_4,M_5\) are
unaffected; the documented real interval stays 19–21.

The [original full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
binds \(C(2)\), the two literal endpoints, the actual terminal
\(c_s=1, A e_s=0, b_s\ne0, e_s\in E_7\), and \(D_1=D_2=0\).
We use its true one-exit flags, including the terminal-zero
\(M_7^0\), and \(0\le z\le2,0\le k\le3\). The rank vector is
\[
(\dim M_3,\dim M_4,\dim M_5,\dim M_6,\dim M_7^0)
=(1,2,3,5,6).
\]
Here \(M_j=\operatorname{Ann}E_{13-j}\). Reverse products used below are
only pairings of a paid covector with an original stage vector. We do not
multiply two arbitrary reverse covectors.

## 1. The three-axis case fails using only one actual quotient advance

Use original reverse physical order, \(Y=1-C\), actual reverse
transpose \(N\), and reversed ordinary column \(v\).
Every scalar input (v p(Y)) of degree at most four has
\[
N(v p)-v(Jp)(Y)\in M_5,qquad Jp(y)=\int_0^y p(t)\,dt .
\]
This is the genuine integration-by-parts read. \(Y\) and \(N\)
advance the true \(M_j\) by one. Write \(U=U_r\) for the maximal
\(Y\)-invariant subspace of \(M_6\).

We give the exact chronological detector used twice. For an invariant
space \(W\subset M_5\), choose the first two *proper-label failures* of
the zero-offset matching of \(v\) by \(W\): at each nonzero numerical
label, inspect the original physical rows of that label in order, and
declare failure when the entire seen prefix there cannot be matched
by the local part of \(W\). Since \(W\) is clock-invariant and annihilates
the unit, its members localized to any one label sum to zero. Every
label of nonzero pooled \(v\) must therefore eventually fail; at least
two distinct nonzero such labels exist by the true scalar moments,
testing the square of the hull with zero if not. Let \(a,b\) be the
first two failure labels, and take the prefix through the second
failure. At the failure row of either label a physical functional
on its seen local coordinates kills \(W\) and reads 1 on \(v\).
For \(p=y(y-a)(y-b)T\), \(\deg T\le1\), the entire observed (v p)
matches one \(g\in W\): use zero at \(0,a,b\), and at each other
label use one prefix-matching vector times \(p\) at that label.
Clock invariance permits adding these local matches. Causality
gives \(N(vp-g)=0\) through that entire prefix. The two actual
detectors then read the two primitives \(Jp(a),Jp(b)\), up to sign,
from the discrepancy \(N(vp)-vJp-Ng\). These two primitives have
rank two on \(T\): otherwise a primitive of degree at most five
would have double roots at \(0,a,b\).

If \(M_4\) were invariant, take \(W=M_4\), and both terms
\(N(vp)-vJp,Ng\) lie in \(M_5\). The read would factor through
\(M_5/M_4\), of dimension one, impossible. Thus the actual
\(M_5=M_4+Y M_4\), and \(M_4\) is **not** invariant.

Now assume \(k=3\). The actual backward cap of the dispatcher
gives \(M_4\subset U\); since \(U\) is invariant, \(M_5=U\) by
dimension. Apply the same detector with \(W=M_5=U\).
The discrepancy \(N(vp)-vJp\) is already in \(U\), so only
\(Ng\) contributes. The image of \(NU\) modulo \(U\) has rank
at most one: its kernel in \(U\) includes the two dimensions
\(M_4\) because \(N M_4\subset M_5=U\). The rank-two detector
is again impossible. This proves \(k\le2\) without using any
\(E_8\) forward rank equality.

In particular if \(k=2\), \(M_4\ne U\), and some member of the
actual \(M_4\subset U+\mathbb R q\) has a nonzero \(q\) component.
The actual nonzero reflected cubic \(d=D_3\in M_3\subset U\)
is clock-local: if it used two labels, \(d,Yd\) would fill the
two-dimensional \(M_4\) with an invariant space. All three-label
\(d\) cases at any \(k\) are also excluded: if \(d\) uses exactly
three labels, \(d\mathcal P_2\) fills the invariant \(M_5\) and
would force \(k\ge3\). Exactly two labels make \(M_4\) invariant.

## 2. A numerical spine paid by E7, not by the surplus E8

Return to forward \(c\). Write \(D=L_7'/56\) and \(G=xD\) for
the fixed shifted-Legendre derivative and its anchored factor;
\(D\) has six simple roots in \((0,1)\), and \(D(0)=D(1)=1\).
Let \(w\) be the genuine forward head. The terminal polynomial is
\[
e_s=G(c)+u_s+wS(c),\qquad
u_s\in U_f,\quad\deg S\le5-z.
\]
The genuine \(F_7=U_f\oplus w\mathcal P_{5-z}\) and its
clock advance show that
\[
 B_8:=E_7+C E_7=\mathcal P_7(c)\oplus U_f\oplus
                          w\mathcal P_{6-z}(c).
\]
In particular \((C-I)G(c)\in U_f+w\mathcal P_{6-z}\) reduces
\(c^8\) into this strip. This is a 15-dimensional proper subspace of
the **actual** \(E_8\); no extra \(F_8\) scalar leakage is refunded.

For the purely numerical spaces \(B_j=\sum_{i=0}^{j-8} C^i B_8\),
\[
 \operatorname{Ann} B_j=U\oplus q\mathcal P_{11-k-j}(c),
 \qquad
 B_j=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_{j-2-z}(c)
             \quad(8\le j\le12-k).
\]
For the first equality at \(j=8\), take the inverse \(C\)-shift
inside \(\operatorname{Ann} E_7=M_6=U\oplus q\mathcal P_{4-k}\).
Nodewise orthogonality to \(U\), and the at least \(7-k\) actual
\(q\)-support labels, ensure a drop of one polynomial degree.
Each further inverse shift repeat applies the same comparison.
For the second equality, reduce powers of \(c\) with
\((C-I)G(c)\) as above, and use the resulting dimensions for
directness. At \(j=12-k\) the annihilator is \(U\), so
\(B_\infty:=B_{12-k}=\operatorname{Ann}U\) is clock-invariant.
Its local trace is generated by \(1,w,U_f\) on each label, without
an assumption that this trace is a class algebra. The number \(m\)
of distinct nonzero-head labels (meaning (w\ne0) on some
physical row, allowing clock value zero) satisfies \(m\ge11-k-z\).

Two genuine moment consequences are
\[
  \sum_i q_i c_i^j=0\quad(0\le j\le11-k),\qquad
  \sum_i q_i w_i c_i^j=0\quad(0\le j\le9-k-z).
\]
For the first one either use the displayed \(B_\infty\)
or pair \(q\mathcal P_{4-k}\subset M_6\) with scalar \(mathcal P_7\).
For the second pair \(q\mathcal P_{5-k}\subset M_7^0\) with the
actual \(w\mathcal P_{4-z}\subset F_6\). If all numerical \(q\)
pools vanish, then at every actual \(q\)-support label the \(qw\)
pool is nonzero. Otherwise the localized \(q\) there would kill
\(1,w,U_f\), and hence belong to \(U\) by the actual local trace of
\(B_\infty\), contradicting its nodewise Euclidean orthogonality.
Such support uses at least \(11-k-z\) labels by Vandermonde.
The localized terminal relation paired by \(q\) now gives \(S=0\):
each of those labels forces a zero of \(S\), of degree at most
\(5-z\), and \(q_s=0\). Therefore every \(q\)-supported label
outside the seven roots of \(G\) costs a separate nonzero local
\(U_f\) direction in \(u_s=e_s-G(c)\). At clock 1 this concerns
the nonterminal block only; the literal terminal is \(q\)-silent
and \(u_s\) vanishes there. We obtain the necessary inequality
\(11-k-z\le7+z\) in this zero-pool case.

In the \(k=0\) branch the true nonzero \(d=qL\), with \(L\) affine
or constant, has at least six support labels. True dimensions
give \(M_4=qL\mathcal P_1, M_5=qL\mathcal P_2\).
If \(L\) is constant, the numerical identifications are exactly
\(E_8=B_9,E_9=B_{10},E_{10}=B_{11},E_{11}=B_{12}\).
If it is genuinely affine with root (
ho), any actual extra
\(F_8\) vector \(H\) outside \(B_8\) has
\(q(C^j H)=q(H)\rho^j\) for \(0\le j\le3\) and \(q(H)\ne0\):
its pairing on \(q\mathcal P_3\) annihilates precisely the
degree-three polynomials vanishing at (
ho). This is a
numerical *evaluation* pole, not a physical stage or an
assertion that \(H_s=0\). These descriptions are not further exits.

## 3. A small first-clean gate that never reaches E8

Call a physical coordinate clean if \(w\) and every vector of
\(U_f\) vanish there. The actual terminal relation restricts
its clock to the fixed grid \(\Lambda=\{0,1\}\cup D^{-1}(0)\).
Suppose `R` is a genuine stage vector of grade at most four,
with nonzero scalar model \(P\), supported only on clean physical
rows and equal to \(P(c)\) on all of them. If \(P\) is a nonzero
scalar multiple of either
* a divisor \(F\mid G\) of degree 2, 3 or 4, or
* \((x-\rho)F\) for a divisor \(F\mid G\) of degree 2 or 3
  and any real \(\rho\),
then such a contrast is impossible.

There is a supported proper clock: otherwise \(C(C-I)R\) is
literal zero with nonzero scalar model of degree at most six,
contrary to the genuine anchored scalar separation. Let \(a\)
be the first physical supported proper row. The input \(CR\)
vanishes on every earlier physical row, including any clean
origin or terminal-clock repeat at which \(R\) has vanished.
Indeed at clock 1 the only clean row is the literal terminal by
\(e_s=G(c)+u_s+wS\), and it is last. At \(a\) the true
commutator \(CA-AC-A^2\) on \(CR\) is a genuine pure grade-seven
vector and vanishes on the clean row. Its literal first-pivot
value is \(-a_{ii}^2 (CR)_i\), so \(a_{ii}=0\).
Therefore both \(A(CR)\) and \(A(C^2R)\) vanish at this pivot;
their pure errors cost at most seven. We have the two exact
polynomial tests
\[
                       J[xP](a)=J[x^2P](a)=0.
\]
In the fixed-divisor case the first test alone fails. In the
free-affine case, if \(j_i=J[x^i F](a)\), the tests would give
\(j_2=\rho j_1, j_3=\rho j_2\), hence
\(j_1j_3-j_2^2=0\), again impossible. In both cases \(F(a)\ne0\)
because \(P(a)\ne0\).

The latter nonvanishings are on fixed algebraic operands.
The [standalone replay](replay.py) enumerates the six possible
proper \(a\) and every subset of the other five proper roots
and zero of the claimed size. At the split prime 1237 the
product of \(J[xF](a)\) in degrees 2/3/4 is
1076/92/274 \(90/120/90 combinations\), and the product of the
two-by-two determinants in degrees 2/3 is 260/135.
An independent exact Fraction-based replay and a second split
prime, 202751, verify the same enumerations (their products
are in the receipt). The operands are integral at a place
above each prime, because the leading coefficient 429 and
all primitive denominators are units and the six roots split
simply. The products of **all** assignments are symmetric in
the six fixed roots, so if any real assignment vanished the
full product would be zero and have zero residue. No unknown
head or tableau parameter is reduced modulo a prime.

## 4. No zero forward core in this M6 shape

If \(z=0\), the actual nonzero forward cubic
\(h=A c^2-c^3/3=wH_f(c)\) with \(0\ne H_f\in\mathcal P_1\);
its genuine square is \(h^2=wP_4(c)\), \(P_4\in\mathcal P_4\).
The terminal relation implies at every head label
\(H_f^2G+S P_4=0\), including a possible root of \(H_f\).
If this polynomial is identically zero, the next list produces
a genuine clean contrast as in §3. The list uses only those
true low flags.

* If \(H_f\) is constant, rescale so \(h=w\). Then
  \(G+S P_4=0\), \(P_4\mid G\) has degree 2–4, and
  \(R=P_4(c)-h\) is a genuine clean contrast.
* If \(H_f\) is affine, normalize it to \(x-\rho\) by common
  rescaling. In the identity \(deg P_4=4,\deg S=5\) since
  \(H_f^2 G\) has degree nine. When \(H_f\nmid P_4\), then
  \(H_f^2\mid S, P_4\mid G\); use \(R=P_4(c)-H_f(c)h\).
  When \(H_f^2\mid P_4\), put \(F=P_4/H_f^2\mid G\)
  of degree two. The head fit is \(h=H_fF(c)\) off the pole
  and both sides vanish at an actual pole. Use \(R=(H_fF)(c)-h\).
* If \(H_f\\) has multiplicity exactly one in \(P_4\), put
  \(F=P_4/H_f\mid G\) of degree three and note \(H_f\mid S\).
  Without any active pole, use \(R=F(c)-h\). With an actual
  active pole, the terminal relation forces \(G(\rho)=0\).
  As \(F(\rho)\ne0\), then \(P_4=H_f F\mid G\); use the same
  grade-four \(P_4(c)-H_f(c)h\), which clears the actual pole too.

All are excluded by §3. If \(k\le1\), at least ten head
labels forced the polynomial identity of degree at most nine.
When \(k=2\), only the nonidentity with exactly nine distinct
head labels can remain. Its polynomial equals a nonzero
multiple of their monic squarefree hull \(K\). A head root
(
ho) of \(H_f\) necessarily satisfies \(P_4(\rho)=0\).
If also \(G(\rho)=0\), the terminal relation on an actual
nonzero head there forces \(S(\rho)=0\); this would make
\(H_f^2G+SP_4\) divisible by \((x-\rho)^2\), impossible.
Hence any active pole has \(G(\rho)S(\rho)\ne0\) and has
one common nonzero head amplitude \(-G(\rho)/S(\rho)\).
All off-pole heads have their single nonzero amplitude
\(P_4/H_f^2\), so at all sites \(w\) is zero or has one
common nonzero head value.

The zero \(q\)-pool case is impossible by §2 at \(k=2,z=0\).
The pooled \(qw\) row is not identically zero: otherwise
the pooled \(q\) row would be supported just at roots of \(G\),
using the unique head amplitude by clock and the separate
\(q_s=0\) literal terminal. This contradicts its moments
through degree nine and a nonzero \(q\) pool. Its moments
through degree seven show its exact nine-head weights are
\(\eta/K'\), \(\eta\ne0\), by the leading Lagrange coefficient.
For every \(R_4\in\mathcal P_4\) the actual product
\(h\odot wR_4(c)\) is grade nine. On each physical clock
block it is a multiple of \(w\) by the single-amplitude
rule, so belongs to \(B_\infty=\operatorname{Ann}U\).
The actual \(M_4\) has a nonzero \(q\)-component \(§1\), and
annihilates this product by its genuine grade. Thus
\[
       \sum_{K(a)=0}\frac{h_{\rm head}(a) R_4(a)}{K'(a)}=0.
\]
The unique interpolation polynomial \(V\) of those \(h\) values
on the nine distinct labels has degree at most three: degree
\(j\ge4\) would make the same read nonzero for \(R_4=x^{8-j}\),
taking the leading Lagrange coefficient. Also \(V\ne0\)
since \(h\ne0\) and \(h\) vanishes off heads. Terminal evaluation
gives \(H_fG+S V=0\) on nine labels and hence identically
by its degree at most eight. For constant \(H_f\), \(V\)
is proportional to a fixed divisor of \(G\) of degree 2–3.
For affine \(H_f\), \(V\) is cubic, and up to scale it divides
\(H_fG\): it is a fixed cubic or one affine factor times
a fixed quadratic. The actual clean contrast \(V(c)-h\)
is genuine grade three. Again §3 applies. This finishes **all**
\(z=0\), even with signed physical duplicate axes.

## 5. The one-core nonlocal cubic and the one-core zero-pool case

Let \(z=1\), so \(U_f=\mathbb R u\) is supported at one clock
\(\tau\). If \(h\notin U_f\), choose the common head scale
so that \(h=w+\gamma u\). Its true square
\(h^2=wP(c)+\xi u\) has \(deg P\le3\).
At off-\(\tau\) head labels \(w=P(c)\ne0\) and
\(\Delta=G+SP\) vanishes. If \(\Delta=0\) identically, \(P\)
is a fixed cubic divisor of \(G\) up to scale and
\((C-\tau)(P(c)-h)\) is a genuine grade-four clean contrast
with affine-times-cubic profile. The gate §3 excludes it,
and the identity is automatic when \(m\ge9\).
Thus only \(k=2,m=8\), with \(\tau\) head-active and
\(\Delta\ne0\), remains. There are seven off-\(\tau\) head
labels and they are the simple roots of \(\Delta\). In particular
\(\Delta(\tau)\ne0\). If \(G(\tau)=0\), then \(\tau\ne1\),
and the local terminal relation and local independence of
\(w,u\) force \(S(\tau)=0\), contradiction. So \(G(\tau)\ne0\).

First consider a **nonzero numerical q-pool**. The pooled \(qw\)
row cannot vanish: the localized terminal read would then
force pooled \(q\) onto the seven \(G\)-roots, contradicting
degree-nine moments. The \(qw\) row kills through degree six
and is on eight distinct labels, so is nonzero at every
head label. At \(\tau\), on the nonterminal block, the
actual unit from the terminal relation is \(1=a_0 w+b_0 u\),
with \(1-a_0P(\tau)\ne0\) by \(\Delta(\tau)\ne0\).
Put \(r=b_0-a_0\gamma\). If \(r=0\), then \(a_0\ne0\),
and \(h=1/a_0\) is constant on that block. Independent \(h,u\)
in the true square would then imply \(P(\tau)=1/a_0\),
impossible. Thus \(r\ne0\). Multiply \(1=a_0h+r u\)
by the actual \(h\); the identity is also valid at the
literal terminal if present there, because \(h=u=w=0\)
at that row. On this local block,
\[
     r h u=h-a_0 h^2,\qquad
     r q(hu)=(1-a_0P(\tau))(qw)_{\rm pool,\tau}\ne0.
\]
The first identity puts the supported (h u) in the local
trace of \(B_\infty\), using the actual square (zero outside
that block on the right of the localized identity).
Its true grade is nine. \(M_4\subset U+\mathbb R q\)
has a nonzero \(q\)-component and kills the product at grade
nine, and \(U\) kills it by its numerical trace. Contradiction.
No discrete-amplitude or physical folding hypothesis is needed.

If **all numerical q-pools are zero**, and \(z=1\), the
inequality in §2 leaves only \(k=2\), with equality eight.
There are exactly the seven \(G\)-root labels and one other
\(q\)-active label \(t\). Since \(S=0\), \(U_f\) is spanned by
the literal indicator \(H_t\) of its nonterminal block
\(the entire block unless (t=1)\). The terminal relation
leaves no stage outside those blocks and the literal terminal.
The \(qw\) pool at \(t\) is nonzero. Write the actual
\(h=\gamma w+\alpha H_t\). If \(\gamma\ne0\), the genuine
grade-nine product \(h H_t\) belongs to \(B_\infty\)
(it is the localized head plus a local mask) and its \(q\) read
is \(\gamma(qw)_{\rm pool,t}\ne0\).
If \(\gamma=0\), \(alpha\ne0\) and use instead \(hw\), also
a genuine grade-nine local head with nonzero \(q\) read.
In both cases the actual \(M_4\) mismatch contradicts this
read exactly as above. This completes all \(z=1\) nonlocal
cubic cases, and all \(z=1\) zero numerical \(q\) pools.
It uses **neither** a true pure \(E_8\) leakage refund nor
\(M_5=U+q\mathcal P_{3-k}\) at this gain.

## 6. Remaining M6 cells and reproducibility

The real original \(M_6\) residual now has \(k\le2,z\ge1\).
At \(z=1\) its actual \(h\in U_f\) and the \(q\)-pool is nonzero.
At \(z=2\) the usual low cap already puts \(h\in U_f\) but the
distribution of its local masks, the reverse visibility, and
both allowed pool alternatives are not all excluded. In particular
the real interval cannot be improved from this packet.

Run the input verifier, exact scalar replay, and stock Lean file:

    python3 -B verify_inputs.py --repo /path/to/RKResearch
    python3 -B replay.py
    lean -j1 M6LowCore.lean
    sha256sum -c SHA256SUMS

The Lean module checks both independent-place finite arithmetic
receipts (kernel `decide`), the two-point determinant cancellation,
and the denominator-free local grade-nine product identity. The
ordinary physical chronology, rank binding and grade transfers
in this proof are mathematical, not an end-to-end native tableau
theorem.
