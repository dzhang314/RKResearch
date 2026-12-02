# Tight pooled-adjoint obstruction for a dense-six compensated \(11+8\) splice

This closes the real order-twelve compensated tail of the four
[exact eleven-row, three-contact forward heads](../erk12-f11-real-dense-six-three-contacts),
including arbitrary common nonzero rescaling, repeated suffix clocks,
zero output weights, signed coefficients and suffix clocks equal to a
forward contact. The two main ingredients are a causal filtration
argument that forces a specific minimal scalar rule, and an exact
contact-ratio check. This is **not** an unrestricted 19-stage lower
bound.

## 1. Precise layout and arbitrary forward output weights

Let \(A_F\) be an eleven-row real strict head. Suppose its true
rooted stage vectors through size six span \(\mathbb R^{11}\), and
it has a degree-five decoder \(D\) which returns the exact nominal
derivative polynomial on every such vector. Let
\[
       \mathcal C=\{0,a,b\},\qquad K(X)=X(X-a)(X-b)
\]
for distinct real contacts. At each contact the decoder evaluation
is the specified physical coordinate and its decoded primitive
from zero is exactly that physical incoming row, on arbitrary
input. Assume the cumulative true eligible source span through
each \(n=7,\ldots,11\) is \(K\mathcal P_{n-4}\), where
an eligible tree has all immediate children of size at most six
and its source is \(h_t=g_t-D\Phi_{t,F}\). Here
\(g_t(X)=|t|X^{|t|-1}/\gamma(t)\) is the usual exact
derivative polynomial, with \(\gamma\) the rooted tree factorial;
\(\mathcal P_d\) denotes polynomials of degree at most \(d\).

Append eight real scalar rows with physical clocks \(x_i\), a strict
eight-by-eight trailing block \(B\), and the original head attachment
\((I_X-BE)D\); \(E\) evaluates at the appended clocks and \(I_X\)
integrates from zero to each appended clock. These are indeed the row
clocks, since \(D\mathbf 1=1\). One can add three optional raw rows
with zero trailing taps at the contacts and then literally fold them
with their original head coordinates: their full incoming rows are
\(I_cD\), already proved identical. The resulting physical count is
\(11+(8+3)-3=19\). No distinctness among the eight appended clocks,
nor avoidance of the three contact clocks, is assumed. Let their
ordinary weights be \(\lambda\), and initially allow **any** forward
output covector.

If the resulting tableau has order twelve, define
\[
       \mu(p)=\int_0^1p(X)\,dX-\sum_i\lambda_i p(x_i).
\]
The appended physical stage vectors on trees through size six
are exact: their small-child defects are zero by the actual
decoder equation and strictness. The full physical rank of the
first eleven rows on these trees therefore forces the forward
output covector to be \(\mu D\). For any eligible bottom, every
small child primitive is again exact on the appended stages, even
when the bottom itself is bigger than six. Its output condition
is consequently \(\mu(h_t)=0\). The earned eligible size-seven
span already gives \(\mu(K\mathcal P_3)=0\).
On \(\mathcal P_5\), the joint kernel of the three contact
evaluations is \(K\mathcal P_2\); hence \(\mu D\) is a linear
combination of the three literal head coordinates. Thus there is
no extra arbitrary forward weight beyond these contact masses.
The order-twelve bush moments now give a scalar quadrature
rule exact through degree eleven, supported on the eight raw
appended clocks and the three contacts. We may treat the three
head masses as three extra raw rows at the contacts with zero
trailing rows and columns.

## 2. What the original rooted trees force on the grouped reverse words

Use reverse chronology on the eight appended coordinates, and
put \(T_i=1-x_i\), \(C=\operatorname{diag}(T_i)\), \(M=B^{\mathsf T}\)
in that reversed order. Thus \(M\) is strict lower triangular.
Let \(W_w\) be the original weighted column after a word in
\(M,C\), starting at \(\lambda\), and \(f_w\) the nominal model
obtained from 1 by \(J_T\) and multiplication by \(T\).
Every \(f_w\) is a scalar multiple of \(T^{|w|}\). The true
word defect is \(\delta_w=W_w-\lambda f_w(C)\), where the last
expression means coordinatewise evaluation multiplied by \(\lambda_i\).

Let \(u_1,\ldots,u_m\) be the distinct reflected clocks of the
appended rows **not equal to a reflected contact**. Write \(U\)
for summation over these literal equal-clock groups; discard
only the other, contact-valued coordinates in forming \(U\),
not in \(M\) or \(W_w\). Necessarily
\[
        \sum_{\ell=1}^m (U\delta_w)_\ell
               K(1-u_\ell) p(u_\ell)=0
        \qquad(p\in\mathcal P_{8-j},\quad j=|w|\le5).
        \tag{1}
\]
The projection is onto the noncontact groups even when their
masses cancel. The unweighted \(M\) is the literal transpose;
no nominal division by an individual or pooled output weight
is being used.

Here is the original tree argument for (1). Because the decoder
is true through six, the appended incoming primitive error on
a child \(t\) is
\[
        (BE-I_X)h_t+B e_t,
\]
where \(e_t\) is its actual appended derivative error. Through
size twelve every vertex has at most one child of size at
least seven. Follow that path to an eligible bottom. The
other child primitives at each vertex are exact monomials, with
product \(p_0\), say. Regroup the linear terms after transposition.
The bottom weight is \(W_w\) tested on \(h_{\mathrm{bottom}}\).
An interior junction gives the prior weighted column tested on
\(h_t-p_0I_Xh_{\mathrm{child}}\); the initial term has no
reverse defect. The continuous nominal terms telescope by
Fubini. Their polynomial products have degree at most eleven,
and thus the scalar quadrature integrates them exactly.

The interior differences vanish at the three physical contacts
because both the decoder evaluation and the incoming primitive
row there are literal. Their leading nominal polynomials cancel,
so their degree is at most \(6+\deg p_0\). After division by
\(K\) their degree is at most \(3+\deg p_0\). If the prior
word length is \(\ell\), the child has size at least seven
and its parent consumes one more node, so \(\ell+\deg p_0\le4\).
Thus the lower-length version of (1) kills that true interior
term. Reverse induction here is implemented by increasing word
length, starting with the zero-length defect identically zero.
Every word ending in a primitive can be tested by attaching
successive unary parents with the designated numbers of extra
leaves to any eligible bottom of size up to \(12-j\).
Reflected marks \(T=1-X\) are linear combinations of the
corresponding genuine leaf marks and unmarked terms. Words ending
in a mark follow by multiplication from the shorter condition.
The earned actual eligible source ranks then give (1). The
argument does not infer a source span from the shape of the
suffix or interchange a true and nominal small-child input.

Put \(N(T)=\prod_{\ell=1}^m(T-u_\ell)\).
There is an equivalent cofactor form,
\[
       (U\delta_w)_\ell K(1-u_\ell)
                  = \frac{q_w(u_\ell)}{N'(u_\ell)},\qquad
                  \deg q_w\le m-10+j ,
       \tag{2}
\]
with a negative degree bound meaning zero. Indeed the leading
coefficient in interpolation over the \(m\) distinct points
annihilates all polynomials through degree \(m-2\), giving
inclusion. Vandermonde rank gives exactly the same dimension.
The noncontact \(K(1-u_\ell)\) and nodal derivatives are nonzero.
Here \(m\le8\). In particular the grouped defects vanish through
grade \(q=9-m\) when \(1\le q\le5\). At the very next grade
within (2), the cofactor has degree at most zero.

## 3. The sharp dimension argument

At least four distinct noncontact groups have nonzero net
ordinary mass. If there were at most three, the scalar rule
would have at most six distinct effective sites. At most five
is impossible by the product of their squared nodal factors,
of degree at most ten and positive integral. Exactly six in
this case must include all three contacts, in particular zero.
Test \(X\) times the product of the other five squared nodal
factors; it has degree eleven, integral strictly positive and
zero scalar rule value. These tests use no sign or interior
restriction on any node or weight.

Set \(L=\ker U\), so \(\dim L=8-m\), and let \(L_j\) be the
span of the actual defects of word length at most \(j\).
By (1), \(L_j\subset L\) through \(q=9-m\).
Both \(C\) and \(M\) take \(L_j\) into \(L_{j+1}\).
For \(C\) this is direct. For \(M\), if
\(f_w=sT^\ell\), subtract the true defect of \(MC^\ell\lambda\)
times \(s\) from that of \(MW_w\). This is exactly
\(M\delta_w\). These claims are about the original causal words.

No plateau \(L_j=L_{j+1}\) with \(j\ge1\) inside that range
is possible. A plateau would be \(M,C\)-invariant. Quotient by
\(L_j\) while preserving the actual chronology, as follows.
Its \(C\)-invariance decomposes it by clock fibres, using the
polynomial projectors for the finitely many distinct eigenvalues.
In each fibre, take a reduced echelon basis choosing the first
available nonzero coordinate as pivot, in actual chronological
order. Each deleted coordinate's basis vector is congruent
to a combination of later coordinates of its own clock. Applying
the quotient to each nondeleted basis vector's image under strict
\(M\) therefore still gives only later coordinates. The quotient
matrix is strict, and the clock remains diagonal. This works also
for a fibre at a contact, or a fibre containing zero individual
weights. The quotient weight column still has nonzero pooled
mass at at least four noncontact labels because \(L_j\subset L\).

All actual defects of grades one and two vanish on this quotient.
Hence there
\[
                  M\lambda=C\lambda,\qquad
                  MC\lambda=C^2\lambda/2 .
\]
The earliest nonzero \(\lambda\) must have clock zero by the first
identity. At the earliest nonzero \(\lambda\) with nonzero clock,
all earlier coordinates of \(C\lambda\) vanish. Strictness
contradicts the second identity. This excludes the plateau
without any assumption that \(M\) itself is a normalized RK
method or that \(L\) is invariant.

Since \(q-1=8-m=\dim L\), these forced strict increases imply
\[
             L_1=0,\qquad \dim L_j=j-1,\qquad L_q=L .
\]
Thus \(M\lambda=C\lambda\) on the original eight raw slots.
The first nonzero raw weight lies at \(T=0\), and every positive
length word, as well as its nominal model, is zero at this
coordinate: all earlier raw weights are zero, \(M\) is strict,
and a mark there multiplies by zero. Every defect vanishes
there. Since \(L_q=L\), it cannot be a discarded contact fibre
(which would contain the corresponding basis vector in \(L\)),
nor a repeated noncontact group (which would contain a signed
difference with a nonzero entry there). It is an unmasked
singleton with nonzero ordinary weight.

If \(m\ge5\), grade \(q+1\le5\) exists in (2) and has constant
cofactor. The singleton at \(T=0\) kills that constant for every
word, so \(L_{q+1}\subset L\). This is one more impossible
plateau at \(q\). Thus necessarily \(m=4\).

## 4. The remaining four-group geometry and exact closure

For \(m=4\), the scalar rule has at most seven effective sites and
has nonzero mass at the actual primal endpoint \(X=1\) established
above. Six or fewer is impossible by testing \((1-X)\) times
the other squared nodal factors, of degree at most eleven.
Consequently **all seven distinct sites are effective**, with
both endpoints, both nonzero forward contacts in the interior-node
set described next, and four live distinct noncontact groups.
This conclusion includes literal appended contacts, repeated
ordinary clocks and cancellations; none was deleted from the
true adjoint.

The exactness of the seven-site quadrature gives the unique
Lobatto-seven nodal polynomial. Indeed its monic nodal polynomial
is \(X(X-1)G_5(X)\); testing its product with every polynomial
of degree at most four makes \(G_5\) monic orthogonal to that
space for the positive density \(X(1-X)\). The positive Gram
gives uniqueness, and the checker verifies the five moments
and five simple interior isolators of
\[
        132 G_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
The two nonzero head contacts must therefore be two of these
five roots. The exact F11 construction has two positive choices
of the ordered relative ratio of its nonzero contacts; both
are separated from all twenty ordered distinct Lobatto interior
ratios by more than \(1/100\). The other two F11 choices have
contacts of opposite signs. Neither situation permits a common
nonzero real rescaling to place the two contacts in that node set.
This closes the compensated splice for all four exact heads.

For a separate guard-independent observation in the special
case \(m=4\), if **none** of the eight appended clocks is a
contact, already \(N(C)\lambda=0\). The exact pooled fifth
primitive then requires \(J_T N=0\) at all four live regular
labels; its derivative \(N\) also vanishes at them. This is
impossible for its degree-five polynomial. The Lobatto ratio
above is what also closes the genuine extra-contact ghost cases
on the four specified heads.

The scope is the stated dense-six, three-contact, compensated
strict \(11+8\) layout. Neither another decoder/source rank,
nor a noncompensated attachment, nor general 19-stage methods
are excluded.

Run \(\texttt{sha256sum -c MANIFEST.sha256}\) and
\(\texttt{python3 -B lobatto.py | cmp - lobatto.log}\) with
Python 3, SymPy and python-flint. The companion forward model is
SHA-256 pinned. Set \(\texttt{F11_FORWARD_DIR}\) only if that
companion is not adjacent, and \(\texttt{RK_RESEARCH_DIR}\) to
the canonical research directory if replaying outside the repo.
The filtration proof is mathematical, not a numerical search
or a native Lean claim.
