# Ordinary order eight without a length-three mean-kernel generator

**Result.** There is a strict sixteen-stage real tableau
in the fixed-head three-port design with scalar precision nine,
ordinary order exactly eight, nonzero quadratic-defect mean,
and no nonzero zero-mean pure word through length three.
Its old quadratic defects are \(1/2,-1,-1\).
Thus lower-order rooted accuracy and the low-grade moment
shape do not justify assuming a paid singleton mean kernel.
The example fails order nine and the order-ten rank
conditions. It is not evidence for an order-ten tableau in
the no-paid-kernel branch.

## Literal construction

Use the sealed seven-row head, physical diagonal \(G\),
and the three reflected protected sites, as in the existing
order-six fixture. Let \(P\) be the protected hull and
\(\mathcal M\) its unit-coordinate weighted moment functional.
Choose live unit reverse clocks
\[
 (1,0,4,2,3,T),
 \qquad T=\mathcal M(XB_5)/\mathcal M(B_5),
\]
where \(B_5\) is the hull of the first five. The physical
nine-site hull then integrates to zero, and cardinal
quadrature gives precision nine. The replay checks all
distinctness and nonzero mass guards. Split the first
three site weights equally between their old and fresh
occurrences, with one fresh row at each live site. Old
reverse rows are \(1,0,4\); the first fresh row is at \(2\).
All reverse diagonals are one in unit coordinates.

Let \(D_x=\mathcal M(B_6/(X-x))\) and
\begin{equation}
 u_x\coloneqq \lambda/D_x,\qquad
 \lambda\coloneqq D_2/5 .
 \tag{1}
\end{equation}
Here \(D_2\) is the cardinal numerator at clock \(2\).
Prescribe the actual quadratic defect at the first three
old rows to be \(1/2,-1,-1\). At a duplicated site the
fresh value is \(2u_x\) minus its old value; at a single
live site use \(u_x\). On the protected rows use zero.
The resulting vector \(\mathbf g\) satisfies
\(M\mathbf g=\mathbf u\ne0\). Prescribe
\begin{equation}
 \mathbf h\coloneqq (3I-X)\mathbf g/2,\qquad
 \mathbf d\coloneqq (3I+X)\mathbf g/3 .
 \tag{2}
\end{equation}
These are literal defects to be realized by \(L\), not just
formal moment targets.

The first four strict rows of \(L\) have taps
\[
 (),\qquad (-1),\qquad (3,0),\qquad (3/5,1/2,-1/10)
\]
in stage order. Their direct substitution gives
\(L\mathbf1=\mathbf x,\ L\mathbf x=\mathbf x^{\odot2}/2+
\mathbf g,\ L\mathbf g=\mathbf h,\ L\mathbf x^{\odot2}
=\mathbf x^{\odot3}/3+\mathbf d\) there. In particular
the first fresh defect is \(1/5\), as in (1).
On every subsequent row, solve the four equations for its
four strict taps into those first four rows:
the columns are their values of \(1,x,x^2,g\), and the
targets, for a row of clock \(x_i\), are
\[
 x_i-1,\qquad g_i+x_i^2/2-x_i,\qquad
 d_i+x_i^3/3-x_i^2,\qquad h_i-g_i .
\]
The matrix is invertible: the old three clock columns
are a Vandermonde system, and the quadratic interpolant
of the old \(g\) takes value \(1\), not \(1/5\), at \(2\).
Thus the four identities hold on every physical reverse
row and the protected columns remain isolated.

Form the actual weighted forward suffix transpose \(B\),
append it with the archived \((E_fJ_f-BE_f)D_7\) feed,
and perform the three protected diagonal-twin redirects.
The protected forward suffix rows have only their diagonal
inside \(B\), by protected-column isolation. The exact
literal evaluation and strict-feed identities at the three
protected forward ports are the same as in the sealed
construction. The physical count is \(7+12-3=16\), and
its common nonzero diagonal is \(G\).

## Why ordinary order eight holds

Use \(x\) for the unit forward clock and \(X=1/G-x\)
for the unit reverse clock. Before redirects, head weights
are zero. On the forward suffix, actual profiles are pure
through size five because the head return is exact through
size four and the feed is \(E_fJ_f-BE_f\).
For a child of size \(n\), let \(h_n\) be its \(D_7\)
return minus its formal polynomial model, of degree at
most \(n-1\). A new primitive injects
\((E_fJ_f-BE_f)h_n\); it propagates an existing suffix
error by \(B\). Here \(J_f\) is integration in forward
unit coordinates. Clock multiplications by pure side
branches just give polynomials in the unit clock.

For a tree of size at most eight, an imperfect child
primitive must have child size at least five. There cannot
be two such children at one branching (their sizes plus
the root would total at least eleven). Hence all errors
propagate linearly along a single spine, and a size-five,
-six, or -seven injected residual has at most two, one,
or zero further letters, respectively. This accounting
also covers a side branch of size two by its pure
quadratic clock polynomial. We may expand its reflection
as shorter clock words.

Transpose such a context against the actual virtual
suffix weights \(b\). If its reverse coefficient vector
is \(\mathbf v\) and its formal reverse polynomial is
\(K\), the contribution of the injected residual, after
subtracting the exact scalar part, is
\begin{equation}
 \big\langle \mathbf v-E_rK,E_fJ_f h_n\big\rangle_b
 -\big\langle L\mathbf v-E_r(J_rK),E_fh_n\big\rangle_b .
 \tag{3}
\end{equation}
The exact scalar part vanishes by integration by parts
in the reflected variable:
\(\int K(1/G-x)J_fh_n(x)\,dx
=\int (J_rK)(1/G-x)h_n(x)\,dx\), on \(0\le x\le1/G\).
The scalar quadrature pays both integrands; their degrees
are at most seven. The brackets in (3) are signed weighted
pairings, not positivity arguments.

The size-five \(h_5\) vanishes at all three protected
ports by their literal evaluation rows and actual
size-five purity, so in reflected coordinates it is the
head hull \(P\) times an affine. From (1) the first five
weighted clock moments of \(M\mathbf g\) against the head
hull vanish: this is the cardinal sum
\(\sum_i x_i^j/B_6'(x_i)=0\), \(0\le j\le4\).
By (2) the corresponding moments through degree three
vanish for \(M(X\mathbf g),M\mathbf h,M\mathbf d\).
Every reverse zero-model word through length three is
a combination of these four defects. Thus the second
term of (3) for \(n=5\) vanishes.

For \(n=6\) the context has at most one letter, hence
\(\mathbf v=E_rK\), and its next primitive discrepancy
is a multiple of \(\mathbf g\). If the size-six child has
no size-five child of its own, its protected profile is
pure and \(h_6\) vanishes at all three ports. The pairing
then vanishes by the same cardinal moments, now with
quotient degree at most two. For \(n=7\) there is no
remaining letter and both reverse discrepancies vanish.

It remains to account for the first term of (3) on
\(h_5\) when its context has two letters. The only
nonzero reverse discrepancy then is a multiple of
\(\mathbf g\), from the reverse primitive applied to a
pure linear vector. In forward order this means the
first context letter is another primitive, passing
through the unary extension of the size-five child.
At each protected port the actual profile of that
unary extension is \(J_f(D_7\Phi_{\rm child})\)
evaluated there: its strict row is the literal
\((E_fJ_f-E_f)D_7\), and its self diagonal completes
the evaluation term. Therefore the size-six return
error \(h_6\) agrees at those ports with \(J_fh_5\).
The corresponding second term from the size-six
injection has exactly the opposite coefficient on the
same \(\mathbf g\). Their sum pairs \(\mathbf g\) with
\(J_fh_5-h_6\), which vanishes on the ports and has
degree at most five. It is again paid by the head-hull
cardinal moments. This accounts for the entire
single-spine error through size eight, so the rooted
conditions hold identically.

## What the fixture does not satisfy

The length-three pure span is exactly
\(\operatorname{span}\{\mathbf g,X\mathbf g\}\) by (2),
and its mean has rank two by (1). There is no paid
length-three mean-kernel generator. Yet the five
zero-model vectors
\(\mathbf g,X\mathbf g,X^2\mathbf g,LX\mathbf g,
L\mathbf x^{\odot3}-\mathbf x^{\odot4}/4\)
have a separated five-row minor on the unprotected
block. This is incompatible with the four-dimensional
pure space required by the actual order-ten moment rows.
The example does not survive those rows.

The exact replay `sdirk16-nonsparse-no-paid-kernel-fixture.py`
reconstructs the literal contracted tableau. It encloses
the targets for all 200 trees through order eight, and
separates 117 of the 286 order-nine residuals. In
particular the extension of the tree with two leaves
and a four-leaf bush as its children has residual in
\([0.000050813271,0.000050813272]\). This separation,
together with the exact profile argument above, gives
ordinary order **exactly eight**. The independent
five-row pure minor is enclosed in
\([-2653.66731871,-2653.66731870]\).
Standalone Python replay took 2.57 seconds.
