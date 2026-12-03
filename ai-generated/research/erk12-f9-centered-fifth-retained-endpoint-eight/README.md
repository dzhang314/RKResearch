# A noncompensated centered-fifth 19-stage method of exactly order eight

This gives a strict **19-stage real ERK tableau of exactly order
eight** with an actual nonzero centered size-five incoming
contrast. It also pays the four specified true quadratic
conditions on that contrast through orders eleven and twelve.
It is a constructive control for a different order-twelve
architecture, **not** an ERK12 upper bound and not an order-nine
method. In particular it is outside the
[uniform direct F9 exclusion](../erk12-f9-three-contact-direct-topology-veto).

The real coefficients are defined by the fixed sextic forward
field and one isolated real radius, followed by exact linear
row prescriptions. The stated order follows from the original
rooted recursion below; the two outward tree enumerations
are separate literal checks, not the proof of equality.

## 1. An actual centered rather than pure fifth contrast

Use the larger real branch of the
[three-contact, rank-one-mean F9 head](../erk12-f9-three-contact-rank-one-means)
in units where the old horizon is 1. Let \(D_9\) be its
exact degree-four decoder, and \(0,1,\sigma\) its three
literal contact rows (\(\sigma\approx0.3120992\)).
The physical profile span through size four has dimension
six. Its extension by the size-five bush has dimension
seven, and adding the size-five tree consisting of a leaf
and a three-chain attached to the root has dimension eight.
These are exact physical calculations in the sextic field
on the original rows. Use size-normalized profiles for
selecting this contrast: every size-five nominal derivative
is \(X^4\). Let \(\psi_F\) be the latter actual profile minus
the bush profile. Thus \(D_9\psi_F=0\). Choose the actual
old row \(\chi\) vanishing on all through-four profiles and
on the bush, with \(\chi\psi_F=1\), by the fixed live
columns in \(\texttt{kernel.py}\).

The ten new raw rows have strict trailing block \(B\)
and head attachment
\[
                  (I_X-BE)D_9+q\chi .                   \tag{1}
\]
Here \(E\) evaluates at the ten literal raw clocks and
\(I_X\) integrates to them. The rank-one addition is
not a contrast of an already appended interpolated
pilot: it acts on the genuine through-five physical
span, so cannot be moved into the uniform direct
compensator. It does not change any clock because
\(\chi\) kills the all-ones column. The raw profiles
through size five are still nominal, by strict recursion;
each immediate child then has size at most four.
The first nonzero new raw derivative error is in an
actual unary size-six tree: it is \(q\chi(\Phi_{5,F})\).
The square tests are nevertheless needed at order eleven,
because two size-five incoming primitives can be used
at the same root.

## 2. Symmetric scalar mesh and the exact real square root

The twelve distinct scalar sites are the six reflected
pairs around \(1/2\): the endpoints \(0,1\), the pair
\(\sigma,1-\sigma\), and four raw pairs of radii
\[
                      1/10,\quad 1/5,\quad 3/10,\quad r .
\]
For those six radii write \(y_j\) for their squares.
The individual mass on either sign of the \(j\)-th pair
is half the cardinal quadrature weight of \(y_j\) for
the prescribed moments
\[
         \int_0^1 (X-\tfrac12)^{2k}\,dX
                     =\frac{1}{4^k(2k+1)},\qquad k=0,\ldots,5 .
\]
This gives exact scalar degree eleven: even degree
reduces to the six cardinal moments and odd degree
cancels by symmetry. No positive weight hypothesis
is made.

The ten raw chronological clocks are the eight raw
pair sites in the displayed order of radii (minus before
plus), followed by
\[
                v=1-\sigma,\qquad w=1 .
\]
Here \(v,w\) denote both the two last physical raw rows
and their clocks. The total mass at \(w=1\) is split
equally between this raw row and the old horizon row,
with all other site masses on their indicated rows.
The other two old contact weights are at \(0,\sigma\).
The raw \(w\) row is genuinely receiving, **not** fused
with the old row of clock 1.

Let \(N_8\) be the monic nodal polynomial of the actual
eight raw paired clocks. Give \(\lambda_iq_i\) the
values \(\kappa/N_8'(X_i)\) on those eight, with
\(\kappa\) chosen so that \(q=1\) at \(X=2/5\), and
give \(q=0\) at \(v,w\). Thus \(q\) is antisymmetric
on the eight paired sites, since \(N_8\) is symmetric
and \(N_8'\) changes sign. Leading interpolation gives
\[
          \sum_i\lambda_i X_i^j q_i=0 \qquad(0\le j\le6).
                                                               \tag{2}
\]
Define \(r\) as the unique root in the rational interval
of \(\texttt{kernel.py}\) of the original equation
\[
                         \sum_i\lambda_iq_i^2=0 .       \tag{3}
\]
At its displayed root \(r\approx0.4388402064303251533\).
Outward arithmetic gives opposite endpoint signs and
strictly positive derivative throughout the bracket, with
all scalar weight and distance denominators live. Thus
this is a genuine simple real root. Symmetry gives
\(\sum_i\lambda_i X_i q_i^2=\tfrac12\sum_i\lambda_iq_i^2=0\).
The two negative ordinary masses occur on the radius
\(1/5\) pair; the other indicated site masses are live.
The retained endpoint's half mass is also live.

## 3. The two true receiver rows

Only the raw rows \(v,w\) of \(B\) are nonzero.
First solve the row \(B_v\) on the first eight physical
donors, using three selected live columns. For the two
actual \(H_6\) source directions \(h\) of the head and
the actual centered column \(q\), prescribe
\[
     B_v E h=\frac{\int_0^1 J^2h}{\lambda_v(1-v)},
                 \qquad B_v q=0 .
\]
Write \(\beta=\lambda_v(1-v)/\lambda_w\), and set the
actual tap \(B_{w,v}=\beta\ne0\).
Let \(s_F=A_F\psi_F\) be the original old incoming
centered vector. It is zero at all three contact rows.
The genuine old square polynomial is \(P=D_9(s_F^2)\),
where the square is coordinatewise before decoding.

For the raw weighted covector \(W=\lambda^{\mathsf T}B\)
set \(W_w=0,\ W_v=\lambda_w\beta\), and solve its other
eight coordinates on seven selected live donor columns
for
\[
 \begin{split}
    W E f &=\int_0^1 J f \qquad(f\in K_3\mathcal P_3),\\
    W q&=0,\qquad W C_Xq=0,\\
    W(q^2-E P)&=-\int_0^1 J P .
 \end{split}                                                    \tag{4}
\]
The seven actual column types here are four old polynomials,
two genuine centered reads, and the true unary-square
column (not a nominal square). Finally set \(B_w\) on
the first eight donors to \((W-\lambda_v B_v)/\lambda_w\)
there. These are strict original prescriptions: all the
selected donors precede their receivers. The \(3\times3\)
and \(7\times7\) systems are checked directly with
outward pivots exceeding \(10^{-4}\) in magnitude.
All 19 literal rows are distinct; in particular the
retained \(w\) row has the nonzero \(v\) tap the old
contact row cannot have.

Since \(W_X=\lambda^{\mathsf T} C_X B=
W-\lambda_v(1-v)B_v\) and
\(W B=\lambda_w\beta B_v\), the equations give
\[
 \begin{split}
    W_X E h&=\int_0^1 XJh,\qquad W_Xq=0,\\
    W B E h&=\int_0^1 J^2h,\qquad W Bq=0 .
 \end{split}                                                    \tag{5}
\]
The old-source identity used here is the exact Fubini
\(\int Jh-\int XJh=\int J^2h\) for each of the **two**
literal directions, not a ratio fit.

## 4. Exact order through eight

Write \(g_t\) for the nominal derivative polynomial,
\(h_t=g_t-D_9\Phi_{t,F}\), and \(e_t\) for the actual
raw suffix derivative error. Through ordinary size eight
there is at most one child \(u\) of size at least five,
and all other child primitives are true. With their
nominal product \(p\), (1) gives the literal suffix
contribution
\[
       e_t=p\bigl(B(Eh_u+e_u)-E Jh_u
                              +q\chi(\Phi_{u,F})\bigr).    \tag{6}
\]
At an old contact the corresponding deviation is
\(-pJh_u\) there because its row is the actual
integration functional on \(D_9\).
The full scalar moments are exact at all degrees
needed in this calculation.

If \(u\) has size five, \(h_u=e_u=0\); (2) kills
(6). If it has size six, \(h_u\in H_6\) and
\(e_u\) is a multiple of \(q\) (zero unless the
root of \(u\) is unary with size-five child).
The other-child product at the current root is
constant or proportional to \(X\); (4) and (5)
pay the corresponding \(W\) or \(W_X\) reads exactly,
and (2) kills the direct \(q\) term.

If \(u\) has size seven, its current parent is unary.
When \(u\) has no size-six child, its own error is
zero or a multiple of \(Xq\), and \(h_u\) vanishes
at the three contacts and lies in \(K_3\mathcal P_3\).
Thus (4) pays both terms. Otherwise \(u=[u_0]\)
with actual size-six \(u_0\) and
\(h_u-Jh_{u_0}\in K_3\mathcal P_3\) by the literal
contact incoming integrals. In (6) use
\[
 \begin{aligned}
   W E h_u+W e_u
    &=W E(h_u-Jh_{u_0})+W B E h_{u_0}\\
    &=\int J(h_u-Jh_{u_0})+\int J^2h_{u_0}
      =\int Jh_u.
 \end{aligned}
\]
The dropped terms are exactly \(W Bq\) and \(Wq\),
already zero, and the parent direct \(q\) term
is paid by (2). This exhausts all original trees
through size eight, without using small interval
residuals as exact equalities.

## 5. Four true square paths and exact failure at nine

Regard \(\psi\) as the full centered size-five
physical linear combination: \(\psi_F\) on old
rows and zero on the truthful new profiles. Then
the actual full incoming vector \(A\psi\) has
old part \(s_F\) and raw part \(q\).
Thus the rooted square and the square with one
leaf at the root have zero elementary weight by
(3) and symmetry. Its original unary parent is
zero because (4) pays \(W(q^2-E P)=-\int JP\)
exactly. The nested square with children
\([\psi]\) and \(\psi\) is also zero: its raw
weight is a \(q\)-multiple of the actual incoming
vector of \(A\psi\). Its polynomial term is killed
by (2), its new correction by (3), and the term
in \(B\) vanishes because \(B\) transmits only
into the two rows where \(q=0\). These are
the four specified original two-centered-child
configurations through size twelve, not a claim
that every tree at those orders is satisfied.

Two separate literal rooted recursions, raw root
multisets and normalized leaf graft, each check all
200 original weights through size eight, and check
all four physical square formulas. The tree with
two leaf children and the size-six bush as the
third child has a size-nine defect strictly in
\((-0.000011475,-0.000011474)\) in ordinary elementary
weights. This establishes exact order eight, not
ordinary order nine or twelve.

## Replay

With Python 3 and python-flint run:

    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
    python3 -B trees.py | cmp - trees.log

Set RK_RESEARCH_DIR to the canonical repository research
directory if needed. The earlier exact sextic forward
manifest is pinned. The one scalar real root and original
row solves define the tableau; no approximate coefficients
are used as definitions and no Lean verification is claimed.
