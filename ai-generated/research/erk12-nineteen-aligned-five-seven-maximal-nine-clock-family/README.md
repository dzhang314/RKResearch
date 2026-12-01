# Finite first-bad clocks at nine maximal-primal labels with both bad labels nonmodel

**Result.** In the remaining real strict width-nineteen
ordinary ERK12 protected aligned full-spread \((5,7)\)
chart with true \(\dim L_4=4,\dim L_5=5,\ r=7,q=2,N=9\),
assume both actual bad labels \(a,b\) in the
[three-dirty inlet](../erk12-nineteen-aligned-five-seven-three-dirty-inlet/README.md)
have \(F(a),F(b)\ne0\), where \(F=XD\).
Then the first bad \(a\) belongs to a **finite explicit
algebraic clock family**. For each of the 120 possible
physical orders of the five fixed honest interior clocks
there is a specified nonzero polynomial of degree at
most fifteen which vanishes at \(a\). Such an \(a\)
fixes the projective quartic \(G_0=(X-a)(X-b)P\);
the second bad \(b\) is one of its other roots and the
actual quadratic fit \(P\) is fixed up to scale.
This does not claim these surviving shapes impossible.
N9 with one bad at a model root of \(F\) is separate.
An actual bad clock \(1\) is allowed in this leaf
(\(F(1)=1\)); no forbidden endpoint is silently removed.

Use original grades rooted size minus one and all
flags of the
[many-head ledger](../erk12-nineteen-aligned-five-seven-maximal-primal-many-heads/README.md).
The exact spaces are
\[
 \begin{gathered}
 F_6=wP_6(C), \qquad
 W=\operatorname{Ann}(E_6)=L_5=K+sP_1(C),\\
 L_4=K+\mathbb R s,\qquad \dim K=3,\qquad
 F_7=wP_7(C)+\mathbb R(JF)(c),\\
 F(c)=e_{19}+wQ(c),\quad Q\in P_6,\qquad
 D(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
 \end{gathered}
\]
Here \(K\) is the maximal clock-invariant subspace
of \(W\), \(Y=I-C\), \(B=\operatorname{diag}(b)\),
and \(Bw\in K\). The count \(N=9\) counts distinct
actual \(w\)-active numerical labels, and \(\Xi=Z(D)\)
is the set of five fixed real interior roots.
The true quadratic \(d=Ac-c^2/2=wR(c)\) has two
distinct nonzero bad labels \(a,b\) in physical order.
Write \(R_*(X)=(X-a)(X-b)\) for the monic hull,
which is proportional to \(R\), and keep the
actual fitted defect polynomial \(P\) of degree at
most two: \(d_i=P(c_i)\) whenever \(d_i\ne0\).
At the first bad \(a\), the genuine
\(C(P(c)-d)\) has zero strict predecessors and
\(F_4=dP_2\) vanishes there, giving
\(J[XP](a)=0\) as in the inlet.
Write
\[
                         G_0=R_*P .
\]
It is nonzero.

## 1. Seven actual honest labels and an exact supported model

Call an original row honest if \(w_i=0\).
Its numerical reads through grade six are its
true scalar evaluations. Every fixed label
\(\mathcal N=\{0,1\}\cup\Xi\) has such a row,
and there are no other honest labels.
Here is the full local-rank reason.
On any numerical fibre \(E_6\) reads exactly
\(\langle 1,w\rangle\); the annihilators of these
local reads sum to the actual invariant \(K\).
Thus the sum of local ranks is \(19-3=16\).
Every nonfixed fibre has \(w_i=F(c_i)/Q(c_i)\)
uniform and nonzero, and contributes one
active rank. At each of the fixed nonunit
labels \(\{0\}\cup\Xi\), both \(F\)-nonmodel
bad labels are absent, so \(R\ne0\). On its
active reads \(w_i=P(c_i)/R(c_i)\) is uniform;
at unit, all nonterminal active peers have
the same \(w_i\) by \(F(1)=1\) and its marker
equation, even if unit is a bad label.
Each fixed site therefore contributes at most
one extra local read above its active rank
(either a headless one-read fibre or a rank-two
honest and active fibre). Since \(16=9+7\),
all seven are present with that extra honest read.
The honest unit row is only physical 19:
otherwise its honest peer would agree with it
on \(E_6\), contradicted by \(e_{19}\in E_6\).

Let \(x_1,\ldots,x_5\) denote the first occurrences
of the five honest interior labels in forward
physical chronology. A numerical model will be
called supported honestly at grade six when it
is the scalar model of a genuine \(E_6\) vector
zero on all active rows. This space of models
has dimension at least five: \(\dim E_6=14\)
and its projection to active rows has rank
at most nine, since the local active value
is uniform at each active label. The scalar
model map is injective on its kernel: an actual
pure \(wP_6\) supported honestly is zero.
The model \(F\), from the literal terminal,
is one such model.

Choose a nonzero genuine supported model
\(p\in P_6\) vanishing at \(0,x_1,x_2,1\);
the four linear conditions leave at least
one dimension. Its actual vector has zero
strict predecessors at the first appearances
of \(x_1,x_2,x_3\): all active rows vanish,
all honest rows previously seen have one of
the specified zero clocks, and terminal is
later. The advance is through grade seven
with pure error in \(wP_7+\mathbb R JF(c)\).
Hence \(Jp+\lambda JF\) vanishes at \(x_1,x_2,x_3\)
for a single real \(\lambda\). It vanishes at
zero by anchoring and its derivative vanishes
at \(0,x_1,x_2\) because \(p+\lambda F\) does.
Counting all multiplicities in degree at most
seven gives
\[
   Jp+\lambda JF=\gamma T,\qquad
          T=X^2(X-x_1)^2(X-x_2)^2(X-x_3).
\]
Here \(\gamma\ne0\): otherwise \(p=-\lambda F\)
would be zero since \(p(1)=0,\ F(1)=1\).
Therefore \(T'=(p+\lambda F)/\gamma\) is itself
a genuine grade-six honestly supported model.
This is a consequence of the single true
\(JF\) spill, not assumed stage order seven
at the honest rows.

## 2. A strict original-row comparison on only the honest scores

For each fixed label \(\xi\in\mathcal N\),
let \(\rho_\xi\) be its earliest physical
honest representative. Thus \(\rho_0=1\),
\(\rho_1=19\), and the other representatives
are ordered \(x_1,\ldots,x_5\). No original
stage is erased by this construction.

The pooled ordinary weights on the honest
rows are exactly the fixed positive Lobatto
weights \(\omega_\xi=\int_0^1\Lambda_\xi\),
where \(\Lambda_\xi\) is the degree-six
cardinal of the seven fixed labels. Indeed
\(Bw\in K\) and the actual \(w\)-amplitude
on active peers is uniform and nonzero, so
the ordinary \(b\) pool on **only the active
peers of each label** is zero. The original
scalar moments thus determine the honest
pools uniquely from the seven-node rule.
That rule is exact through degree eleven:
divide a polynomial by \(X(X-1)D\), use
the given Jacobi orthogonality for the
quotient of degree at most four, and apply
interpolation on the remainder of degree
at most six. Its weights are strictly positive
by the respective nonnegative one-site tests
\(X(1-X)(D/(X-\xi))^2\) at interior labels and
\(XD^2,\ (1-X)D^2\) at the endpoints.

Define \(\widetilde b\) on the original physical
rows to be zero except \(\widetilde b_{\rho_\xi}
=\omega_\xi\). The row \(b-\widetilde b\)
belongs to \(K\) **locally on each actual
clock fibre**: it kills both \(1\) and \(w\)
there by the two separate pool identities.
A row in \(K\) has zero honest pool at each
label, since \(w\) is uniform on the active
part and vanishes on the honest part.
Set \(\mu_\xi=\sum_{c_i=\xi,\ w_i=0}s_i\), and
\(\mu_1=0\) at clock one because its only
honest coordinate is the literal unit axis
in \(E_6\). Project rows to the sums on the
honest subsets of the seven fixed fibres.
This projection sends \(W\) into
\(\mu P_1\), with \(K\) killed.

For any \(f\in P_4\), the true row
\[
                 \widetilde b f(Y)A-\widetilde b (Jf)(Y)
                                 \in W.
\]
The original row with \(b\) in place of
\(\widetilde b\) is in \(W\) by the true
[reflected Fubini primitive](../erk12-nineteen-aligned-five-seven-cubic-reflected-row/README.md#2-original-strict-row-evaluation-and-its-true-grade-cap),
at cost \(4+1+6=11\).
The difference before advance lies in invariant
\(K\), hence its advance is in \(W\) by
\(K\subset L_4,\ L_4 A\subset L_5\); the target
model correction is in \(K\) by invariance
even with the degree-five primitive. This
checks the actual paid grade independently
of the chosen representatives.

For honest labels define the seven-square
matrix
\[
    (A_H)_{\xi,\eta}
       =\sum_{c_j=\eta,\ w_j=0} A_{\rho_\xi,j}.
\]
It is strict in the original representative
order: any donor in such a sum has physical
index at least \(\rho_\eta\); an earlier donor
therefore has earlier representative and
cannot share the source's honest label.
The projected row identity is thus the exact
strict scalar comparison
\[
 \omega\, f(1-c_H) A_H-\omega\, (Jf)(1-c_H)
                  \in \mu P_1(c_H).
\]
This is a row comparison only, not a primal
quotient or an ordinary transposed RK method.

## 3. The last four honest adjoint pools are fixed up to scale

In reflected order the first four nonzero
honest clocks have original labels
\(x_5,x_4,x_3,x_2\). For \(k=5,4,3,2\) use
\[
                 f_k(X)=X\prod_{j>k}(X-(1-x_j)).
\]
It is truly degree at most four and clears
every later honest representative in original
order, including the unit source. The actual
comparison therefore has zero advance read
at \(x_k\). The exact fixed omitted-factor
test gives \(J f_k(1-x_k)\ne0\):
the factors other than \(X\) are distinct
reflected fixed Jacobi roots, and \(1-x_k\)
is not one of them. Consequently \(\mu_{x_k}\ne0\)
for all four.

The actual grade-six model \(T'\) from §1
paired with \(s\) and \(sC\) gives
\[
          \sum_{j=3}^5 \mu_{x_j} T'(x_j) x_j^i=0,
                         \qquad i=0,1 .
\]
The excluded entries at \(0,x_1,x_2\) are
literal zeros of \(T'\), and unit has zero
\(\mu\). These three terms are not all zero,
since \(\mu_{x_3}\ne0\) and \(T'(x_3)\ne0\).
Let \(H_3=\prod_{j=3}^5(X-x_j)\).
The three-term Vandermonde kernel gives,
after harmless common scaling of \(s\),
\[
                  \mu_{x_j}=\frac1{H_3'(x_j)T'(x_j)}
                             \quad(j=3,4,5).
\]
This also pays the derivative denominators:
the nonzero three-term kernel has every
entry nonzero.

Take \(f=f_2\) in the true comparison.
Its advance read is zero at each of these
last four representatives. If \(\Psi\in P_1\)
is the comparison multiplier in the original
clock, its \(x_4,x_5\) values are
\(-\omega_{x_j}Jf(1-x_j)/\mu_{x_j}\), fixing
it by ordinary affine interpolation.
Therefore the fourth pool is also fixed:
\[
                 \mu_{x_2}=-\omega_{x_2}
                           \frac{J f(1-x_2)}{\Psi(x_2)}.
\]
The denominator must be nonzero because
the primitive and \(\omega_{x_2}\) are
nonzero and the actual row identity holds.
The finite receipt below confirms this in
all fixed chronological assignments as well.

## 4. A fixed two-dimensional model and an exact polynomial in the first bad clock

Each actual \(R_*(C)(P(c)-d)\) is a genuine
grade-four vector supported honestly, with
model \(G_0=R_*P\): it clears the actual
dirty values by the fitted \(d=P\), and
clears both actual bad fibres by \(R_*\).
Its two additional clock marks are true
through grade six. Pairing with \(s,sC\)
gives
\[
      \sum_{\xi\in \{0\}\cup\Xi}
                        \mu_\xi G_0(\xi)\xi^j=0,\quad 0\le j\le3 .
\]
Let \(H_6=X\prod_{j=1}^5(X-x_j)=F/132\).
The exact six-site Vandermonde kernel has
dimension two and consists of
\(\mu_\xi G_0(\xi)=L_*(\xi)/H_6'(\xi)\)
for an affine \(L_*\).
Indeed these barycentric rows already kill
\(P_3\), and the two are independent.
In particular the four entries
\[
          m_j G_0(x_j),\qquad m_j=\mu_{x_j}H_6'(x_j),
                \qquad j=2,3,4,5
\]
interpolate an affine function, with all four
\(m_j\ne0\) fixed by the chronology.
This is two independent linear restrictions on
\(G_0\in P_4\). For reference, take the two
linear forms
\[
 \ell_j(g)=(x_5-x_4)m_jg(x_j)
        -(x_5-x_j)m_4g(x_4)-(x_j-x_4)m_5g(x_5),
                 \quad j=2,3 .
\]
The genuine grade-five input
\(C R_*(C)(P(c)-d)\) clears every strict
predecessor of first honest nonzero \(x_1\).
Hence the third necessary condition is
\(\ell_*(G_0)=J[XG_0](x_1)=0\).
It is independent: the hull
\(H_4=\prod_{j=2}^5(X-x_j)\) kills the first
two restrictions but not \(\ell_*\), by the
fixed omitted-factor degree-four gate.

Thus the possible quartic models are in an
exact two-dimensional space. A fixed basis is
obtained by interpolating degree-three \(p_i\)
with \(p_i(x_j)=x_j^i/m_j\), \(i=0,1,\ j=2,\ldots,5\),
and correcting by \(H_4\) to kill the primitive:
\[
                     G_i=p_i-\frac{\ell_*(p_i)}
                                        {\ell_*(H_4)}H_4 .
\]
They have no common root, by the degree-preserving
Sylvester check below, valid at every fixed
chronological assignment. Thus evaluation at
any prescribed \(a\) is a nonzero linear
functional on the two-dimensional room.
Its kernel selects a unique projective \(G_0\)
whenever \(G_0(a)=0\).

The actual first-bad primitive \(J[XP](a)=0\)
with \(a\ne0\) writes \(P\) in the two-dimensional
basis of its exact moment kernel:
\[
         P=u(X^2-a^2/2)+v(X-2a/3),\qquad (u,v)\ne(0,0).
\]
Define \(U_a=(X-a)(X^2-a^2/2)\),
\(V_a=(X-a)(X-2a/3)\).
Form a \(3\times4\) matrix \(M(a)\) by applying
\((\ell_2,\ell_3,\ell_*)\) to
\((XU_a,XV_a,U_a,V_a)\). The actual nonzero
column \((u,v,-bu,-bv)\) is in its kernel.
Let \(m_i(a)\) now denote the signed maximal
cofactor omitting column \(i\), using indices
\(0,1,2,3\). If its rank is three, this
cofactor column spans the kernel, so
\[
                        E(a)=m_0(a)m_3(a)-m_1(a)m_2(a)=0 .
\]
If the rank is lower, all cofactors vanish,
so this necessary equation still holds.
The two \(U_a\) columns have degree at most
three in \(a\), and the two \(V_a\) columns
degree at most two, so \(\deg E\le15\).
It is not identically zero, as the explicit
split-prime test evaluates \(E(2)\ne0\)
for all 120 chronological assignments.
This is a nonzero-polynomial certificate,
not exclusion of a special numerical
clock \(a=2\) by continuity.

Once an admissible \(a\) is chosen, the
noncommon-root basis selects the projective
\(G_0\), and \(b\ne a\) must be another
root of this nonzero polynomial of degree
at most four. Dividing by \(R_*=(X-a)(X-b)\)
then fixes the projective actual fitting
polynomial \(P\). These are necessary
finite clock shapes, not sufficient
conditions for an RK tableau.

## 5. Exact replay and scope

[replay.py](replay.py) verifies all 120
chronological permutations at split prime 479,
with distinct fixed roots \(64,163,240,317,416\).
The exact products in order are:
\[
 \begin{array}{c|rrrrrrrr}
 \text{quantity}&
 \prod_{j=3}^5 T'(x_j)&\Psi(x_2)& J f_2(1-x_2)&
 \ell_*(H_4)& [X^4]G_0^{\rm basis}&[X^4]G_1&
 \operatorname{Syl}(G_0^{\rm basis},G_1)&E(2)\\ \hline
 \text{product}&322&44&147&12&405&448&97&64 .
 \end{array}
\]
Here \(G_0^{\rm basis}=G_i\) at \(i=0\), not
the unknown model \(R_*P\). The endpoint
quadrature weights are checked as well.
The leading coefficients of **both**
interpolated basis polynomials survive in
every permutation, so the fixed \(8\times8\)
Sylvester check is degree-preserving.
The only other denominator factors are
distinct fixed node differences and the
paid integral denominators through seven.

For any real orientation put the fixed
roots in the splitting field of \(D/132\)
and choose a place above 479. They reduce to
the five distinct listed roots in some order;
the leading \(132\), denominators just checked,
and all fixed node differences are units.
Thus all real fixed operands reduce to a
tested chronological assignment without
singular interpolation. The nonsingular
Sylvester and nonzero \(E(2)\) are exact
characteristic-zero conclusions.
[MaximalNineClockGates.lean](MaximalNineClockGates.lean)
checks the finite arithmetic receipt; the
support, flags, and causality are written.
The finite families have not been fully
evaluated against additional original order
conditions and the real interval remains **19–21**.
