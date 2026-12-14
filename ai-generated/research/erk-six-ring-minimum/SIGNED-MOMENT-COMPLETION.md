# When three appended rows suffice

Fix the seven strict rows \(H\) of an explicit method of ordinary
rooted order six. Can one reach order seven by adding three rows and
replacing the output? Over a field with \(7!\ne0\), the following test
is necessary and sufficient. It uses no unknown incoming rows. For
each solution of the test, the completing matrices form an affine line.
All these completions have exact order seven: the [prefix lower bound](SEQUENTIAL-SUFFIX.md)
rules out order eight with only three appended rows.

Write \(b=\mathbf b^{\mathsf T}\) for the old output padded by zeros
and \(\beta=\widehat{\mathbf b}^{\mathsf T}\) for the replacement. Use
\(A=\begin{pmatrix}H&0\\ S&D\end{pmatrix}\), and define
\begin{equation}
 \mathbf c\coloneqq A\mathbf1,\qquad
 C\coloneqq\operatorname{diag}(\mathbf c),\qquad
 \mathbf g\coloneqq A\mathbf c-\mathbf c^{\odot2}/2 .
\end{equation}
Vector powers and products are entrywise. Initially only the prefix
entries of these columns are known. Use subscript \(s\) for the suffix.

## Signed moments

Choose three pairwise distinct suffix clocks
\((a,d,z)\), possibly repeating prefix labels, and weights \(\beta\)
with all three suffix weights nonzero. Require
\[
 \beta\mathbf c^j=1/(j+1)\quad(0\le j\le6),\qquad
 \beta\operatorname{diag}(\mathbf g)=(\beta-b)L(C).                \tag{Q}
\]
Use the following rule, decided on the prefix.

* If \(\mathbf g,C\mathbf g\) are independent, choose an affine \(L\),
  set \(g_i=L(c_i)\) on the suffix, and put \(\mathbf w=C\mathbf g\).
* Otherwise take \(L=0,\ \mathbf g_s=0\), and let
  \(\mathbf w=A\mathbf g\). Choose its three suffix entries to satisfy
  \[
    \beta C^j\mathbf w=0\quad(0\le j\le3),\qquad
    \beta\mathbf w^2=0.                                          \tag{M}
  \]
  Here the second identity of (Q) just requires \(\beta_i g_i=0\)
  on the prefix.

The second identity in (Q) converts the readout of
\(\mathbf g\odot\mathbf u\) into \((\beta-b)L(C)\mathbf u\).
This leaves only linear and clock-marked reads of \(\mathbf u\).
In particular,
quadrature for the two outputs gives \(\beta C^j\mathbf g=0\) for
\(j\le4\). Applying (Q) again and using old order six gives
\(\beta C^j\mathbf g^2=0\) for \(j\le2\). Thus (M) is automatic in
the first case. No positivity is assumed.

### Why these conditions are necessary

Use the [prefix rank and vanishing combination](SEQUENTIAL-SUFFIX.md#the-same-obstruction-polynomial-for-every-prefix).
The word profiles through grade three already include all rooted
profiles of those grades. Their prefix space \(E_3\) has dimension
six; the two-dimensional zero-model space has basis
\(\mathbf g,\mathbf w\), since the prefix argument proves that
\(\mathbf g,C\mathbf g,H\mathbf g\) span at least two dimensions.
Hence a basis of \(E_3\) is
\[
 \mathbf1,\ \mathbf c,\ \mathbf c^2,\ \mathbf c^3,\ \mathbf g,\ \mathbf w .
                                                                    \tag{P}
\]
Even the word space \(E_4\) fills the prefix: otherwise \(E_3=E_4\)
would be invariant under \(H,C\), and its annihilator
\(\langle\mathbf k^{\mathsf T}\rangle\) would be invariant under right
multiplication by \(H,I-C\). The same triangular argument would put
\(b(I-C)\) in this annihilator, despite \(b(I-C)\mathbf1=1/2\).

The normalized grade-four combination \(\mathbf r\) vanishing on the
prefix has
\[
 \beta_s\mathbf r_s=\beta_s C_s\mathbf r_s=0,\qquad
 \beta_s C_s^2\mathbf r_s=-3/140,\qquad
 \beta_sD^2\mathbf r_s=-3/280 .
\]
If at most two clocks contributed, their monic quadratic would force
the degree-two moment to vanish. Thus all three clocks are distinct
and every \(\beta_i r_i\) on the suffix is nonzero. In particular none
of these clocks is one, since \(\mathbf r\) was built by applying
\(C-I\) to the lifted grade-three probe. The last equality
forces both adjacent edges of \(D\) to be nonzero. Hence
\(\beta_s,\beta_sD,\beta_sD^2\) span the suffix dual: a zero-model
relation through grade four vanishing on the prefix still vanishes on
the full tableau, by applying zero, one and two unary extensions.

Now \(\beta(\mathbf g\odot\mathbf r)=0\). On the suffix the kernel of
the row with entries \(\beta_i r_i\) is spanned by
\(\mathbf1,\mathbf c_s\), so \(g_i=L(c_i)\) there. In the dependent
case \(C\mathbf g=\lambda\mathbf g\) persists, forcing \(L\) to vanish
at two distinct clocks and hence identically. For every through-grade-four
profile \(\mathbf u\) with polynomial model \(U\), both
\(\beta L(C)\mathbf u\) and \(bL(C)\mathbf u\) equal \(\int_0^1 LU\),
while \(\beta(\mathbf g\odot\mathbf u)=0\). Thus the row difference in
(Q) vanishes on the suffix and annihilates \(E_4\) on the prefix.
The other conditions are ordinary order moments.

### Recover the rows by linear algebra

Put \(J U(X)=\int_0^X U(t)\,dt\) and \(\ell U=\int_0^1 U(t)\,dt\).
Define
\begin{equation}
 B(X)\coloneqq (z-X)\bigl(z+(X-d)/2\bigr),\qquad
 B_0(X)\coloneqq (1-X^2)/2.
\end{equation}
We will impose two row identities:
\[
 \beta A=\beta(zI-C)+(1-z)b,\qquad
 \beta CA=\beta B(C)+b(B_0-B)(C).                               \tag{A}
\]
In fact they are forced. For a completion the differences annihilate
all profiles through grades five and four, respectively, by
\(\ell JU=\ell((1-X)U)\), \(\ell(XJU)=\ell(B_0U)\) and
\(\deg(B_0-B)\le1\). On the suffix the first difference vanishes
in the last coordinate by strictness, then in the other two by testing
\(\mathbf r,C\mathbf r\). The second vanishes in the last two by
strictness and \(B(d)=z(z-d)\) using the first identity, then in the
first by testing \(\mathbf r\). The full prefix span finishes both.

Conversely, given the signed moments:

1. Solve (A) on the suffix for strict \(D\). Its first column uses
   the two independent weighted rows at \(d,z\); the second uses the
   first identity, with the other consistent by \(B(d)=z(z-d)\).
2. Express \(A\mathbf c^2-\mathbf c^3/3\) and \(A\mathbf g\) in the
   prefix basis \(\mathbf g,\mathbf w\) of zero-model cubics and use
   the same coefficients on the suffix. Define
   \begin{equation}
    \mathbf f\coloneqq A\mathbf c^3-\mathbf c^4/4,\qquad
    \mathbf v\coloneqq A\mathbf w.
   \end{equation}
   Determine their suffix entries by the invertible systems
   \[
     \beta C^j\mathbf f=\beta C^j\mathbf v=0\qquad(0\le j\le2).
   \]
   These assignments prescribe \(A\) on (P).
3. Choose one of \(\mathbf c^4,C\mathbf w,\mathbf f,\mathbf v\)
   completing (P) on the prefix. Such a probe exists by
   \(E_4=E_3+CE_3+HE_3\) for the word profiles. Its full values are now known. Call it
   \(\mathbf u\), with model \(U=X^4\) for the first choice and
   \(U=0\) otherwise. Prescribe the three suffix entries of
   \(A\mathbf u\) by
   \(\beta C^j A\mathbf u=\ell(X^j JU)\) for \(j=0,1\).
   These two independent equations leave one free parameter.
4. On each probe subtract the known contribution of \(D\) and solve
   for \(S\) against the seven invertible prefix columns. The prescribed
   reads realize the columns in increasing grade. They also prove
   (A): on each probe the two sides agree by the assigned moments and
   the two integral identities above, and the suffix coordinates were
   matched in step 1.

Every choice above except the free parameter is forced for fixed
moment data and a fixed seventh probe, by the grade-four relation
argument and the order moments. Distinct parameter values give
different \(A\mathbf u\), hence different matrices.

### Why the signed moments give full rooted order

Apply the [shared defect filtration](../../lean/RKCert/ReviewedNative/DefectFiltrationOrder.lean)
at scale one. Use \(F_0=F_1=0\), \(F_2=\langle\mathbf g\rangle\),
\(F_3=\langle\mathbf g,\mathbf w\rangle\), and
\[
 F_n=\bigcap_{0\le j\le6-n}\ker(\beta C^j)
       \ \cap\!\!\bigcap_{0\le j\le5-n}\ker(bC^j)
       \qquad(4\le n\le6),
\]
with an empty intersection imposing no condition. The second family
of kernels is exactly what the old-output corrections in (A) need.

* **Silence and transport.** All spaces are killed by \(\beta\).
  Both \(C,A\) send \(F_2\) into \(F_3\), and \(F_3\) into \(F_4\)
  by the assigned moments and old order six. For higher grades clock
  transport is immediate. Matrix transport follows from (A) and
  \(bA=b(I-C)\) from the prefix proof.
* **Primitives.** \(A\mathbf c^{j-1}-\mathbf c^j/j\) belongs to \(F_j\)
  by construction for \(1\le j\le4\). For \(j=5,6\), apply (A)
  and quadrature to the required new moments. All old moments
  used there have degree at most five.
* **Products.** \(\mathbf g^2\in F_4\) by (Q) and old order six.
  Likewise \(\mathbf g\odot F_3\subseteq F_5\): (Q) gives the two
  new moments and old order six gives the old one. Equation (Q)
  gives \(\mathbf g\odot F_4\subseteq F_6\) directly. For
  \(F_3\odot F_3\subseteq F_6\) only \(\beta\mathbf w^2=0\) remains.

These are the clock, advance, primitive, product and silence hypotheses
of `RKResearch.Certified.Graded.DefectFiltration` (Lean import
`RKCert.ReviewedNative.DefectFiltrationOrder`). Its `scaled_tree_moments`
theorem and (Q) give every rooted condition through order seven.
This application is a written proof, not a new Lean certificate.

## One unit test for the endpoint-duplicate prefix

For the [literal prefix](README.md), take suffix clocks \((a,d,z)\)
with two fresh labels \(a,z\) and \(d\in\{0,1/3,1/2,2/3\}\).
In any nonzero commutative unital ring with \(7!\) invertible, assume
the seven distinct labels have pairwise unit differences. Set
\[
 A_4=X(X-1/3)(X-1/2)(X-2/3),\quad Q=(X-a)(X-z),\quad
 N=(X-d)Q .
\]
An order-seven completion exists **if and only if**
\[
 \Psi=-791+\frac{25/(1-d)-1/(1-d)^2}{Q(1)}
            +\frac{9A_4'(d)}{(1-d)Q(d)}
 \quad\text{is a unit}.                                         \tag{U}
\]
For the [explicit continuation](SEQUENTIAL-SUFFIX.md#ten-stages-attain-the-order-seven-bound-for-the-literal-prefix)
\((1/4,1/2,5/6)\), the value is \(-420\), a unit in
\(\mathbb Z[1/7!]\). Replacing \(5/6\) by \(3/4\) gives
\(-1625/3\), requiring \(13\) to be invertible as well.

**Eliminate the moments over a field.** The dependent case applies:
\(\mathbf y=-18\mathbf g=\mathbf e_2,\ \beta_2=0\). Use
\(\mathbf x=A\mathbf y\) in (M), a unit rescaling of \(\mathbf w\).
The old degree-six moment error is
\(\rho=b\mathbf c^6-1/7=1/1512\). With \(V=(X-1)A_4Q\), interpolation
changes the pooled weight at each label \(t\) by \(-\rho/V'(t)\):
this correction vanishes on degrees below six and subtracts \(\rho\)
on \(X^6\). In particular it gives the full fresh weights
\(\beta_t\), \(t=a,z\).

Put \(K=-9X(5X^2-5X+1)\) and \(\mathbf m=\mathbf x-K(\mathbf c)\).
On the prefix except row two, \(\mathbf m=90\mathbf e_7\).
Since \(\ell K=-3/4\) and the first three moments of \((1-X)K\)
are \(0,0,M\) with \(M=-3/140\), successive differences of the four
linear moments in (M) give
\[
 \beta_i m_i=T(c_i),\quad T(t)=\frac{M}{(t-1)N'(t)}
   \quad(i=8,9,10),\qquad
 90\beta_7=3/4+M/N(1).
\]
Indeed the three suffix values \((c_i-1)\beta_i m_i\) must have
moments \(0,0,M\); the constant moment fixes \(\beta_7\).

The square test is \(\beta\mathbf m^2=\ell(K^2)=81/14\), since
\(\beta(\mathbf x\odot K(\mathbf c))=0\). It fixes the split at \(d\):
\[
 \frac{T(d)^2}{\beta_9}
   =\frac{81}{14}-8100\beta_7-\sum_{t=a,z}\frac{T(t)^2}{\beta_t}
   =\frac{27}{350}\Psi .
\]
For the last equality, substitute the fresh weights and use
\[
 \sum_{t=a,z}\frac{T(t)^2}{\beta_t}
  =-\frac{M^2}{\rho}\left(
      1-\frac{A_4(1)}{(1-d)^2Q(1)}
         +\frac{A_4'(d)}{(1-d)Q(d)}\right).
\]
This is partial fraction division of
\((A_4(X)/(X-d))/((X-1)(X-d))\), summed at \(a,z\) with weights
\(1/Q'(t)\). Its polynomial part is monic linear, and the weighted
sum of \(1/(t-s)\) is \(-1/Q(s)\). Thus
\[
           168(1-d)^2Q(d)^2\,\Psi\,\beta_9=1 .
\]

**Transfer to rings.** Necessity follows by reduction modulo every
maximal ideal: (U) cannot vanish in any residue field. Conversely, if
\(\Psi\) is a unit, all three suffix weights above are units. Subtract
the known splits from the pooled weights and set
\(x_i=K(c_i)+T(c_i)/\beta_i\) on the suffix. All formulas use only
unit divisors. For reconstruction use the prefix probes
\(\mathbf1,\mathbf c,\ldots,\mathbf c^4,\mathbf y,\mathbf x\):
the five-label Vandermonde is invertible and the two repeated labels
have separating pivots \(1,90\). The identity
\(A\mathbf c^2-\mathbf c^3/3=-\mathbf x/27-\mathbf y/81\)
holds on the prefix. The remaining solves use only suffix weights
and clock gaps as pivots. Thus the same reconstruction and filtration
work over the ring itself, without lifting a solution from its residue
fields.
