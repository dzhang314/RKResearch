# The dense single-clock noncore marker must share a fixed root

**Theorem.** In the remaining dense
\(\delta=0,\ \zeta\ne0\) noncore single-clock
two-escape chart of real ordinary nineteen-stage
ERK12, its nonzero marker \(Q\) cannot be
coprime to \(F=XD_5\).

In particular the nonzero constant marker
and every unshared affine marker are impossible
for both \(Bd=0\) and \(Bd\ne0\).
Together with the completed complementary dirty
case, this leaves only dense single-clock
noncore quadratics with a genuine nonconstant
marker sharing one fixed root. The unrestricted
real ERK12 interval remains **19--20**.
This is a written exact rank and Vandermonde
proof, not a native Lean certificate.

## Proof

Use the [dense dirty head theorem](../erk12-nineteen-aligned-five-seven-two-escape-dense-dirty-head-polynomial/README.md).
The actual polynomial identity and row coupling are
\[
 \begin{gathered}
 F=P R_4+Q S_5,\qquad
 F(c)-e_{19}=dR_4(c)+wQ(c),\\
 d\odot w=dS_5(c),\qquad
 Bd=\lambda h,\qquad
 g\odot d=\gamma h+gP(c)+\zeta Bw,\quad\zeta\ne0 .
 \end{gathered}
\]
Here \(P_j=\mathbb R[X]_{\le j}\),
\(P\in P_2,\ P(0)\ne0\), and each dirty
has the nonzero fitted value \(P(c_i)\).
The ordinary head has nonzero scalar pools,
and the sum of all dirty \(Bw\)-reads in
each numerical pool is zero by that theorem.

Suppose now \(\gcd(Q,F)=1\).
We first establish the exact polynomial
span
\[
                 QP_4+R_4P_1=P_5.                           \tag{1}
\]
If \(Q\) is nonzero constant, the identity
\(F=PR_4+QS_5\), of degree six, forces
\(\deg P=2,\ \deg R_4=4\), because \(QS_5\)
has degree at most five. The span contains
\(P_4\) and a nonzero degree-five polynomial
\(X R_4\), proving (1).
If \(Q\) is nonconstant affine, let \(\eta\)
be its unique root. The identity gives
\(P(\eta)R_4(\eta)=F(\eta)\ne0\).
Thus \(R_4\) is outside the codimension-one
space \(QP_4\) in \(P_5\), proving (1) also
in this case.
No division by the true coefficients of
an unknown RK row is involved.

Set \(z_P=P(c)-d,\ z_S=S_5(c)-w\).
These numerical columns are genuinely of
grades at most two and five, respectively.
They vanish at every actual dirty:
\(d=P(c)\) by the uniform fit and
\(w=S_5(c)\) by the dense dirty head theorem.

For any \(H\in P_5\), choose
\(U\in P_4,V\in P_1\) with
\(H=QU-R_4V\), possible by (1).
Then \(z_P U(c)+z_S V(c)\in E_6\).
Subtract its literal terminal read times
\(e_{19}\) to obtain \(u_H\in E_6\);
the terminal axis itself is genuinely in
\(E_6\) by the actual terminal marker.
The new column still vanishes at every
dirty and now at literal terminal.
At a clean nonterminal site the marker is
\(F(c_i)=w_i Q(c_i)\).
Such a site cannot be a root of \(Q\),
since it would also be a root of \(F\).
Consequently the exact read is
\[
 (u_H)_i
 =P(c_i)U(c_i)+(S_5(c_i)-w_i)V(c_i)
 =\frac{P(c_i)}{Q(c_i)} H(c_i).                                \tag{2}
\]
The last identity uses \(F=PR_4+QS_5\).
The divisions occur only on nonterminal
clean sites with certified nonzero \(Q(c_i)\).

Since clock marking is genuine,
\(C^j u_H\in E_{6+j}\) for \(0\le j\le2\).
The actual \(g=hA\) annihilates \(E_8\).
Thus (2) gives
\[
       \sum_{i\text{ clean},\,i\ne19}
          g_i\,\frac{P(c_i)}{Q(c_i)}c_i^j=0,
                         \qquad 0\le j\le7 .                 \tag{3}
\]
Indeed monomial \(H=X^j\) suffices through
degree five and marking \(H=X^5\) gives
degrees six and seven.

At every clean, the actual coupling says
\(g_iP(c_i)+\zeta b_iw_i+\gamma h_i=0\).
The \(h\)-part of (3) is exactly zero:
if \(\lambda=0\), then \(h\odot d=0\)
and all its entries are clean at its
single nonterminal clock, whose pooled
\(h\)-weight is zero; if \(\lambda\ne0\), its
nonzero entries are dirty so no \(h\)-read
occurs in (3) at all.
Therefore, using \(\zeta\ne0\), (3) states
\[
      \sum_{i\text{ clean},\,i\ne19}
                 \frac{b_iw_i}{Q(c_i)}c_i^j=0,
                         \qquad 0\le j\le7 .                 \tag{4}
\]
The numerical pools of these weights are
nonzero: each nonzero pooled ordinary head
comes entirely from its clean sites, and
division of that pool by its common
nonzero \(Q(c_i)\) preserves the nonzero
value. No division by \(Q\) at any dirty
site is made, even if it has the clock
\(\eta\). Equation (4) and Vandermonde
now require **at least nine distinct
nonzero clean-head pools**.

This is incompatible with the actual
physical inventory in either orientation,
as follows.

* If \(\lambda\ne0\), the dense raw support
  has seven distinct off-\(h\)-clock dirty
  physical positions by the
  [dirty-complement census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-dirty-complement/README.md).
  At least two further dirty physical
  peers are \(h\)-active, because \(h\ne0\)
  yet \(h\mathbf1=0\) and \(Bd=\lambda h\).
  Thus at most ten physical sites are
  clean. Literal origin and terminal
  are both clean with \(w=0\) by their
  genuine pure reads. At most eight
  physical sites can contribute nonzero
  clean-head pools, contradicting (4).

* If \(\lambda=0\), the dense support is
  exactly eight dirty physical sites,
  leaving eleven clean. Excluding literal
  origin and terminal leaves nine
  potentially contributing sites.
  But at least two \(h\)-active physical
  positions are clean, from \(h\odot d=0\)
  and its nonzero zero-pooled single-clock
  support. If neither is literal origin,
  they occupy two of the nine potential
  positions at the same numerical clock.
  Therefore there can be at most eight
  distinct nonzero clean-head pools.
  If one is literal origin, every other
  such peer is a clean nonterminal at
  clock zero; since \(F(0)=0\) and
  \(Q(0)\ne0\) under the current coprimality
  assumption, the marker forces \(w=0\)
  there. This again leaves at most eight.
  Literal terminal cannot be \(h\)-active
  because its reflected clock is zero.

Both contradict (4). Hence the nonzero
marker must be nonconstant affine and
share a root of \(F\), either the origin
or an interior root of \(D_5\).
Notice that no assumption about the sign
of ordinary weights or the occupancy of
the marker root was used.

This result uses only the exact preceding
pure and weighted row identities and
elementary polynomial linear algebra.
No numerical root search, modular sampling
or new unrestricted endpoint is asserted.
