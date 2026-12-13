# The all-proper three-clean zero-pool double is impossible

**Exact scope.** A real original ordinary width-twenty DIRK14 tableau
with rank tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic and an active zero-\(\xi\)-pool
double cannot have three ordinary weighted exterior cleans all at
proper (nonzero) clocks. The key is that two original commutator
reads force the first proper clean to be explicit. Its other reads
then give the two already incompatible scalar norm operands, with
a different actual omitted pair. No physical weighted-origin
hypothesis or forward chronology is imported into the norm.

## 1. Literal first row and the polynomial factor

The [three-clean chronology, §§1–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md)
pays the actual pure axis \(e_s\in F_3\),
\(F_4=\mathbb R e_s+\mathbb R v\), \(F_5=\mathbb R e_s+v\mathcal P_1(c)\),
\(F_6=\mathbb R e_s+w\mathcal P_3(c)\) and
\(F_7=\mathbb R e_s+w\mathcal P_4(c)\).
At each off-pole singleton in \(R\), \(v=P(c)\);
at both pole raws \(v=0\); at all three exterior cleans
\(v=w=0\). There are no other exterior raws except \(s\).
With all cleans proper, the prior chronology leaves
\(\Lambda\ne0\) and \(i<a<j\), where \(a\) is the first
physical clean, \(i,j\) are the pole raws, and \(\rho=c_i=c_j\)
is nonzero and distinct from every clean label.
Write \(u,t\) for the other two actual clean clocks, both
physically after \(a\).

The literal first clock is zero for an actual reason:
the [common hidden-cubic rank-zero ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds)
gives original \(C(2)\), hence
\(c_1=A_{11}\) and \(A_{11}c_1=c_1^2/2\) force \(c_1=A_{11}=0\).
Every positive-grade rooted stage column is zero on row one,
since its root contains a factor read by the zero first row
of \(A\); its scalar model is zero there as well. The
grade-zero constant has zero discrepancy. Thus every pure
error column is zero there and in particular \(v_1=0\).
The nonzero \(e_s\in F_3\) cannot be the first axis, and none
of the three proper cleans is at zero, so row one is in
\(R\). It is off the pole, since \(\rho\ne0\). Consequently
\(P(0)=v_1=0\).

The actual all-proper nominal identity is
\[
     (X-a)(X-u)(X-t)(X-\rho)P(X)\ \propto\
                  X W_\Lambda(X),\qquad W_\Lambda=H-\Lambda L_7,\quad
       H=(L_6+L_7)/X .
\]
It forces \(\deg P=4\) as \(\Lambda\ne0\), and we may make
\(P\) monic by the common nonzero scaling of \(v,w,P\).
Thus \(P=XQ_3\) with \(Q_3\) monic cubic.
After cancelling \(X\), the four proper labels and the
three roots of \(Q_3\) constitute the degree-seven nominal
hull. This hull is simple: \(W_\Lambda\) is orthogonal to
\(\mathcal P_5\) for positive weight \(X\) on \((0,1)\),
by the shifted Legendre formulas for \(XH=L_6+L_7\).
It has at least six interior sign-changing roots, which
in degree seven leaves no room for a repeated root.
In particular \(P(a)P(\rho)\ne0\) since \(a,\rho\) are
nonzero nominal labels not in \(Q_3\).
No claim that the root at zero of \(P\) is simple is needed.

## 2. Two commutator reads make the actual clean explicit

Define the original grade-at-most-four input
\[
             M=P(c)-v-\bigl(P(c_s)-v_s\bigr)e_s .
\]
It has scalar model \(P\) because \(v,e_s\) are pure.
The true grade-at-most-five and grade-at-most-six fields
\(CM,C^2M\) have models \(XP,X^2P\).
On the entire physical prefix through \(a\), \(M\) is
supported only at \(i,a\): its true \(s\) entry is cleared,
it vanishes on every off-pole \(R\) raw including row
one, and \(j,u,t\) are strictly later. Its values at
\(i,a\) are \(P(\rho),P(a)\).

Consider the original lower triangular operator
\(K=CA-AC-A^2\). Its action on a scalar model \(g\)
is zero because \(XJg-J(Xg)-J^2g=0\) for \(Jg(X)=\int_0^Xg\).
Thus \(KM\in F_6\) and \(K(CM)\in F_7\), both
vanishing at the actual clean \(a\).
Their true reads on the two-point support are
\[
 \begin{split}
 P(\rho)K_{a,i}+P(a)K_{a,a}&=0,\\
 \rho P(\rho)K_{a,i}+aP(a)K_{a,a}&=0 .
 \end{split}
\]
The determinant is \((a-\rho)P(\rho)P(a)\ne0\).
In particular \(K_{a,a}=0\); it equals \(-A_{aa}^2\)
by lower triangularity, so \(A_{aa}=0\).
This argument does not assume a nonzero tap into \(a\)
or divide by any ordinary output weight.

The three advances of \(M,CM,C^2M\) are of grades at
most five, six and seven; their errors vanish at \(a\)
in the original \(F_5,F_6,F_7\).
Since the actual diagonal is now zero their only
possible contributing input is \(i\), giving
\[
                    J(X^mP)(a)=A_{a,i}\rho^m P(\rho),
                          \qquad m=0,1,2 .
\]
Subtracting successive \(\rho\)-multiples yields the two
exact scalar equations
\[
                 J((X-\rho)P)(a)
                      =J(X(X-\rho)P)(a)=0 .
\tag{1}
\]

## 3. Exact scalar role transfer

The monic quartic \(P^\dagger=(X-\rho)Q_3\) is complementary
to the **actual omitted pair \(\{u,t\}\)** among the six
indexed roots of the monic \(W_\Lambda/(X-a)\).
Indeed the cancelled nominal identity gives, up to its
nonzero scalar,
\[
                       W_\Lambda/(X-a)
                                  \ \propto\ (X-u)(X-t)P^\dagger .
\]
At the actual proper clean \(a\), \(H(a)=\Lambda L_7(a)\ne0\):
\(\Lambda\ne0\) and a common zero of \(H,L_7\) at \(a\ne0\)
would make consecutive \(L_6,L_7\) vanish together.

The [norm definition, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-two-mask-norm-design/README.md#2-the-symmetric-products)
uses precisely this monic sextic at \(Z=a\) and **all
fifteen unordered indexed pairs** of its six roots.
For a complementary quartic \(\pi=\sum_{j=0}^4 g_j X^j\),
the normalized scalar role factors for \(m=1,2\) are
\(\sum_j g_j a^j/(m+j+1)\), i.e. \(J(X^m\pi)(a)/a^{m+1}\).
No chronology or scalar-model source enters this product
definition. Equation (1), with \((X-\rho)P=XP^\dagger\),
therefore makes the two norm polynomials vanish at \(a\),
because each contains the actual role \(\{u,t\}\) as a factor.
The [published coprimality consequence](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-nonzero-last-proper-complete/README.md)
from the full-degree exact p131 receipt forbids a common
characteristic-zero zero. We import **only** that numerical
polynomial consequence after paying the new actual reads;
neither the weighted literal origin nor an early-before-pole
clean assumption from its original physical use is needed.
This proves the all-proper exclusion without replay.

**Three-clean corollary.** The same gated facts say any
exterior clean of clock zero is literally first and the
clean clocks are distinct. Thus three ordinary weighted
exterior cleans either are all proper or include the literal
weighted origin. The latter allocation is
[already excluded](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-literal-origin-complete/README.md).
Consequently this exact width-twenty rank/pool chart has
no three-clean zero-pool double. Two-clean allocations,
live-pool triples and unrestricted DIRK14 remain separate.
