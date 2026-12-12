# Three proper prefix labels cannot precede an actual first reflected zero

**Scoped theorem.** Let an original real ordinary lower triangular
twenty-stage Runge–Kutta method have order fourteen and true ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20).
\]
Grade is rooted size minus one, \(M_i=\operatorname{Ann}E_{13-i}\), and
\(U\) is the maximal clock-invariant subspace of \(M_4\). Suppose
\(\dim U=3\) and every reflected clock in the support of \(U\) is
proper, meaning nonzero in the reflected coordinate \(Y=I-C\).
Use the actual reflected chronology (reverse the two indices of the
transpose of \(A\)). Let \(i_a,i_b\) be the first two witnesses of
distinct proper retained scalar labels \(a,b\) in the causal
\(U\)-quotient.

An original first **nonzero-weight** reflected-zero row \(o<i_b\)
is impossible whenever the set
\[
 T=\{\text{reflected clocks in the support of }U\}
         \ \cup\ \{a:\ i_a<o\}
\]
has at most three labels. Thus if \(U\) uses at most two proper
clocks there is no actual weighted reflected zero strictly before
\(i_b\), with no hypothesis on the \(M_3\)-quotient or its extra
pivot. With three proper core clocks the result also applies after
\(i_a\) if \(a\) is a core clock. It does not address the four-label
prefix, a zero-core component, or placements after \(i_b\).
The row \(i_b\) itself is proper by definition.

## 1. Earn the true pure column before applying the numerical sensor

Write \(N,Y,v\) for the original reflected operator, clock and weights.
From the [buried-weight bands](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md),
\[
 M_3\subset U,\qquad
 M_{4+d}=U+\xi\mathcal P_d(Y)\quad(0\le d\le2),\qquad
 D_i=N(Y^{i-1}v)-Y^iv/i\in M_i,\quad D_1=0.
\]
All retained head-live rows strictly before \(i_b\) have nonzero
scalar entry at \(a\). Here \(h=\pi_U\xi\), where \(\pi_U\) is the
causal pivot projection and \(E_U\) its zero reinsertion.
Replace \(\xi\) by \(E_U h\): their difference is \(Q_U\xi\in U\),
and multiplying that difference by any power of \(Y\) stays in \(U\).
Thus all three original bands are unchanged, even though this
representative has zero coordinates at **every** deleted pivot.
On the entire raw prefix through \(o\) it is consequently supported
only at the \(a\)-clock if \(i_a<o\), and is zero if \(o<i_a\).
This support statement is for the chosen original vector, not an
assumption of triangularity following numerical pooling.

An original reflected-zero coordinate is untouched by the quotient
because \(U\) is supported only on proper clocks. Thus \(o\) is
genuinely retained, weighted and head-dead. All covectors in \(M_6\) vanish on the actual axis \(e_o\), so \(e_o\in E_7\). Before \(o\) the only nonzero raw
weights have labels in \(T\): any missing proper label outside
the core would survive as a retained proper scalar witness, and
the first weighted reflected zero is \(o\) itself.

Let \(S_\tau\) be the sum of the original weighted inputs
\(N_{oi}v_i\) from strictly earlier rows \(i\) with \(Y_i=\tau\).
At \(o\), \(D_2,\ldots,D_{|T|+1}\) all vanish because
\(M_{|T|+1}\subset M_4\) and \(e_o\) is head-dead and off \(U\).
Hence the equations \(\sum_{\tau\in T}\tau^jS_\tau=0\) for
\(j=1,\ldots,|T|\) give \(S_\tau=0\) for every \(\tau\): a
Vandermonde times the nonzero \(\tau\)'s. There is no prior
ordinary-weighted reflected zero, so \(D_1(o)=0\) and \(v_o\ne0\)
give the literal \(A_{oo}=0\).

Return to forward indexing when referring to columns and earlier
or later forward rows. The column \(w_o=Ae_o\) has all ordinary
clock moments zero, since the above raw weighted sums vanish and its
diagonal is zero. In fact \(C^k w_o\in E_7\) for every \(k\ge0\).
Indeed \(C^k U\subset U\), and through the original reflected prefix
\(C^k R(Y)\xi\) for \(\deg R\le2\) agrees with the constant multiple
\((1-a)^kR(a)\xi\) (or is zero when \(a\) has not debuted).
Advancing those inputs by \(N\) at \(o\) gives zero, since
\(NU+N\xi\subset M_5\), which kills \(e_o\).
Causality thus gives \((NC^k M_6)_o=0\), precisely the asserted
\(E_7\) membership. There is no use of any rank assumption on
\(U\) at its individual proper clocks.

The [true forward low-rank facts, §1](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags)
for this shared \(e_6,e_7\) ingress give the literal initial forward
zero row, \(C(2)\), the direct split \(E_7=\mathcal P_7(c)\oplus F_7\),
\(F_7=F_6+CF_6\), and the clock exit from \(F_7\) with kernel \(F_6\).
For an \(E_7\) vector zero at the literal initial row, its scalar
model is anchored there, so it is \(xQ(x)\) with \(\deg Q\le6\).
If that vector has zero ordinary clock moments through degree six,
the true order conditions give \(\int_0^1 x Q^2=0\), by combining
those moments with \(Q\). Thus the scalar model is zero, and the
vector lies in \(F_7\). This applies to each \(C^k w_o\), since
\(A_{oo}=0\) and \(w_o\) is supported strictly after \(o\) in forward
order. Their clock span is invariant in \(F_7\), hence in \(F_6\).
In particular \(w_o\in F_6\).

Every later forward raw \(i\) with reflected clock outside \(T\) is
also ordinary-unweighted and has zero original head, by the raw
prefix just proved. Since \(U_i=0\), its physical axis \(e_i\)
lies in \(E_7\). It is not the literal initial forward row, so its
scalar model is anchored. The same moment test (now
\(b^{\mathsf T} C^k e_i=0\)) proves it pure; its invariant singleton
axis lies in \(F_6\). This argument uses raw scalar and head values,
not absence from an aggregate numerical pool or independence of
the local lines.

## 2. Exactly which scalar identity the three-label sensor needs

At \(o\), all of \(F_6\) vanishes by pairing \(e_o\in E_7\) with
the grade-six pure vectors in the actual order-fourteen weights
and using \(b_o\ne0\). So does \(F_7=F_6+CF_6\).
As in the [three-clock sensor](../dirk14-width-twenty-low-nineteen-fourth-double-three-proper-core-early-zero/README.md),
the scalar model of \(e_o\) is \(G=xL_7'/56\), with \(L_7\)
the shifted seventh Legendre polynomial normalized by \(L_7(1)=1\).
For clarity, the anchor gives \(G(0)=0\) and \(F_7(o)=0\)
gives \(G(1)=1\). The \(E_7\) scalar moment identities against
\((1-x)\mathcal P_5\) make \(G/x\) orthogonal to
\(\mathcal P_5\) for weight \(x(1-x)\). Integration by parts against
the ordinary shifted Legendre orthogonality also gives this
for \(L_7'\), and \(L_7'(1)=56\). This computation is independent
of the positions and weights within the core fibres.

Let \(u_1,\ldots,u_d\) be the forward clocks \(1-\tau\) for
\(\tau\in T\), and set \(\Omega(x)=\prod_{j=1}^d(x-u_j)\).
They are distinct and none equals one. For \(f\in E_5\)
zero strictly before \(o\) in **forward** order, take its true
scalar model \(P\) of degree at most five. Then
\(\Omega(C)f\in E_{5+d}\subset E_8\). Clearing its later
off-\(T\) coordinates by the original \(F_6\) axes leaves
\(\Omega(1) f_o e_o\).

The numerical \(E_8\) remainder used in that step is exactly the
one in the [three-clock proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-three-proper-core-early-zero/README.md#2-the-full-e8-remainder-and-the-one-unresolved-scalar-determinant).
Here is its interface, which does not require three distinct
core fibres. The original single-exit forward bands have the form
\(F_6=Z+w\mathcal P_{4-z}\), \(F_7=Z+w\mathcal P_{5-z}\),
with \(Z\) invariant of dimension \(z\) and at least \(7-z\)
effective forward head labels. Since \(CF_5\subset F_6\),
polynomial uniqueness on those labels gives the backward cap
\(F_5\subset Z+w\mathcal P_{3-z}\).
The genuine reverse bands and at least four reverse head labels
give \(\{m\in M_6:Ym\in M_6\}=M_5\); hence
\(E_8=E_7+CE_7\). Put \(W=Z+w\mathcal P_{6-z}\).
The representation \(e_o=G(c)+f_o^{\rm pure}\) shows
\((C-I)G(c)\in W\). Its degree-eight leading coefficient
is nonzero. It reduces all of \(C\mathcal P_7(c)\) modulo \(W\)
to degree seven, and the exact numerical rank \(e_8=15\) gives
\(E_8=\mathcal P_7(c)\oplus W\) (upper dimensions \(8+7=15\)).
The dimension argument uses the just-earned weighted \(E_7\) mark;
neither it nor the clock-exit steps use the proper-clock count of
\(\Omega\).

The backward cap puts \(\Omega(C) F_5\) in \(W\), since \(d\le3\);
the clearing axes and \(f_o^{\rm pure}\) also belong to \(W\).
Thus polynomial division by \((x-1)G\) and the direct numerical
\(E_8\) split give
\[
             \Omega P=G\,\ell,\qquad
             \ell(1)=\Omega(1)f_o,\qquad \deg\ell\le d-2
\tag{1}
\]
if \(f_o\ne0\). The last bound follows from the actual degrees
\(\deg G=7\), \(\deg(\Omega P)\le5+d\); here
\(\ell(1)\ne0\). The original row has \(A_{oo}=0\) and
the tested inputs vanish strictly before it, so \(Af\) and
\(ACf\) are zero there. Their true scalar primitive models
and the vanishing of \(F_6,F_7\) at \(o\) give
\[
                         \int_0^1 P=\int_0^1 xP=0 .
\tag{2}
\]
No mark of grade eight is used in these two physical reads.

For \(d=1\), (1) is already impossible. For \(d=2\), \(\ell\)
is a nonzero constant, so both \(u_1,u_2\) are roots of \(G\).
Equation (2) would give zero for \(\int (x-u_1)P\), contradicting
the [nonzero contact \(\int G/(x-u_2)\)](../dirk14-width-twenty-low-nineteen-fourth-double-nonterminal-separated-clock-fifth-three-complete/README.md#3-a-nonzero-fixed-integral-and-the-actual-grade-five-sensor).
For \(d=3\), two labels missing from the roots of \(G\) would
give two distinct roots of \(\ell\). If exactly one misses,
its factor cancels from (1) and the same two-root contact
argument applies. If all three are roots of \(G\), put
\(W_0=G/\Omega\); then (2) for \(P=W_0\ell\) forces
\(\ell=0\) by exactly the
[already verified 35-role determinant](../dirk14-width-twenty-low-nineteen-fourth-double-three-proper-core-early-zero/README.md#3-exact-characteristic-zero-transfer-and-fixed-replay).
It applies to every unordered triple of distinct roots of \(G\),
including a possible forward zero. It does not distinguish
core from non-core labels. Thus \(f_o\ne0\) is impossible.

## 3. Apply the actual, order-preserving terminal-one conversion

The proved vanishing on the earlier-evaluation kernel means that
the true \(E_5\) evaluation at \(o\) is in the span of strictly
earlier **forward** evaluations. Choose its relation \(z\) supported
at or before \(o\), with \(z_o=1\) and \(z^{\mathsf T}E_5=0\).
The update
\[
                         A'=A-w_o z^{\mathsf T}
\]
is lower triangular: the column \(w_o\) is strictly after \(o\).
It keeps the clocks and kills the entire actual \(o\)-column.
The [pure grade-lowering covariance](../dirk14-width-twenty-low-nineteen-fourth-double-nonterminal-same-clock-fifth-three-complete/README.md#3-a-grade-five-row-relation-and-a-grade-six-pure-perturbation)
applies as written: \(w_o\in F_6\) and \(z\) kills \(E_5\),
so rooted vectors through grade six do not change. At grade
\(7\le j\le13\) their differences lie in the original \(F_{j-1}\);
a unary advance adds only a multiple of \(w_o\), while a product
can have at most one changed positive factor (two cost grade
fourteen). This keeps all rooted outputs and, by triangular
induction on grade, keeps the true \(E_j,F_j\) spans. In particular
it keeps \(U\), the two relevant possible fifth pure ranks, and the
true \(e_o\in E_7\) mark.

Move the actual zero-column row to literal forward terminal;
nothing reads that column, so the move preserves lower
triangularity and full rooted order. The true \(c_s=1\),
\(e_s\in E_7\) marked chart is excluded at
[fifth rank three](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-three-complete/README.md)
and at
[fifth rank four](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-four-complete/README.md).
This proves the stated original-prefix exclusion. The existing
determinant is reused without new arithmetic or Lean execution.
