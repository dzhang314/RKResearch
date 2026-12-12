# Three simultaneous marks are impossible on the contained zero line

**Scoped theorem.** Let a real ordinary lower triangular twenty-stage
Runge–Kutta tableau have order fourteen and the true ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
        =(12,14,15,16,18,19,20),\qquad f_5=3.
\]
Grade is rooted size minus one. Write \(K=M_3=\operatorname{Ann}E_{10}\)
and let \(U\) be the maximal clock-invariant subspace of \(M_4\), of
dimension three. Assume that the actual reflected-zero component
\(U_0\) of \(U\) is a **one-dimensional line contained in \(K\)**.
Use actual earliest reflected pivot projection onto the retained
coordinates, and call a retained row of that line marked when its true
physical selector belongs to \(E_7\). At most two distinct retained
support rows of \(U_0\) can be marked.

In particular the arrangement with **exactly four physically supported
raws** on \(U_0\), and all three of its retained rows **strictly before
the third distinct nonzero retained scalar-live witness**, is
impossible. At this placement all three selectors are marked. No
condition on the original weight of the removed pivot is used.
There is no assertion of which marks occur in other chronologies,
no tilted-line or higher-dimensional \(U_0\) transfer, and no
unrestricted width-twenty conclusion.

## 1. The true fifth trace on the full supported set is constant

Write \(C\) for the forward clock, \(Y=I-C\) in reflected coordinates,
\(N\) for the actual reflected adjoint, and \(v\) for the reflected
weights. Use the genuine earliest-pivot \(\pi,E,Q=I-E\pi\) along
\(U\), and \(X=Y|_{\rm retained}\), \(\beta=\pi v,\ h=\pi\xi,\ \xi=Eh\).
Forward and reflected vectors below are identified by reversing the
indices when necessary; all physical pairings are unchanged by this
identification. The
[true buried-weight bands, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#1-pay-the-actual-quotient-bands)
give \(M_6=U+\xi\mathcal P_2(Y)\) and at least four distinct numerical
labels of the retained support of \(h\). A clock-one physical vector
in \(M_6\) is therefore in \(U_0\): on at least three other retained
head labels its quadratic multiplier is zero, and projection commutes
with clocks.

Let \(u\) generate \(U_0\), and \(I=\operatorname{supp}u\) in the
physical array, so every \(u_i\) for \(i\in I\) is nonzero. For
\(f\in E_4\), the pointwise product \(u\odot f\) kills \(E_6\),
since the resulting original pairing against \(u\in\operatorname{Ann}
E_{10}\) uses grade \(4+6=10\). It also kills \(CE_6\), since
\(Cu=u\). The true \(E_7=E_6+CE_6\) puts \(u\odot f\) in \(M_6\),
and it is clock-one. Thus \(u\odot f\) is a multiple of \(u\):
every \(E_4\) profile is constant on all of \(I\).

For clarity, the forward facts used here are exactly the shared
\((e_6,e_7)=(12,14)\), full-\(E_{12}\) facts in
[the original ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md)
and in the first paragraph of
[the low incoming-rank proof, §1](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags):
literal initial forward zero, \(C(2)\), \(f_3=1,\ f_6=5,\ f_7=6\),
\(E_7=E_6+CE_6\), the direct scalar split
\(E_7=\mathcal P_7(c)\oplus F_7\), \(F_7=F_6+CF_6\), and the clock
exit from \(F_7\) with kernel \(F_6\). No low-\(e_{11}\) part of that
proof is invoked. Strict pure growth gives \(f_4=2\). In this
unit \(F_4\)-to-\(F_5\) step, \(F_4\) is noninvariant by the
outgoing two-detector test (also used at
[the start of §2 there](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md)).
Here is its short budget check. If \(F_4\) were invariant,
project causally on its forward clock-local pivots. Scalar moments
survive because \(F_4\) is pure and invariant, so the projected
unit has at least two distinct nonzero-clock live labels. At its
first two actual such witnesses, with clocks \(a_*,b_*\), the inputs
\(x(x-a_*)(x-b_*)\mathcal P_1\) times that projected unit have
zero history. The true primitive discrepancy has grade at most
five and the omitted input advances from \(F_4\) into \(F_5\), so
the projected discrepancy lies in the rank-one \(F_5/F_4\).
But the two primitive values have rank two: a primitive in their
kernel has double roots at \(0,a_*,b_*\) in degree at most five.
This contradicts the unit exit. In particular
\(F_5=F_4+CF_4\) by dimension, and
\(E_5=\mathcal P_5(c)+F_5\) is constant on \(I\) as well.

## 2. A true clock-exit cap prohibits three such marks

The shared [forward fifth cap](../dirk14-width-twenty-low-nineteen-fourth-double-three-label-prefix-zero-sink/README.md#2-exactly-which-scalar-identity-the-three-label-sensor-needs)
is \(F_5\subset Z+w\mathcal P_{3-z}(C)\), with \(Z\) the maximal
invariant subspace of \(F_6\) and \(z=\dim Z\); its stated forward
interface does not depend on proper reverse-core support. We only
need the following rank version, which also has a direct proof.
The map \(C:F_6\to F_7/F_6\) has rank one since
\(F_7=F_6+CF_6\) and \((f_6,f_7)=(5,6)\). Its kernel \(H\) has
dimension four. Both \(F_5\), by the true \(CF_5\subset F_6\),
and every invariant subspace of \(F_6\) lie in \(H\).
Thus for every invariant \(W\subset F_6\) of dimension at least two,
\[
                         \dim(F_5\cap W)\ge3+2-4=1 .
\tag{1}
\]
This is an intersection of actual bands before any stage move.

Let \(p\) be the removed pivot of \(U_0\). There is exactly one
removed row from \(I\), since \(U_0\) has rank one and other blocks
are at different clocks. For each \(i\in I\setminus\{p\}\), the
physical selector of the retained coordinate is
\[
               m_i=\pi^{\mathsf T}e_i=e_i-(u_i/u_p)e_p .
\]
Thus \(m_i\) kills \(U\), has clock one, and is supported on \(p,i\).
Its **actual** weighted mass is \(b^{\mathsf T}m_i=\beta_i\);
this does not identify \(\beta_i\) with the raw weight. Three such
distinct selectors are independent because their retained coordinates
are independent.

Suppose all three of a chosen subset \(J\subset I\setminus\{p\}\)
are marked. The scalar model map in the true \(E_7\) split, on
\(\operatorname{span}\{m_i:i\in J\}\), has rank at most one.
Indeed each model \(P\) is anchored at forward zero: the literal
initial forward row has clock zero and all pure profiles vanish
there, whereas each selector is clock-one. Consequently \(P=xR\)
with \(\deg R\le6\). The physical mass against
\((1-C)T(C)\), \(\deg T\le5\), vanishes by support. The true
grade-\((7+6)\) scalar moments turn this into
\(\int_0^1 x(1-x)RT=0\). Orthogonality to \(\mathcal P_5\) inside
\(\mathcal P_6\) for this positive Gram leaves dimension one.
This does not require positivity, or nonvanishing, of individual
tableau weights.

The kernel \(W\) of this model map has dimension at least two.
It consists of true \(F_7\) profiles supported on \(J\cup\{p\}\);
single-clock support makes it invariant, so the true exit from
\(F_7\) puts it in \(F_6\). Equation (1) now gives a nonzero
\(w_0\in F_5\cap W\). By §1 it is constant on \(I\).
If \(J\) is a proper subset of \(I\setminus\{p\}\), then every
member of \(W\) vanishes at any unused **retained** support row
\(i\in I\setminus(J\cup\{p\})\). Thus that constant is zero,
contradicting the support and choice of \(w_0\).

If \(J=I\setminus\{p\}\), the
[first-retained-zero theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-first-retained-cut/README.md)
forces a scalar-live retained reflected-zero row in \(I\), hence
\(\beta_{i_0}\ne0\) for some \(i_0\in J\). In this case
\(w_0=\alpha\mathbf1_I\) with \(\alpha\ne0\).
Its actual weighted product with \(m_{i_0}\) must be zero by the
pure restriction \(F_5\odot E_7\) at total grade twelve. But
\[
                    b^{\mathsf T}(w_0\odot m_{i_0})
                         =\alpha\,b^{\mathsf T}m_{i_0}
                         =\alpha\beta_{i_0}\ne0 .
\]
This is a contradiction in the ordinary **physical** pairing.
It uses a live selector, not a claimed nonzero aggregate group
weight or a positive weight on any raw. Both exhaustive and
proper-subset cases prove the three-mark cap.

## 3. The three strict-third support rows really are marked

Let \(a,b\) be the first two distinct nonzero retained scalar-live
labels in reflected order, with their first physical witnesses.
By the true causal projection, for \(P\) of degree at most four,
\[
 N'(\beta P(X))-\beta JP(X)\ \in h\mathcal P_1(X),\qquad
 N'=\pi NE,\quad JP(x)=\int_0^x P(t)\,dt .
\]
Indeed the original defect and the omitted-input advance both land
in \(M_5\). Take \(P_0=x(x-a)(x-b)\) and \(xP_0\). Both causal
inputs vanish through every row strictly before the third distinct
nonzero retained scalar-live witness, including all repeats and
weighted or unweighted origins. At the first two witnesses the
two primitive evaluations have the nonzero determinant
\(a^3b^3(a-b)^3/120\) in the actual basis, as in
[the buried-weight proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#2-two-actual-scalar-determinations-and-the-narrow-fourth-debut-budget).
Thus the two affine multipliers are independent. At any same-prefix
retained reflected zero a nonzero \(h_i\) would force both affine
multipliers to vanish at zero, contradicting independence. At each
such support row \(i\) we therefore have \(h_i=0\). The original
selector \(m_i\) then kills \(U+\xi\mathcal P_2(Y)=M_6\), proving
the true \(m_i\in E_7\), whether or not \(\beta_i\) is zero.

With four raws on the line and all three retained support rows
strictly before the third witness, §2 applies. This rules out
that physical arrangement directly. No quadratic-error transform,
numerical elimination, synthetic tableau or Lean run is needed.
