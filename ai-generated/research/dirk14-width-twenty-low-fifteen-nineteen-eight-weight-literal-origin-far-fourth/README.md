# The nonintegral proper root cannot be the fourth debut

In the normalized real width-twenty DIRK14 seven-pair chart of ranks
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose there are eight
ordinary weights and the literal first class is weighted. Let
\(W_\theta=J_7+\theta J_6\) be its proper weighted hull. At a place
above \(17\) where \(\theta\) is nonintegral, the unique nonintegral
proper root cannot be the fourth distinct nonzero base-live debut.
No Galois condition is assumed. The first-three placements are
not covered here. This is not a statement about the affine residue
\(-1\), or an increase in the unrestricted real lower bound.

Use the [actual finite-spectrum equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
and [the single-completion bank for either physical pair type](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md#2-one-true-completed-pair-masked-or-unmasked).
All prefixes and compensations are those of the original tableau.

## 1. Scalar columns and the nonintegral row

Name the hypothesized fourth proper label \(R\), and the four
finite labels of the first five \(a_1,a_2,a_3,e\).
The six integral proper roots have distinct nonzero \(J_6\)
residues, as in the
[projective seventeen proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md).
Set
\[
 \epsilon\coloneqq 1/R,\qquad
 Q(x)\coloneqq x\prod_{r\in\{a_1,a_2,a_3,e\}}(x-r),\qquad
 P_0\coloneqq(1-\epsilon x)Q,\qquad P_1\coloneqq xP_0 .
\tag{1}
\]
They give the two usual fifth scalar determinants. Multiply
the \(R\)-row of these determinants by \(R^{-8}\).
Use \(v_r=rJ_7(r)\) by common nonzero scaling; the far \(v\)-entry
has unit residue \(\operatorname{lc}(J_7)\).
The primitives of \(P_0,P_1\) on that row reduce to zero.
When \(H=h_R/R^6\) is integral, the three head entries there
are \(H(\epsilon^2,\epsilon,1)\).

## 2. One dead early head

Write the first three labels as \(a,t,u\) with the dead one \(t\).
Use the true early-dead scalar probes \(\phi,\psi\), of degrees
at most five and six respectively. The coefficient of \(x^5\)
in \(\phi\) and \(x^6\) in \(\psi\) is the same \(\ell_0\).
The fourth equations, with the two actual live heads denoted
by \(h_a,h_u\), give
\[
      h_RD=h_ah_uN,\qquad
      X(p_0(R)D+h_ah_uN)-\mathcal Jp_0(R)D^2=0 .
\tag{2}
\]
Here \(N,D,X\) are the usual scalar fourth minors and the
two affine multipliers \(U_\phi,U_\psi\) are represented
homogeneously in \(h_a,h_u\).

Normalize the live heads by an entry of least valuation.
With \(s=\ell_0\), write \(D_0=D/R^7\), \(X_0=X/R^8\),
\(N_0=N/R^{12}\), \(M=p_0(R)/R^6\), and \(J_M=\mathcal Jp_0(R)/R^7\).
All are integral. The test verifies \(s\) is a residue unit, so
\(\bar N_0=-s^2/42\) is a unit. The polynomial expressions
\[
 X_1\coloneqq (X_0-D_0/7)/\epsilon,\qquad
 M_1\coloneqq (M/7-J_M)/\epsilon
\tag{3}
\]
are integral by the leading primitive identities.
If \(u_\phi,u_\psi\) are the slopes of the two affine multipliers
and \(\psi_5\) is the degree-five coefficient of \(\psi\), then
\[
        \bar D_0=-s u_\phi,\quad
        \bar X_1=(s u_\psi-\psi_5u_\phi)/42,\quad
        \bar M_1=-[x^5]p_0/42 .
\tag{4}
\]
The exact fourth identity after its leading cancellation is
\[
  D_0(M X_1+D_0M_1)+X_0 h_ah_uN_0=0 .
\tag{5}
\]

The fifth scalar determinants provide one more factor of
\(\epsilon\), which must be obtained before using (5).
Multiply their far row by \(D_0\) and substitute
\(h_R D_0=R^5h_ah_uN_0\) in the head entries.
Thus this scaled head row is
\(\epsilon h_ah_uN_0(\epsilon^2,\epsilon,1)\);
the far \(v\) and primitive entries have the factor \(D_0\).
Expanding the first three columns, the slope in \(h_e\)
uses head rows \((a,u,e),(a,R,e),(u,R,e)\).
After removing \(h_ah_u\) these terms have respective
factors \(D_0,\epsilon N_0h_a,\epsilon N_0h_u\).
The constant term uses head rows \((a,u,R)\), and has the
factor \(\epsilon N_0(h_ah_u)^2\).
Cancelling these known nonzero factors from the scalar
cross-product gives
\[
                          D_0A+\epsilon N_0B=0 .
\tag{6}
\]
The replay forms \(A,B\) by these signed cofactors.
In the residue a far head row contributes a unit in the
third head column; its two-column minor on the other
finite head rows is just their difference, with the
position sign. The residue of \(A\) is a unit in every role.
Hence \(D_0=-\epsilon N_0B/A\) exactly. Substitute in
(5), using \(X_0=D_0/7+\epsilon X_1\), and then divide
by \(\epsilon\). The leading equations are
\[
        \bar D_0=0,\qquad
        -\bar B\bar M\bar X_1+
          (\bar A\bar X_1-\bar N_0\bar B/7)h_ah_u=0 .
\tag{7}
\]
The linear and cubic homogeneous equations have no common
projective root. This excludes the early-dead version
without assuming \(D_0\) itself remains a unit.

## 3. All three first heads live: fourth valuation

Normalize the first three heads by a least-valuation entry.
Define integral scalar values
\[
 \begin{aligned}
 F&\coloneqq R^{-6}\phi(R),& G&\coloneqq R^{-6}\psi(R),&
 P&\coloneqq R^{-6}p_0(R),\\
 J_F&\coloneqq R^{-7}\mathcal J\phi(R),&
 J_G&\coloneqq R^{-7}\mathcal J\psi(R),&
 J_P&\coloneqq R^{-7}\mathcal Jp_0(R).
 \end{aligned}
\tag{8}
\]
For \(\delta^*=\delta_R/R\), the actual fourth equations are
\[
        \delta^* F=J_F-\epsilon H,\qquad
        \delta^* G=J_G-H,\qquad
        \delta^*(P+H)=J_P .
\tag{9}
\]
The last two imply
\((J_G-H)(P+H)-J_PG=0\), monic up to sign in \(H\).
Therefore \(H\) is integral. If \(\delta^*\) is nonintegral,
then \(\bar F=\bar G=0,\ \bar H=-\bar P\). This fixed
projective first-head line fails the scalar fifth test
with its far row correctly scaled.

Assume now that \(\delta^*\) is integral. For \(f_5,g_5,p_5\)
the degree-five coefficients of \(\phi,\psi,p_0\), the
exact expansions include
\[
         J_F-F/7=\epsilon f_5/42+O(\epsilon^2),
\tag{10}
\]
and likewise for \(G,P\). Here \(O(\epsilon^j)\) means
divisible by \(\epsilon^j\) with integral coefficients,
not a real estimate.

**The \(F\)-unit case.** Scale the common head to set \(F=1\).
From (9), \(\delta^*\equiv1/7\), \(H\equiv0\).
The first two equations show \(\delta^*-1/7,H\) are
divisible by \(\epsilon\). The third equation after the
same division has residue
\[
              f_5 P+(g_5-f_5G)/7-p_5=0 .
\tag{11}
\]
Use \(\Xi=\psi-G\phi\) and
\(\widetilde p=p_0-(P+H)\phi\).
Their head multipliers are \(x-G\) and \(-(P+H)\);
both compensated inputs are zero through \(R\) when
the head is included in the mark. If a pair completes
before \(e\), its clock is \(G\) and its diagonal is
\(P+H\), by the same physical pair difference.
The actual regular fifth banks can be used with these
multipliers instead of the old fourth pivot.
The far head row has zero residue, and the adjusted
marked columns of §4 have zero far residue as well.
Both fifth ideals are empty.

**The \(F\)-zero residue cases.** Write
\(\mu=\delta^*-1/7\). If \(\bar\delta^*=1/7\) then
\(\bar H=0\). By eliminating \(H\) in the last two equations
of (9),
\(\mu(P-\delta^*G)\) is divisible by \(\epsilon\).
If \(P-\delta^*G\) remains a unit, \(\mu/\epsilon\) is
integral and the first equation divided by \(\epsilon\)
gives \(\bar f_5=0\).
Otherwise \(\overline{P-G/7}=0\).
These are two fixed lines of first-head vectors together
with \(\bar F=0\); both fail the scalar fifth test with
\(\bar H=0\).
If \(\bar\delta^*\ne1/7\) and \(\bar G=0\), then
\(\bar H=0\) and the line \(\bar F=\bar G=0\) also fails.
Thus the remaining case has \(\bar G\ne0\); scale to
\(G=1\). Its residue has \(F=0\) and \(H=1/7-P\),
from the last two equations in (9).

In this last case pivot with \(\Xi=\phi-F\psi\) and
\(\widetilde p=p_0-(P+H)\psi\).
The head multipliers are \(1-Fx\) and \(-(P+H)x\).
If a completion occurs its clock satisfies \(F\sigma=1\)
and its diagonal is \((P+H)/F\); it may be nonintegral
and need not be masked. In the residue \(P+H=1/7\).
Use the two usual fifth banks with these multipliers,
with the far row entries and adjusted marked columns as
in §4. The remaining first-head variables lie on the affine
line \(F=0,G=1\) in residue, and both necessary ideals on
this line have unit gcd. Neither a diagonal nor a fifth
head is assumed integral in deriving its elimination.

## 4. Mark adjustments and exact checks

For the marked columns let \(p_F=-\sum_{r\ne R}h_r\ell_r\)
with the actual cardinals on the origin and all five proper
labels. The far cardinal is \(Q/Q(R)\). Adding the scalar
column \(h_R\mathcal J(x^kP_0)/Q(R)\) to the primitive of
\(x^k p_h\) is exact in the determinant, because those
compensated scalar inputs vanish through the fifth.
The adjusted polynomial is
\[
                     x^kp_F-(H/q_R)x^{k+1}Q ,
                 \qquad q_R=Q(R)/R^5 .
\tag{12}
\]
The finite cardinals reduce to those on the origin and the
four finite nodes. The far last-column residues in (12)
are \(0,-H/8\), and the far head-and-\(v\) row has limits
\((0,0,H,\operatorname{lc}(J_7))\).
In the \(F\)-unit branch above, \(H=0\) in residue, so
only the \(v\)-coordinate remains there.
Appending a physical completed-pair difference to the
adjusted mark retains its original cleared diagonal entry:
the two scalar head multipliers used for adjustment vanish
at the completion.
In the \(G\)-pivot branch the two cleared scalar rank
columns at \(R\) also reduce to zero, since they are
\(H(\epsilon F-\epsilon^2)\) and \(H(F-\epsilon)\).
All fifth-head eliminants are homogeneous substitutions
against the two actual scalar linear equations, with no
division by their slopes.

The replay checks \(180\) early-dead and \(60\) all-live
ordered roles, quotienting only by the allowed first-three
symmetries and Frobenius. The standard mode uses exact
residue fibres and affine gcds; the direct mode uses
Buchberger reductions and univariate quotient
multiplication. It checks the first-three projective
lines and the early-dead point at infinity as well.
This certificate is written mathematics with exact
finite arithmetic, not a Lean-native proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
