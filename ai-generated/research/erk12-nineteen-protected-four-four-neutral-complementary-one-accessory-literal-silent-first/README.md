# With just one positive Q-accessory, the silent first positive score is at 10 or 11

**Theorem.** In the original real, nineteen-stage, order-twelve, strictly explicit protected neutral complementary four/four chart, assume that the invariant contrast is literal and exactly one positive \(Q\)-root is an accessory clock. In the literal comparison deleting original physical 18, the first positive honest score is at **physical 10 or 11**. At least one retained raw stage \(I\) after this first score and before the two final scores has both a nonzero folded relay \(\Omega_I\) and a nonzero direct coefficient from the first score. It is not a raw at the positive \(Q\)-accessory. No global stage bound is asserted.

The [one-accessory tail theorem](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-tail/README.md) gives one signed-silent honest \(Q\)-score \(a\) (the nonaccessory root), a second \(Q\)-score \(h\) with nonzero signed weight and zero relay, and three \(P\)-scores \(c,d,e\) with nonzero signed weights. Here \(d,e\) are the last two scores in order, at original 16,17. Write \(s_j=1-j\) for a forward clock \(j\), \(\beta_j\) for its ordinary weight, and \(S\) for the folded signed row. Up to rescaling \(S\), the actual relay is \(\Omega_j=S_j(s_j-s_h)\).

## A signed-silent stage determines its own physical column

Let \(\mathbf e_a\) be the literal-comparison indicator of the honest \(a\)-coordinate. It belongs to numerical grade six: its original literal lift annihilates the actual literal line \(K\), and all of \(S\mathcal P_3\) vanish on it since \(S_a=0\). These are the entire grade-six annihilator, not a selection of necessary conditions. Its honest scalar model can be chosen to be the full seven-node degree-six cardinal \(l_a\) at \(a\), by the [anchored honest interpolation argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-stationary-adjacent/README.md#2-two-actual-paid-selectors-and-their-scalar-models). This construction depends on signed silence, not on the location of the raw pairs.

Let \(F\) be monic on zero and the five positive fixed clocks, \(F_a=F/(X-a)\), and \(G=JF\), where \(J\) integrates from zero. Since \(l_a-F_a/F'(a)\) is a multiple of \(F\), the following calibrated honest values are the same using either scalar polynomial:
\[
 K_j\coloneqq \frac{JF_a(j)-G(j)JF_a(a)/G(a)}{F'(a)}
 \quad (j\ne a).
 \tag{1}
\]
Indeed the true grade-seven pure honest trace is \(G\mathcal P_0\), and the numerical advance is zero at \(a\) by strictness. Thus the actual physical column \(\bar A_{j,a}\) at each other positive score is exactly \(K_j\). Every one of the twenty directed values with \(j\ne a\) is nonzero, as verified below. No other positive honest score can precede \(a\), since its column entry would then be zero. This proves that \(a\) is the first.

## The two signed moments force an exterior successor

Put \(u=s_c,\ y=s_d,\ x=s_e\). The two known actual relays are
\(\Omega_d=\beta_d y^2(y/x-3/2)\) and \(\Omega_e=-\beta_e x^2/2\).
Since \(\mathbf e_a\) has numerical grade six, its advance has grade seven, so both \(\Omega\) and \(\Omega s\) annihilate it. Subtracting \(u\) times the first moment from the second cancels \(c\). The \(h\)-term vanishes because its relay is zero, and the terminal relay is zero. This leaves the exact equality
\[
 \sum_{\substack{I\ {\rm retained\ raw}\\I>a\ {\rm in\ stage\ order}}}
  (s_I-u)\Omega_I\bar A_{I,a}
 =-(y-u)\Omega_d K_d-(x-u)\Omega_e K_e . \tag{2}
\]
The right side is nonzero for every fixed orientation. This is a calculation in the characteristic-zero degree-eight Lobatto field, with no free raw quantity in the calculation. Therefore at least one raw after \(a\) has nonzero relay and a nonzero actual tap from \(a\). It is before 16 by the one-accessory tail theorem. In particular 13 is impossible for \(a\): all five positions 13–17 would be needed for the five scores.

## Why one raw between the positive scores does not suffice

If \(a\) were at 12, all remaining nonterminal slots would be \(I,C,H\) at 13–15 in some order, then the \(P\)-scores \(D,E\) at 16,17. The unique raw \(I\) must be the one from (2), so \(\Omega_I\ne0\). Its reflected clock differs from \(s_h\) since \(\Omega=S(s-s_h)\). It also differs from the reflected clocks of all three \(P\)-scores. Indeed a late nondirty raw outside the accessories has \(w=P(c_I)\ne0\), impossible at a \(P\)-root. If the off-\(Q\) accessory coincides with a \(P\)-root, its sole retained nonzero-\(u\) coordinate precedes every positive honest score, and any other nondirty peer there has \(u=0,w=P(c_I)=0\) and is honest. The separated dirty indicator is already early. No restriction ruling out coincidence with the **first** clock \(a\), or with either endpoint, is used.

These are exactly the inputs of the [five-site signed column and folded-adjoint certificate](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-silent-first-complete/README.md#2-the-first-score-moments-determine-the-signed-weights). To detail the transfer: (1) gives its known first-score taps to \(H,C,D,E\); \(\Omega=S(s-s_h)\) and (2) allow normalization by the nonzero raw relay; \(S_H,S_C,S_D,S_E\ne0\), and the last two relay values are the same. Its three signed moment equations therefore determine the five scaled one-coordinate signed weights as the same rational functions of \(s_I\). Its two folded ordinary adjoints and its grade-seven and grade-six annihilator tests are consequences of the original [literal-rank theorem](../erk12-nineteen-protected-four-four-neutral-complementary-literal/README.md), with no early-pair assumption left. In particular the certificate never needs an \(I\)-versus-\(a\) denominator. Its ninety exact gcds (fifteen fixed orientations times six stage placements) exclude every such \(s_I\). This excludes physical 12. The established [first-score lower cutoff](../erk12-nineteen-protected-four-four-neutral-complementary-honest-nine/README.md) excludes physical 9 and earlier, proving the claim.

This argument makes no order claim for the comparison and does not use the paired-4/5,6/7 theorem, which has different accessory hypotheses. It reuses only the indicated algebraic certificate after checking its actual inputs. Physical 10 and 11, and the unrestricted nineteen-stage question, remain open.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B check.py | diff -u check.expected.txt -
