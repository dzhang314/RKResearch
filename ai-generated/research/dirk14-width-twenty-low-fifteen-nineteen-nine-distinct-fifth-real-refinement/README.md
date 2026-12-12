# A nine-distinct-weight witness for the rank-four fifth refinement

In the same normalized real width-twenty DIRK14 seven-pair window \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), the [rank-four fifth cubic](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fifth-real-refinement/README.md) strictly improves the real fourth-stage parameter projection also for **nine distinct ordinary weighted clocks**. The witness has an actual nonzero ordinary weight at the literal origin. The earlier eight-weight interval alone did not give such a witness.

## 1. A fixed nonzero deformation of the nine-node hull

Use the exact same rational \(\mu\)-bracket as the parent fifth proof, and set
\[
 \epsilon\coloneqq 10^{-40},\qquad
 W_\mu\coloneqq L_8+\mu L_6+\epsilon J_5,\qquad
 \mu\in[
 -4.119277070073871906343373318799,\
 -4.119277070073871906343373318798].
\tag{1}
\]
The full ordinary hull is \(xW_\mu\). Since \(L_8,L_6\) are orthogonal to \(x\mathcal P_4\) for ordinary measure and \(J_5\) is orthogonal to \(\mathcal P_4\) for \(x\,dx\), this is a slice of the nine-node family from the rank-four proof. Interpolation of its nine distinct nodes integrates every scalar test through degree thirteen by division by \(xW_\mu\).

The exact replay brackets the eight nonzero roots of \(W_\mu\) in disjoint real intervals on the entire closed parameter bracket, with one negative root and one root above one. Label those eight roots in increasing order; clock zero is the ninth clock and is not one of those labels. With \(Q_r=\prod_{\rho\ne r}(x-\rho)\) on the eight proper nodes, the proper ordinary weights are
\[
            B_r=\frac{\mathcal J(xQ_r)(1)}{rQ_r(r)}.
\tag{2}
\]
Their numerator intervals omit zero throughout the bracket. The weight at zero is
\[
  B_0=\frac{\mathcal J W_\mu(1)}{W_\mu(0)}
      =-\frac{\epsilon}{6W_\mu(0)}\ne0.
\tag{3}
\]
Here \(\mathcal J J_5(1)=-1/6\) and \(L_8,L_6\) have integral zero; the replay verifies (3) at both endpoints using rational arithmetic, hence on the bracket by affine dependence and the nonzero denominator. Thus every parameter in (1) has a genuine scalar grid with nine distinct real nodes and nine nonzero weights. This does not construct any stages.

The fixed grade-seven residual on the eight proper nodes is \(v_r=r/\mathcal J(xQ_r)(1)\), as in the rank-four fourth proof. At \(\epsilon=0\) it reduces to the earlier eight-weight profile because \(\int_0^1 W_\mu=0\) implies \(\mathcal J(xQ_r)(1)=r\mathcal J Q_r(1)\). The new certificate uses the **nonzero** \(\epsilon\) in (1) and the actual nine-node \(v\)-data, rather than inferring an actual weight at zero from that degeneration.

## 2. Strict difference between the fourth and fifth tests

The same four-role determinant changes sign at the two endpoints when \(a,t,d,e\) have labels \(1,6,7,8\). Throughout the bracket on this role, the third denominator \(P'(d)\), fourth denominator \(W=\omega(e)\), first-three trace determinant, and first fourth-equation row are nonzero. At an intermediate zero of the fourth determinant, that row's projective kernel indeed solves all four fourth equations with \(\delta_e=N/W\) and the corresponding fourth head. Thus a real admissible nine-weight grid passes the necessary fourth-stage equations and guards.

Uniformly on (1), the other \(828\) fourth roles not supported on the set \(\{1,6,7,8\}\) have nonzero fourth determinant. For the \(12\) orientations supported on that set, using an unordered initial pair, the guards above remain nonzero and the first equation determines the only possible nonzero head line. The fifth cubic is nonzero on its kernel representative for each of the four possible next proper clocks. These \(48\) fifth orientations exhaust the fourth survivors (interchanging \(a,t\) only interchanges the head coordinates). No role can therefore represent an actual tableau anywhere on (1).

This is a strict improvement in the real projection for nine distinct ordinary weights, not a claim that all three-parameter nine-weight hulls are excluded. The singular fourth branch, other nine-weight parameter families and the unrestricted width-twenty lower bound are unchanged.

## Replay

The adapter verifies the pinned interval engine and changes only its exact hull and the proper \(v\)-normalization. At the two parameter endpoints it uses rational root isolation; it then verifies the fixed signs of the full hull at the ends of eight disjoint boxes for the closed bracket. The two independent Hermite evaluation modes certify the same endpoint sign change, nonzero ordinary weight denominators, and \(828/12/48\) role exclusions. This is a written proof plus exact arithmetic, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
