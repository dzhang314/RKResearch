# The original rank (13,14,20), fourth-pure-rank-four, three-defect-class DIRK14 chart is empty

**Theorem.** A real ordinary lower triangular Runge–Kutta tableau of order at least fourteen and physical width twenty cannot have all the following original properties:

1. The numerical stage ranks are \((e_6,e_7,e_{11})=(13,14,20)\), with grades equal to rooted-tree sizes minus one.
2. Its actual quadratic pure defect \(g=Ac-c^{\odot2}/2\) is nonzero and has the three genuine nonzero-defect classes of the [mask theorem](../dirk14-width-twenty-unmarked-full-eleven-quadratic-masks/README.md); a class specifies both a clock and a nonzero defect value. Classes may share a clock.
3. Its original fourth pure rank is \(f_4=4\).

No restriction is imposed on the signs of the weights or any diagonal entries. The weighted moving quotient may be zero or nonzero. This is a written mathematical join with exact replays, not a Lean-native theorem or a claim that the unrestricted width-twenty problem is solved.

## 1. Original ingress, before the moving split

The physical last ordinary weight is nonzero by the [width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md): otherwise trimming just that row preserves all elementary weights. The full original \(E_{11}\) gives \(D_1=D_2=0\), as their true annihilating grades are \(E_{12}\) and \(E_{11}\). At the literal last row their two scalar equations give \(c_s=1,a_{ss}=0\) over the reals. All mask weights are individually zero by the [actual support theorem](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md). The original mask indicators form the invariant pure core, and \(f_4=4\) makes the moving line genuine at grade four. The [uniform clearance](../dirk14-width-twenty-unmarked-three-masks-clearance-without-coupling/README.md) makes its representative \(w\) zero on the literal masks, without changing \(bw\) or the true bands. Thus there is **no** extra uncleared-head branch under these original hypotheses.

The [one-exit weighted-coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(k=\dim U_r\le4\) for the actual invariant reverse core \(U_r\subset\operatorname{Ann}E_7\). Its dichotomy is on \(bw\) modulo \(U_r\), not on the signs or pooled cancellation of individual physical rows. Nonzero moving coupling is the [previous complete exclusion](../dirk14-width-twenty-unmarked-three-masks-nonzero-moving-complete/README.md), under exactly the rank and cleared-mask hypotheses just earned. The rest of this proof is the exhaustive zero-moving join.

## 2. Zero moving coupling: literal terminal charge, then all reverse ranks

When \(bw\in U_r\), the [zero-moving pool theorem](../dirk14-width-twenty-unmarked-zero-moving-terminal-compensation/README.md) gives the unique seven-point Gauss numerical pools and places the whole raw ordinary covector of each non-Gaussian clock in \(U_r\). The exterior part of original clock one has constant nonzero head by \(L_7(1)=w_sS(1)=1\). Its actual weights pool to zero and include \(b_s\ne0\); they need not individually cancel unless this class has only two rows. No physical deletion is inferred from this pool fact.

| Actual reverse dimension | Complete zero-moving dispatch |
| --- | --- |
| \(k=0,1\) | [Cubic locality and two independent local charges](../dirk14-width-twenty-unmarked-zero-moving-cubic-locality-low-rank/README.md). The actual cubic is in \(U_r\), zero at \(s\), and nonzero at the first proper weighted event. Its proper core charge is distinct from the exterior terminal-pool charge. |
| \(k=2\) | [Literal pair projection and third-pivot contradiction](../dirk14-width-twenty-unmarked-zero-moving-rank-two-exclusion/README.md). The two charges exhaust the core. Its only possible repeated varying fibre still has exactly two head values. Constants never enter the interpolation sample set and only lower the residual degree. A formal-simple *varying* pole instead gives a genuine residual root; all other varying poles give kernel roots when the residual is zero. With zero silent sites the residual map is injective, with one site actual \(ND_3\) movement is contradicted, and with two sites the explicit kernel cap suffices. In both surviving routes actual \(ND_3,YND_3\) give the line/affine-plane structure used in the final real scalar proof. |
| \(k=3\) | [Complete rank-three exclusion](../dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/README.md). It splits \(U_r\subset M_4\), or a moving \(M_4\) with two-dimensional local intersection followed by \(\dim M_5=4\) or \(5\). It handles all actual poles and makes no physical merge. |
| \(k=4\) | [Complete rank-four exclusion](../dirk14-width-twenty-unmarked-zero-moving-rank-four-exclusion/README.md). The detector uses two distinct actual retained proper weighted clocks, and the refunded fifth gate uses the genuine grade-six/seven budgets. No assumed signs, nonzero node separations beyond those earned, or terminal trim. |

These cases exhaust the actual rank cap without using any nonzero-coupling hypothesis in the zero-moving branch. Arbitrary legal pole multiplicity is covered: the numerical pole is a simple root of the Gaussian polynomial but can be multiple in the denominator, and a genuinely formal head at a simple varying pole does not contribute an invented root to the kernel comparison. Neither the partial causal signed projections nor the actual cancellation results are interpreted as a lower-width order-fourteen tableau.

## 3. Boundary of this join

This join, together with the earlier nonzero-moving exclusion, settles the entire named fourth-rank-four three-class cell, not the entire \((13,14,20)\) rank window. In particular the one- and two-class defect alternatives are not covered, and the uncleared \(f_4=3\) possibility with zero moving coupling requires a separate argument. The prior [cleared fourth-rank-three exclusion](../dirk14-width-twenty-unmarked-full-eleven-cleared-masks-grade-four-three-stop/README.md) is not silently invoked on an uncleared head. Other width-twenty rank windows, including the noncyclic rank-nineteen cell, some tight nonterminal cases and remaining marked \(C(2)\) cases, are outside this join. The unrestricted best real stage interval remains \(20\)–\(21\).

## Replay

The join reuses the pinned verifier and live endpoint receipts, rather than duplicating them. Each mode checks the direct parent manifests and independently reruns the appropriate exact mode of the four zero-moving rank exits against its already pinned receipt. The two runs then have identical join output.
