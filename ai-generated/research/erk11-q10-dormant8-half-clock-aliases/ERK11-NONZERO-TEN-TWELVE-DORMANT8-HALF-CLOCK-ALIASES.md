# The plateaus and middle clocks do not share the carrier clock

**Scope.** Stay in the guarded ordered-field, all-live 17-stage ordinary ERK11 equality chart with two literal half-clock carriers, both genuine seventh boundaries, \(q=10,n=12\), unequal nonendpoint widths \(a,b\) and \(d=1-b\), and both full plateau pairs. Dormant **physical 8** shares \(s\) with active 9, and active 10 is at the distinct nonendpoint \(z\). The actual reciprocal ports, temporal contents, both \(Q\) endpoint and plateau reads, derivative cross, \(\eta\), and prior opposite plateau affinities are live. This note excludes the four proposed equalities
\[
           a=\tfrac12,\qquad d=\tfrac12,\qquad
           s=\tfrac12,\qquad z=\tfrac12
\]
against the carrier clock. It does not assert that the other calibrated singleton roots avoid that clock, nor does it change an unrestricted stage bound.

## 1. The carriers still cancel at a shared scalar label

The two actual carriers are physical 2 and 16 at the common clock \(1/2\). Their nonzero pure carrier amplitudes \(S_{\rm car}\) are the only entries of that vector. The grade-two and grade-four payments \(bS_{\rm car}=bS_{\rm car}^2=0\) imply their amplitudes are equal and their ordinary weights are opposite: eliminating either first moment in the second gives \(b_2 S_2(S_2-S_{16})=0\). Their forward responses \(F_2,F_{16}\) are equal by the paid grade-five product \(b(S_{\rm car}F)=0\). Consequently the two carriers cancel both in ordinary scalar sums and in sums weighted by any power of \(F\), even when their scalar clock also contains a plateau or active singleton. The dormant-8 ordinary compensation at \(s\) remains literal. Thus the same calibrated first-pool projectivity, \(Q\)-profile and ordinary two-state pair laws remain valid when treating these proposed coincidences. No assumption that their clock is a new active label is made.

## 2. Two exact fixed plateau-width fields

For the left proposed alias, set \(a=1/2\). For the right proposed alias, \(d=1/2\) is \(b=1/2\). The exact specializations \(\Pi(1/2,b)\), \(\Pi(a,1/2)\) are respectively irreducible of degrees 84 and 98, by full factorization. There is no bivariate norm. Each entire width field has one simple full-degree place and fails the cleared ordinary equations.

| Proposed alias | \((p,a,b)\), derivative in the free width | Primitive \(Q\) in increasing coefficients | Reduced ordinary left/right | Common-\(\lambda\) determinant |
|--|--|--|--|--:|
| \(a=1/2\) | \((37,19,17),14\) | \(19,7,5,0,26\) | **19,15** | 5 |
| \(b=1/2\) | \((47,6,24),43\) | \(17,23,0,22,34\) | \(0,\mathbf{21}\) | 5 |

The \((\lambda,N_a,T_a,N_d,T_d)\) residues are \((26,4,11,19,35)\) and \((42,2,37,31,12)\). Either nonzero required residual suffices. The simple full local embedding is an embedding of the whole irreducible width field, not a choice to keep only one arbitrary conjugate.

## 3. Two small exact projections for the middle clocks

The measured clocks are \(s=S/H\), \(z=z_N/z_D\) with \(H,z_D\ne0\). A proposed middle coincidence forces respectively \(2S-H=0\) or \(2z_N-z_D=0\). The live-deflated anchors have bidegrees \((2,2),(4,4)\). The exact \(b\)-resultants against \(\Pi_{98,84}\) attain degrees/bounds 364 and 728. CRT uses 31 and 59 primes, respectively, with modulus bits 1861 and 3541 against height bits 1858 and 3495, and each checked modular resultant matches an independent multivariate computation. Their complete degree/multiplicity inventories are
\[
    s=\tfrac12:\quad 8^{26},156;\qquad
    z=\tfrac12:\quad 4^3,4^4,8^{26},12^7,408.
\]

Before inspecting the complete retained gcd, specialize each exceptional factor over the **exact** field \(\mathbb Q[a]/F\). The retained degree of the width anchor is intact at the stated simple place. As usual the other polynomial may lose degree in residue without creating a nonintegral candidate, because the retained anchor's leading coefficient is a unit.

| Alias | Degree / mult. | Exact removed | Original \(b\) degrees | \((p,a,F'(a))\) | Retained residue degrees |
|--|--|--|--|--|--|
| \(s\) | 8 / 26 | \(H\), once | 2,84 | \(17,8,16\) | 1,84 |
| \(z\) | 4 / 3 | none, true degree drop | 3,81 | \(23,4,18\) | 3,81 |
| \(z\) | 4 / 4 | \(b\), once | 4,84 | \(17,16,14\) | 3,84 |
| \(z\) | 8 / 26 | \(H\), once | 4,84 | \(17,8,16\) | 3,84 |
| \(z\) | 12 / 7 | \(z_D\), once | 4,84 | \(17,12,12\) | 3,80 |

The whole retained gcd is one in all five rows. The two remaining exact factors are rejected by the measured ordinary equations themselves.

| Alias | Whole field degree | \((p,a,b),(F'(a),A_b)\) | Full \(b\) degrees | Primitive \(Q\) | Reduced ordinary left/right | Common-\(\lambda\) determinant |
|--|--:|--|--|--|--|--:|
| \(s=1/2\) | 156 | \((73,30,39),(44,7)\) | 2,84 | \(66,59,33,12,29\) | **42,43** | 5 |
| \(z=1/2\) | 408 | \((47,26,33),(37,10)\) | 4,84 | \(24,20,11,22,16\) | **39,40** | 27 |

The whole primary gcds are \(b-39,b-33\), respectively. Each candidate is integral because of the full width anchor at the chosen simple \(a\)-place, and the whole gcd forces the displayed \(b\) residue. The \((\lambda,N_a,T_a,N_d,T_d)\) values are \((45,39,34,47,28)\) and \((21,2,3,16,14)\). In the second row the genuine right reciprocal shape parameter **reduces to zero**. This does not imply an exact cubic loss: the analytic shape and the cleared ordinary pair read are computed without dividing by that reciprocal. All actually used denominators are tested as units. This is a whole characteristic-zero field rejection in each case.

The four proposed coincidences are therefore excluded in this chart. The remaining calibrated-cubic roots may still lie at the carrier clock, and no general width exclusion is made.

## Replay and formal scope

Run **python3 -B replay_erk11_dormant8_half_clock_aliases.py** with python-flint 0.9.0 and its public FLINT library. The source is standalone and cache-free (8.598 seconds in the checked run). Core Lean checks the same-clock carrier scalar cancellation, cleared clock equation, factor degrees and concrete ordinary residues on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The enclosing grade/chronology and exact field-place bridges remain mathematical/exact computation.
