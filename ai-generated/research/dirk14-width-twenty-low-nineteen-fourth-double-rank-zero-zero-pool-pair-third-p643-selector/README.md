# Unrun p643 selector for the exact zero-pool third-debut role

This is a source-only draft. It checks **only** the necessary coefficient of the [exact third-debut theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-third-debut/README.md). In particular the original scope is hidden \(f_5=3,\ \dim U=0\), rank tuple \((12,14,15,16,18,19,20)\), zero-\(\xi\)-pool active double, two weighted exterior cleans and a literal exterior first ghost, with the first physical pole raw exactly the third proper retained debut. The selector does not test later placements, three exterior cleans, a live-pool triple, independent rooted equations, or any other prime.

## Exact specialization

The [pinned fixed clean gate](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates) verified that shifted \(L_7\) splits into seven simple linear factors at \(643\), with degree preserved. This selector independently checks all seven roots by one bounded scan of \(\mathbb F_{643}\), together with primality, unit leader and the exact split factorization. Normalize to the monic shifted \(L_7\); its integral leading coefficient before normalization is \(\binom{14}{7}=3432\), a \(643\)-adic unit. A nonzero common factor in \(P_4\) does not change the zero test.

Let \(K\) be a splitting field over \(\mathbb Q\) for the actual Gauss roots. At any place of \(K\) over \(643\), those roots are integral because the normalized polynomial is monic with integral coefficients at that place. The reduction of its complete monic factorization and the verified simple split imply that the seven actual roots reduce to the seven distinct ground-field roots, without using a real order or signs. Both the three-factor exact quotient and the quadratic remainder of the theorem are monic divisions over the local valuation ring: the only additional scalar denominators are units dividing ten. Thus their coefficients and \(9\rho U_1+16V_1\) specialize exactly. In particular a hypothetical characteristic-zero zero with the actual proper pole and distinct exterior clean roots forces one of the enumerated residual zero roles. No claim is made merely from an exploratory finite-field failure, and any zero role is retained literally.

## Single bounded dual construction

Enumerate one pole and an unordered pair of other roots, \(7\binom62=105\) roles. In the first construction, construct the cubic role hull and long-divide monic \(L_7\) by it, checking the exact quotient of degree four. Then long-divide that polynomial by \(x^2-\alpha x+\beta\), with \(\alpha=6\rho/5,\ \beta=3\rho^2/10\). In the other construction, take the product of the four complementary roots directly in the basis \(1,x\) of the quadratic quotient. Starting at \((V,U)=(1,0)\), multiplication by \(x-z\) changes it to
\[
       \bigl(-zV-\beta U,\ V+(\alpha-z)U\bigr).
\]
This uses no long division in its per-role computation. Require the full linear remainders to agree, not just their final values. Print the deterministic role-ledger digest, product and every zero role, without dropping residue exceptions. A checked empty zero list together with the preceding exact specialization would exclude precisely the named third-debut placement.

The draft wrapper requires its local seal, verifies the two full input manifests/payloads using the shared verifier, and performs at most one arithmetic invocation. Proposed execution cap: **8 seconds for the whole wrapper**, imposed externally by the reviewing root, one process, no retry. Standard library only; 643 root reads plus 105 constant-size dual checks. No reconstruction, new prime, or additional arithmetic is part of the draft.
