# Stage-count refinement using triangular or strongly connected source blocks

Status: independently peer-audited exact proof and replay.

This is an addendum to the prescribed-diagonal finite-height lifting theorem. The new improvement is the number of stages for a source with lower-triangular structure and some diagonal entries already equal to the prescribed target. The previous layerwise theorem remains useful when a strict dependency-depth bound is desired. The ordinary exact-order existence bounds are unchanged.

## 1. Process complete earlier source blocks rather than only previous layers

Retain the notation of the parent theorem: an arbitrary source \((A,b)\) over a nonzero commutative ring, prescribed common target diagonal \(\gamma\), height cutoff H, and demands \(d_i=\max(0,H-\ell_i)\) determined by shortest paths to nonzero output weights (zero demand if no path). Ignore diagonal loops when computing graph components. Partition the source stages into strongly connected components of its directed off-diagonal graph (edge \(j\to i\) for \(a_{ij}\ne0\)). List these components in topological order, so every nonzero coefficient into a component comes either from within it or from an earlier component. In particular a lower triangular source has only singleton components.

**Refined bound.** All its raw weights of height at most H can be replicated with prescribed common diagonal \(\gamma\) using at most
\[
  1+\sum_{\{i:\ d_i>0\}}
       \begin{cases}
          1,&\text{the component of i is a singleton and }a_{ii}=\gamma,\\
          d_i,&\text{otherwise}.
        \end{cases}
\tag{1}
\]
Thus for a lower triangular source every already matching diagonal saves \(d_i-1\) of the copies allowed in the previous demand bound. No new coefficient inverse is used.

Start with the same shared pure-\(\gamma\) base stage. Map every source stage of demand zero directly to that stage, with only its leaf profile required. Process the positive-demand stages in component order. Once an earlier component has been completed, denote the final representative of each of its stages j by \(F_j\) (the base for demand-zero stages).

Inside a component C, create copies \((i,k)\) for each stage i with \(1\le k\le d_i\); regard every \((i,0)\) as the shared base. As before each new stage has diagonal \(\gamma\). Its strict coefficient row is now
\[
 \sum_{j\notin C} a_{ij}\mathbf e_{F_j}^{\top}
 +\sum_{j\in C} a_{ij}\mathbf e_{(j,k-1)}^\top
                         -\gamma\mathbf e_{(i,k-1)}^\top .
\tag{2}
\]
Only nonzero coefficients are used in these sums. All outside-component taps are already constructed. Every inside-component previous-layer tap is available by the demand inequality \(d_j\ge d_i-1\) for a source edge into i of positive demand. Thus (2) is strictly lower triangular apart from the stated diagonal.

When C is the singleton i and \(a_{ii}=\gamma\), the last two terms cancel, leaving an identical strict row for every k. We need create only one stage, with its earlier taps to the final representatives. All conceptual copies \((i,k)\), \(1\le k\le d_i\), refer to that stage. This gives the stage count (1); in all other components the ordinary \(d_i\) copies suffice. Use each source weight \(b_i\) at the final copy \(F_i=(i,d_i)\); for H zero use the shared base.

## 2. Proof that completing the earlier blocks is sufficient

Induct first on the ordered source components: their earlier final representatives already match every tree of height at most their demand. Within the present component use induction on tree height, simultaneously at every available copy with level at least that height. At the leaf all profiles equal one.

For a nonleaf tree of height \(h\le k\) each child u has height at most \(h-1\). In the new stage's application to that child column, the terms outside C in (2) use earlier final representatives with \(d_j\ge d_i-1\ge k-1\), so their profiles are exact at u. The terms inside C use level \(k-1\), and the new diagonal uses the current level's smaller-height child, all covered by the height induction. Hence their result is
\[
   \sum_{j\notin C}a_{ij}\Phi_u(A)_j
   +\sum_{j\in C}a_{ij}\Phi_u(A)_j
   -\gamma\Phi_u(A)_i+\gamma\Phi_u(A)_i
   =(A\Phi_u(A))_i .
\]
Multiplying over root child occurrences proves the copy's equality through height k. For a matching-diagonal singleton the same smaller-height induction works on its one stage through the entire demand \(d_i\), with no own previous copy: its diagonal coefficient is the original one. This justifies the sharing of all its conceptual levels. At every nonzero output stage the demand is H; the elementary weights of the lift therefore agree through height H.

As in the parent theorem, one can additionally share equal strict coefficient rows after aggregating already shared predecessor indices (and require equal clocks for independent-clock colored trees). Row sums still equal the original \(c_i=(A\mathbf1)_i\) at every non-base conceptual stage, because the added and subtracted common diagonal terms cancel. The nonnegative-clock and output-weight guards and the strict tap count from the parent theorem are unchanged. The same proof applies to state-root colored trees with terminal time leaves by assigning each copy its original independent clock and checking that clock in the sharing key.

**Tradeoff with the earlier depth bound.** All strict edges of (2) go to an earlier component or to a previous layer within the component. A path can traverse several components, each with its own layers. Unlike the all-stage layerwise construction, this bound need not produce strict dependency depth at most H. The resulting stage-count upper bound is smaller, but it does not supersede the depth guarantee. In a shared implementation either construction may have more coincident rows; one may use whichever is smaller when only the number of stages matters.

## 3. Genuine stage savings, not a repeated ordinary-order theorem

For example consider a four-stage lower triangular source with prescribed target gamma=1,
\[
 A=\begin{pmatrix}
       1&0&0&0\\
       2&1&0&0\\
       0&3&1&0\\
       0&0&4&1
    \end{pmatrix},\qquad b_i=1/4 .
\]
All source diagonals match. At H=2 all demands are two. The earlier all-layer shared construction has six stages: the base, three different first-layer strict taps, and two new second-layer strict rows. The component construction has four stages after reusing the base for the first stage, namely the original four-stage chain. Both match the requested profiles, but the latter has depth three. This exhibits strict improvement even relative to the earlier rule for sharing identical rows, while showing why the depth tradeoff must be stated. The varying-diagonal example in the replay has the same off-diagonal taps but diagonals (0, 1, −1, 1); with target 1 and H=3, the earlier shared construction has 13 stages, the new construction has nine. Thus the improvement is not confined to sources already in the desired class.

The one-stage sharp replication bound is already stronger in the parent theorem's ring form: H+1 stages are necessary when \((a-\gamma)^H\ne0\), by the shifted chain moment. No new one-stage argument is needed. Ordinary exact-order attainment with a prescribed common diagonal and its radix-ceiling corollary were also established separately; the narrower stage count here is for replicating a *given* source, not improving the existing unrestricted order-only construction.

## 4. Exact replay

Run `node verify-block-lift.js` in this supplement directory. It verifies the SHA256 of the parent `../verify.js` and reuses its exact ring and tree recursion.

Across sixteen fully triangular, block-cyclic, permuted, composite-ring, and independent-clock cases, the new construction passed 16,931 eligible stage-coordinate and 2,238 output-coordinate checks, including 14,606 at orders above the ordinary finite grade cutoff, and 230 clock checks. Fourteen cases have strictly fewer actual shared stages than the earlier shared layerwise algorithm; the two trivial zero-height/zero-output controls tie. The full cyclic-block DAG example uses fourteen stages versus seventeen in the earlier shared construction, with height five. The receipt includes both count bounds, actual counts, and dependency depths; the increased depths are intentional.

These are raw-profile identities over the rings, not minimum ordinary-order stage claims or Lean-native compilation.
