# A terminal profile gauge: an exact family, not an order-nine deletion

The [unique sink match](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md) identifies an actual earlier stage $j$ and terminal $s$ with identical ordinary rooted profiles through tree order seven. In that strict SDIRK order-nine, width-thirteen, exact depth-seven, ordinary rank-two third-singleton, signed-zero chart, **the terminal output weight may be assigned any nonzero value without changing any elementary weight through tree order fourteen**. This is an exact change of tableau, not a new order-nine method at twelve stages. At order fifteen a particular weight actually changes for every nonidentity parameter.

## First, the general rooted-tree theorem

Over a commutative ring on any finite index set let $j\ne s$ and $a,k$ satisfy $ka=1$ (hence both are units). Define the invertible linear map $T_a$ by leaving all coordinates except $s$ unchanged and setting
$$
 (T_a v)_s=(1-a)v_j+a v_s .
$$
For an arbitrary square RK matrix $A$ and output row $b^\mathsf T$ set $\widetilde A=T_a A T_k$, $\widetilde b^\mathsf T=b^\mathsf T T_k$. This algebraic theorem does **not** require $A$ triangular or $s$ terminal. The lemma concerns elementary weights, not similarity alone: a general stage-coordinate change need not commute with pointwise multiplication.

Suppose $\Phi_t(A)_s=\Phi_t(A)_j$ for every actual rooted tree of order at most $p$. For every tree of order at most $2p$,
$$
 \Phi_t(\widetilde A)=T_a\Phi_t(A),\qquad
 \widetilde b^\mathsf T\Phi_t(\widetilde A)=b^\mathsf T\Phi_t(A).
$$
For the proof, $T_kT_a$ is the identity and $\widetilde A T_a=T_a A$. A product $T_a(vw)=(T_a v)(T_a w)$ holds whenever $v_s=v_j$ or $w_s=w_j$, by expanding its $s$ entry. The ordinary Butcher product has $\Phi_{v\triangleleft w}=\Phi_v\odot(A\Phi_w)$. Its two factors have tree orders $|v|$ and $1+|w|$. If $|v|+|w|\le 2p$ then at least one of those two orders is at most $p$. Thus the original equality at $s,j$ applies to that actual factor. Induction from the constant leaf proves the vector identity; multiplication by the transformed output gives the scalar identity. No division by $2$, by a tree factorial, or by an individual output weight is used.

The module [TerminalProfileGauge.lean](../../lean/RKCert/ReviewedNative/TerminalProfileGauge.lean) proves the statement for the repository's actual `RKResearch.Φ`, including `phi_change`, `elementary_change` and `hasOrder_change` for the actual `HasOrder` predicate. It imports `RKResearch.OrderConditions` rather than reimplementing rooted trees.

## The physical terminal row, including the paired column

On the stated chart put $N=A/\gamma-\mathrm{Id}$, so the entire strict sink column of $N$ is zero. Choose any nonzero $t$ in the original coefficient field and take $a=1/t,\ k=t$. Only the terminal row and two weights change:
$$
 \widetilde N_{si}=N_{ji}+(N_{si}-N_{ji})/t\quad(i<s),\qquad
 \widetilde N_{ss}=0,\qquad
 \widetilde b_s=t b_s,\quad \widetilde b_j=b_j+(1-t)b_s.
$$
In particular $\widetilde N_{sj}=N_{sj}/t$, **not** a blend with the unshifted diagonal. Because $N T_k=N$ for a zero strict terminal column, this is exactly the preceding conjugation applied to $\gamma(\mathrm{Id}+N)$. The first $s-1$ rows and the common nonzero diagonal are unchanged, and the sink clock is unchanged since its old row sum was the paired row sum. All earlier heights stay fixed. Both height-six predecessors have nonzero direct edges to the sink, and the row of $j$ has zero in either such column (its height is at most five). The two edges are therefore divided by $t$, never lost. Every earlier vertex lay on a longest path through one of these height-six vertices, so the exact seven-edge profile and complementary heights persist. Optional shorter skip edges may change.

All physical stage vectors through tree order seven are literally unchanged. Every $R_m=b^\mathsf T N^m$ for $m\ge1$ is unchanged: first check $\widetilde b^\mathsf T\widetilde N=b^\mathsf T N$ by substituting the two weights and the row formula, then note $R_m$ has zero terminal entry for each $m\ge1$. Consequently the terminal signed defect becomes $\widetilde d'=t d'$ while $\widetilde N^\mathsf T\widetilde d'=N^\mathsf T d'$. The signed cubic parameters $\alpha,\eta$ in $bG=\alpha d'+\eta N^\mathsf T d'$ are unchanged (at the two altered weights $G$ equals $\alpha/2$). In particular the normalized tableau still has zero signed first-pair parameter and the same ordinary two-pivot ranks. Alternatively every graded ordinary flag changes by the invertible map $T_a$ through the required orders. This proves the claimed order-nine-preserving parameter family without assuming $b_j\ne0$.

The total mass $\rho=b_j+b_s=-2R_{2,j}$ at the repeated clock is invariant. If $\rho\ne0$, choose $t=\rho/b_s$ to obtain $\widetilde b_j=0,\widetilde b_s=\rho$. If $\rho=0$, normalize instead to $\widetilde b_s=1,\widetilde b_j=-1$. Choosing $t=0$ or taking a singular limit does not delete a stage.

The order-fourteen scope is sharp here. The seven-hop coordinate $N^7\mathbf1$ is supported only on the sink, with $b_s(N^7\mathbf1)_s=\lambda_7\ne0$. The tall tree of order eight has coordinate discrepancy $\Delta=\gamma^7\lambda_7/b_s$ because all shorter powers agree at the two rows. Place **two seven-vertex tall branches** at a common root. Its order is fifteen and its stage vector is $(A^7\mathbf1)^2$. Expanding at $s$ and $j$ gives the exact change $b_s(1/t-1)\Delta^2$, nonzero for $t\ne1$. No claim is made that the original tableau itself had order fourteen.

## What a literal fold keeps, and what it cannot repair

Deleting $s$ and adding its weight to $j$ leaves all earlier stage profiles unchanged, as the sink is not a strict donor. Their matched values give **exactly order seven** to this twelve-stage folded tableau: all weights through order seven are preserved, but its strict seven-hop scalar is zero, unlike the required $\lambda_7\ne0$ at this same diagonal. At tree order eight every branching-root condition still holds, since at least two branches make all individual primitive factors have tree order at most seven. At tree order nine every branching-root condition is preserved except possibly a root with a seven-vertex branch and a leaf; unary roots remain a separate possible discrepancy.

There is no repair leaving the physical twelve rooted jets through tree order seven fixed. The [width-thirteen bilateral census](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md) and [opposite-rank theorem](../sdirk-nine-seven-edge-third-singleton-opposite-rank/README.md) give $\dim E_5=11$, $\dim E_6=12$ for the true ordinary word spaces. Evaluation on the first twelve is injective for both, since the omitted sink duplicates $j$ on them. The restricted $E_6$ is therefore the full space, so the output row paying tests through grade six is unique. The row $(N_{s,:}-N_{j,:})|_{1:12}$ kills $E_5$, since both rows agree on $N E_5\subseteq E_6$. Its stage-twelve entry is nonzero: chronological stage twelve has reverse height one, by its sole possible strict successor and the all-on complementary heights; hence it is a height-six parent of the sink and cannot feed $j$. This row spans the single annihilator of the restricted $E_5$. Deleting that last coordinate leaves independent evaluations at all first eleven sites, and at every shorter prefix. Consequently a strict row modification at any retained stage that preserves its primitive readings on $E_5$ must vanish on every earlier coefficient. These readings are among the retained rooted jets, with common diagonal fixed. This is an interpolation rigidity statement, not the exclusion of some other twelve-stage method by this fold.

## Reproduction

`python3 -Bu direct.py` evaluates all 53,272 non-plane rooted trees through order fourteen on a nonzero common-diagonal integer shadow-chain fixture and two different exact gauges. Its two designated stages first separate at order eight; it also evaluates the sharp fifteen-vertex witness. The fixture is not claimed to have ordinary order nine. `PublicConsumer.lean` imports the general module separately and prints the axiom lists. With the existing repository and mathlib caches available, `bash native.sh LEAN PUBLISHED_LEAN_PATH EMPTY_DIR` uses a fresh overlay, runs the source and importer serially with a thirty-second limit each. The physical rank/graph and chart selection above are source-level deductions from the pinned antecedents, not fully native consequences of the single generic module.
