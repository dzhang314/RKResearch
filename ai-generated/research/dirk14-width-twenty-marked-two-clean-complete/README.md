# The real marked width-20 DIRK14 chart has at most one nonterminal weighted clean row

**Scoped theorem.** Let the original tableau be real, ordinary lower triangular, of physical width 20 and order 14, with \(b_s\ne0\), \(c_s=1\), and genuine ordinary ranks \(e_6=13,\ e_7=15,\ e_{11}=19\). For a nonzero generator \(\mathbf q\) of the actual \(\operatorname{Ann} E_{11}\), call a row clean if \(b_i\ne0\) and \(q_i=0\). Excluding the terminal, there is at most one such physical row. Neither signs of the weights nor nonzero diagonal entries are assumed. This does not exclude the marked zero-clean or one-clean cases, or other width-20 rank tuples.

Use grade equal to rooted-tree order minus one and the true order-preserving terminal-normalized representative throughout. Its preserved data and ranks are those in the [terminal mark proof](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md). The zero-\(q\)-pool part of the marked flag is excluded by the [causal projection](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md), and every remaining candidate satisfies \(C(2)\) by the [non-\(C(2)\) exclusion](../dirk14-width-twenty-marked-live-nonc2-complete/README.md). The [live label cap](../dirk14-width-twenty-marked-live-q-label-cap/README.md) then gives between thirteen and fifteen actual dirty numerical labels, and at most two nonterminal weighted clean rows. At exactly two those rows are the literal initial origin and one proper fixed Lobatto root.

## The original two-clean cases and their exclusions

Suppose there are exactly two nonterminal weighted clean rows. Categorize each of the nineteen nonterminal rows as dirty (\(q_i\ne0\)), weighted clean, or a literal joint-zero ghost. The [fifth-rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) pays at least three literal ghost axes in the two-clean case. Hence there are at most fourteen dirty physical rows. Since every dirty numerical label is represented at one of those rows, the following are the exhaustive possibilities:

| Actual dirty labels | Dirty physical rows | Literal ghost axes |
| --- | --- | --- |
| 13 | 13 | 4 |
| 13 | 14 | 3 |
| 14 | 14 | 3 |

Each of these counts signed physical rows and allows repeated numerical abscissae wherever the labels permit.

* **Thirteen singleton dirties, four ghosts.** The fifth-rank dispatch excludes both \(f_5=5\) and the literal four-axis \(F_5=K\) case. Its remaining alternatives are \(F_5\subset K\) with \(f_5=3\), or a genuine visible fifth head with \(f_5=4\) and three silent dimensions in \(K\). The [early](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-early-clean-exclusion/README.md) and [late](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-late-exclusion/README.md) primitive arguments exhaust the silent case by the exact chronology of the proper clean. The [fixed-head cubic proof](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md) excludes the visible case without assuming the missing fourth ghost is already pure in grade five.
* **Thirteen labels, fourteen dirty rows, three ghosts.** There is exactly one physical dirty pair. The [pair reduction](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-pair-reduction/README.md) either excludes it with its original invariant core, or re-earns the exact nonzero numerical pool and same-clock equal-profile hypotheses of the true order-preserving shear. Its shear transfers to the just-excluded four-ghost singleton **visible fifth head** case, preserving both weighted clean rows and all needed true ranks. This is not an unproved deletion of an opposite-weight pair.
* **Fourteen singleton dirties, three ghosts.** This is precisely the [fourteen-label two-clean exclusion](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-exclusion/README.md), including both clean endpoint arrangements in its actual chronology.

This exhausts the two-clean case of the original stated rank tuple. No transfer to an unmarked terminal, a different rank tuple, or the zero- and one-clean live chart is asserted. The unrestricted real DIRK14 interval is still 20–21.

## Replay

The replay checks the physical count ledger and verifies every exact endpoint manifest invoked in this dispatcher. It composes mathematical exclusions already proven under their stated premises, and is not a new standalone Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
