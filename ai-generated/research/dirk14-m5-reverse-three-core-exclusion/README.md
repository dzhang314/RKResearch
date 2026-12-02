# Real DIRK14 width 19, the M₅ double gain cannot have three reverse local axes

Use the real C(2), full-E₁₁, literal terminal-one width-19 double-gain shape
\[
 \dim E_7,\ldots,\dim E_{11}=(14,15,17,18,19),
 \qquad \dim M_3,\ldots,\dim M_7^0=(1,2,4,5,6).
\]
The grade and true reflected conventions are those of the [reverse one-escape proof](../dirk14-m4-cubic-hiding/README.md), §1, under the same true endpoint and signed scalar assumptions. In particular \(M_j=\operatorname{Ann}E_{13-j}\) in actual reverse physical order, \(M_7^0\) cuts out the literal first reversed coordinate, and \(Y=\operatorname{diag}(y)\) with \(y=1-c\). The real reverse invariant core \(U\) is the maximal \(Y\)-invariant subspace of \(M_6\). This packet excludes \(k=\dim U=3\), not \(k=1,2\). The separate \(k=0\) case is not treated here. There is no global stage-number change.

## 1. The normal form uses no lower \(M_4\) rank-three assumption

The two noninvariance arguments for \(M_6\) and \(M_7^0\), their three-detector outgoing rank bound \(k\le3\), and the real symmetric one-escape normal form in §1 of the canonical reverse proof apply here as stated. They only use the last dimensions \(5,6\), true primitive errors at degree six, the scalar output exactness, and nonzero pooled ordinary weights at three nonzero numerical labels. For that last assertion, a scalar square of the anchored hull of at most two nonzero labels would contradict the positive real integral. At all physical rows of a clock with nonzero pooled ordinary output, the \(b\)-column cannot match an invariant subspace annihilating the unit. Earliest detection by restriction to physical prefixes is therefore valid for signed as well as positive individual weights.

Assume \(k=3\). The normal form and immediate backward cap now give
\[
 M_5=U\oplus\mathbb Rq,\qquad
 M_6=U\oplus q\mathcal P_1(y),\qquad
 M_7^0=U\oplus q\mathcal P_2(y).
\]
For the first equality, the cap \(M_5\subset U+\mathbb Rq\) is obtained by comparing \(M_5,YM_5\subset M_6\) on at least four distinct \(q\)-supported numerical labels, and both spaces have dimension four. The reverse \(M_4\) here is only two-dimensional; no identification of it with \(U\) is needed.

## 2. The true weighted quotient satisfies the verified signed grade-five bank

Work with the literal reversed transpose \(N\) and the true reversed \(b\)-column \(v\), without dividing by weights. Within each \(Y\)-block quotient by \(U\) using its earliest chronological pivots. Write \(\pi,E,Q=I-E\pi\) for cancellation/deletion, zero-insertion and the removed projection, respectively; \(N'=\pi N E\) is lower triangular. \(Q\) has image \(U\) and \(\pi\) commutes with clocks. Write \(\beta=\pi v,\ W=\pi q\ne0\). The full sum of \(\pi z\) equals the full sum of \(z\) for every column, because the change before deleting zero pivot values was a member of \(U\), which annihilates \(1\). This also holds with every scalar polynomial in \(y\). In particular \(\sum \beta_i P(y_i)=\int P\) through degree 13 with signed, possibly vanishing physical base values.

A true scalar degree-\(m\) primitive error is in \(M_{m+1}\) by integration by parts; all these errors through grade seven have zero first reverse coordinate. The true \(N\) and \(Y\) advance the flagged spaces by one, with terminal-zero support preserved. Hence, for \(m=5,6\), \(\deg P\le m,\ \deg R\le m-5\),
\[
       N'(\beta P-WR)-\beta JP \in W\mathcal P_{m-4}.
\]
Indeed \(qR\) is in \(M_m\) by the displayed band, so the original primitive error fits \(M_{m+1}\). The quotient correction \(-\pi NQ\) is in \(\pi M_6=W\mathcal P_1\), since \(U\subset M_5\). Similarly the genuine weighted commutator \(K_N=YN-NY-N^2\) on \(vP\), \(\deg P\le5\), belongs to \(M_7^0\), since \(yJ-Jy=J^2\). Its quotient corrections are
\[
       K_{N'}\pi-\pi K_N
          =\pi(-YNQ+NQY+NQN+N^2Q-NQNQ).
\]
The one- and two-advance images again lie in \(M_7^0\). Thus
\[
                 K_{N'}(\beta P)\in W\mathcal P_2
                              \qquad(\deg P\le5).
\]
No assertion about a normalized reversed RK method is used.

This is exactly the **signed single-head grade-five bank** in [the previously verified five-debut argument](../dirk14-m4-forward-core-at-most-two/README.md), §3. That argument is a statement about these three numerical ingredients: scalar base exactness, a lower triangular matrix, and the displayed primitive/commutator inclusions. It includes head-only rows and repeated-clock ratio disagreements without folding them. There are at least five distinct nonzero scalar-base clocks here: otherwise the square of the hull including zero and those at most four clocks would violate the true degree-ten scalar integral. The signed five-debut proof therefore contradicts the displayed actual bank. This proves \(k\le2\) for the specified reverse M₅ double-gain shape.

The note is a mathematical transfer; the linked floating-free scalar replay and stock Lean determinant checks of the five-debut proof are reused without recomputation of any tableau.


## Cold-public inputs and replay

This restoration preserves the signed quotient argument; it removes
one optional link to a different rank branch and adds the canonical
public inputs below. In the primitive expression, terminal-zero
\(M_7^0\), rather than all of \(M_7\), is used for the endpoint \(m=6\).
The first reverse origin is retained because \(U\) vanishes there.
To see explicitly that the signed five-debut argument is applicable,
at most four distinct nonzero labels with any \(\beta\)-live row,
even if all their numerical pools vanished, would be contradicted
by the square of \(y\) times their full hull, of degree at most ten.
The weighted bank requires no preliminary exact degree-one/two
read after quotienting. Its only comparisons with \(W/\beta\) are
at actual scalar-live coordinates.

```sh
sha256sum -c SHA256SUMS
bash replay.sh
```

Both public source manifests and their bytes are checked. The added
stdlib replay verifies the exact quotient/commutator expansion on
nonadjacent repeated clock blocks and the grade-five/six ledger;
it is a diagnostic, not an exhaustive matrix computation. The
linked five-debut proof's scalar determinant has its own Lean receipt.
No Lean run or new native tableau theorem is claimed in this packet.
