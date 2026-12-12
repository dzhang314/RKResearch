# Exclude the complete low last-double rank tuple

## Theorem

There is no original real ordinary lower triangular width-twenty
Runge–Kutta tableau of order fourteen whose genuine ordinary stage
ranks are
\[
              (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
                         =(12,14,15,16,17,19,20).
\]
No assumption on diagonal nonvanishing, raw weight signs, or
numerical clock ordering is made. This is the full indicated
last-double tuple, not the other positions for a double gain
or an unrestricted 21-stage lower bound.

## Exact ingress and the only three local-core shapes

The shared original rank ingress gives \(f_3=1,\ f_6=5\) and strict
growth of the pure spaces through \(F_6\). In particular
\(f_5=3\) or \(4\). The original \(D_1=0\) follows from full
\(E_{12}\). Use the original single-exit argument in §1 of the
pinned regular proof **before** its cyclic specialization:
\(M_3=\operatorname{Ann}E_{10}\) is not clock-invariant.
The genuine advance \(C M_3\subset M_4\), with dimensions
three and four, therefore gives a one-dimensional clock exit.

For completeness, put
\(W_j=\{x:C^i x\in M_3,\ 0\le i\le j\}\), \(W_0=M_3\).
The first drop is one by that exit. For \(j\ge1\), multiplication
by \(C\) injects \(W_j/W_{j+1}\) into \(W_{j-1}/W_j\):
it maps \(W_j\) into \(W_{j-1}\), with preimage of \(W_j\)
exactly \(W_{j+1}\). Thus every further drop is at most one.
As soon as a drop is zero the common space is invariant.
The stable space \(L\) is the largest invariant subspace
contained in \(M_3\), since any such subspace lies in all
the \(W_j\). Its dimension is \(k=0,1,2\). It is clock-local
as a sum of the eigenspaces obtained by the real diagonal
clock's spectral projectors.

Put \(r=3-k\). Choose \(\xi\in W_{r-1}\setminus L\),
orthogonalizing against \(L\) (which lies in every \(W_j\)).
The \(r\) vectors \(\xi,C\xi,\ldots,C^{r-1}\xi\)
are independent modulo \(L\). A first dependence would make
the span of the earlier iterates together with \(L\) into
a strictly larger invariant subspace within \(M_3\).
This would contradict maximality of \(L\). Therefore the
actual representation is
\[
                         M_3=L+\xi\mathcal P_{r-1}(C),
                      \qquad \xi\perp L .
\]
No cyclic, locality or nonzero-pool hypothesis was made in
obtaining this classification.

## Exhaust the actual branches

* \(k=0\) is the complete cyclic last-double exclusion.
* \(k=1\) is the complete one-local-line exclusion.
* \(k=2\) has \(M_3=L+\mathbb R\xi\). Since
  \(M_3\subset M_7\), its support is either strictly extended
  in \(M_7\) or equal to its support. Strict extension is
  excluded by the complete two-local strict-support proof.
  Equal support is split by the actual \(f_5=3\) or \(4\),
  and each exact branch is the corresponding complete
  equal-support exclusion. These last two leaves already
  exhaust their signed-pool and ordinary-mark distinctions.

These disjoint core ranks and support/fifth branches exhaust
the actual tuple. See `PINNED.tsv`; a written join of verified
proofs, with no new arithmetic or Lean execution.
