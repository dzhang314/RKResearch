# Guarded zero of the actual rough-\(w\) chain8 paired gate

In the
[rough-\(w\) four-cardinal order-eleven reduction](../erk12-f15-rough-w-four-cardinal-order11-gate),
the true \(E_2\) gate is now **exactly paid** at a
regular real point, together with the original three
low equations and the independent safe bush-eight
condition. This is a scoped continuation,
**not** an order-eleven tableau or a stage-bound change.
Three original reduced equations still fail, including
the genuine next raw \(w\) tests. The new point is on
the same selected radical formula; no claim is made
of a certified regular path joining the two points.

## 1. Steering the actual chain, without mistaking its coefficient for a root

At the preceding regular safe fibre, the true marked
size-eleven comparison on the original size-eight
chain is exactly
\[
      p_8(\mathrm{chain}_7)\,E_2,\qquad
      p_8(t)=[X^8]D\Phi_{t,\mathrm{old}} .
\]
This is because the earlier physical second-adjoint
pair reads \(V(q_t)+p_8 R\) on the actual unary,
and the lower columns and high \(r_0,r_1\) are
killed by the prescribed \(\mathcal B\) read.
The genuine F9 chain through size six, together with
the two original \(x,y\) evaluations, independently
gives \(p_8(\mathrm{chain}_7)\). The replay checks
this against the literal original old-chain decoder.
At the starting point \(p_8\approx-20.78466\).

Outward implicit differentiation on the already paid
three low equations with the exact safe quadratic
retained now distinguishes the two effects.
Increasing \(z\) initially reduces the displayed
product (derivative about \(-1.43949\cdot10^{-4}\))
but **worsens** \(E_2\) itself (derivative about
\(-1.58088\cdot10^{-6}\)), because the actual
\(p_8\) also moves. The four outstanding quantities
have an invertible projected minor on the free
\((u,h,e,z)\) coordinates of the paid manifold.
This provides local independent directions, not a
certificate of a finite common zero. A search based
on the displayed chain product alone is insufficient.

## 2. The exact tap-independent expression for \(E_2\)

Use the original notation of the eight-gate reduction.
Let
\[
  G=I_X\bigl(K_5(X)(X-h)(X-e)\bigr),\quad
  P_\star=K_9/(X-w),\quad G_\star=\operatorname{rem}_{K_9}I_XP_\star,
  \quad Z=z+h+e+k .
\]
The \(h,e\) tap frequencies are killed by \(P_2-(h+e)P_1+heP_0=G\).
Since \(\mathcal C(L_i)=0\) for \(i=0,1,2\), the actual
\(k_z\) coefficient obeys
\[
 (z-h)(z-e)k_z\mathcal C(C_w)=\mathcal C(G).
\]
Likewise, the actual \(\mathcal B(L_0)=\mathcal B(L_1)=0\)
identities give the corresponding relation at degree two.
The \(h,e\) paired cancellation at degree three and
the definition of \(r_*\) now give exactly
\[
 E_2=\mathcal B(G_\star)
       + Z\left(\mathcal B(G)
               -\frac{\mathcal B(C_w)}{\mathcal C(C_w)}
                   \mathcal C(G)\right)+\rho R .
\]
Indeed \(G_\star=P_3-(h+e+z)P_2+(he+hz+ez)P_1-hezP_0\)
kills all three real tap frequencies, including \(z\).
The correction \(R=(K_9(a)/9,K_9(b)/9-(N_{\rm raw})_{b,a}v_a)\)
is the actual pair of the old remainder and literal \(b\leftarrow a\)
tap. It cannot be replaced by a continuous or virtual moment.
Only the already guarded \(\mathcal C(C_w)\) is divided in the
additional formula. The other actual high tap systems must still
be nonsingular for the reconstructed rows, and are outward guarded.

## 3. Certified finite point and original comparisons

The chosen four-dimensional real contraction solves the
original three low equations and this exact \(E_2\) expression.
The same nonnegative discriminant branch of the original
quadratic pays the fourth safe constraint identically;
that branch is now strictly positive and separated from its
other radical root. Its retained guards, original old x/y
rank and causal physical feature pivots are checked outward.
The maximum-norm box has radius \(10^{-98}\), center move
\(<10^{-139}\), and contraction bound \(<10^{-58}\).
The actual clock separation is \(>.0058\). In particular
the original uneliminated \(E_2\) vanishes without a
normalization collapse: \(p_8(\mathrm{chain}_7)\) is now
positive, near \(0.22487134445\).

The true original strict nineteen-stage rows are then
reconstructed without eliminating a physical coordinate.
The independent leaf-graft/scalar and multiset/vector
recursions verify every one of the 200 original
\(d_2\) marked comparisons through size-eight inputs,
not merely the chain. The true safe size-eight bush
unary still passes the \(w\) test. These equalities
follow algebraically from the three true \(\mathcal C\)
zeros, the first two \(\mathcal B\) zeros, and the
mixed \(E_2\) zero; the outward checks independently
verify the physical evaluation and guard correspondence.

Three other original reduced gates remain separated
from zero. The same actual recursions separate 48
remaining raw-\(w\) \(d_1\) marked failures at size
eleven; the first by the tree encoding is based on
the size-eight chain and has defect
\(-2.321192583032629711651\cdot10^{-9}\).
Thus the paid paired chain gate is not a substitute
for the next ordinary order conditions.

## Replay

Python 3, SymPy and python-flint. For out-of-tree
replay set RK_RESEARCH_DIR to ai-generated/research
of the canonical checkout with the pinned earlier
packets.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B sensitive.py | cmp - sensitive.log
    python3 -B chain_bound.py | cmp - chain_bound.log
    python3 -B chain_words.py | cmp - chain_words.log
