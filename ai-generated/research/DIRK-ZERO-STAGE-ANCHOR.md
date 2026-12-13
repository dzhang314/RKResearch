# A zero stage sharpens the ordinary DIRK lower bound

Let a lower triangular Runge–Kutta tableau over a nonzero commutative
unital ring have ordinary rooted order \(p\ge28\) and \(s\) stages. Set
\[
 W_0(p)\coloneqq
 \sum_{\substack{k\ge1\\8k^2-2\le p}}(p+4-8k^2).
 \tag{1}
\]
Then \(s\ge W_0(p)+14\). In particular, orders 30, 70, and 256 require
at least **42, 124, and 874** stages, respectively. The bound uses full
rooted order. The [Lean certificate](../lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean)
checks this bound separately from the
[earlier 871-stage theorem](../lean/RKCert/ReviewedNative/DIRKWindowStageBound.lean). Where an earlier lower bound is
stronger, retain it. For example, order 29 still requires 40 stages.

## 1. A zero row pays for one more moment

Work first over a field. For a nonnegative integer \(j\), let \(E_j\)
be the span of the Butcher weight vectors for trees with at most
\(j+1\) vertices. Let \(F_j\) be the span of differences of equal-order
normalized weight vectors for trees in the same size range, where
a normalized weight vector is
\(t!\boldsymbol\Phi_t(A)\). Thus \(F_j\subseteq E_j\).
A polynomial \(f\) of degree at most \(d\) has an evaluation
\(f(C)\mathbf1\) in \(E_d\).

Suppose the tableau has a zero row, not necessarily the first. At
that row the clock is zero, and every nonleaf Butcher weight
vector has entry zero. Consequently, if \(f(C)\mathbf1\in F_j\),
then \(f(0)=0\). Write \(f(x)=xg(x)\).
The tests
\[
 \mathbf b^{\mathsf T}\!C^i f(C)\mathbf1=0,
 \qquad 0\le i<d,
 \tag{2}
\]
follow from order through \(j+d\). The same tests equal
\(\int_0^1 x^{i+1}g(x)\,dx\) by the bush conditions through order
\(2d\). The coefficient matrix is the shifted Cauchy matrix
\(1/(i+\ell+2)\), for \(0\le i,\ell<d\). Its denominators and node
differences are units because the order conditions make \(p!\) a
unit. The matrix is invertible, so \(f=0\). For \(d=0\) this is
just the zero-row evaluation. Thus polynomial evaluations of
degree at most \(d\) are independent modulo \(F_j\) whenever
\(j+d\le p\) and \(2d\le p\).

## 2. Count the forward and backward directions

For a positive integer \(k\), set
\[
 d_k\coloneqq4k^2-1.
 \tag{3}
\]
The [full rooted-tree grade step](../lean/RKCert/ReviewedNative/Chronological/DIRKWindowStep.lean)
uses a polynomial separation argument followed by the
[weak matrix estimate](../lean/RKCert/ReviewedNative/Chronological/LargeWindowDisplacement.lean).
With the shifted separation above, the shared residual proof uses
the separation just established, \(d_k\le j+1\) for the primitive
columns, and \(j+1\le p\) to extend forest-normalized defects. At
these layers \(d_k\ge3\), so \(j+d_k\le p\) also pays for every
tree order through \(j+2\). The two normalizations differ only by
an order-dependent unit there and give the same defect spaces.
The weak argument needs no prescribed first retained row. Thus a width of \(4k^2\) gives
\[
 \dim F_{j+1}-\dim F_j\ge k
 \quad\text{if}\quad
 d_k-1\le j\le p-d_k,\qquad 2d_k\le p .
 \tag{4}
\]
The stronger cut estimate for a strictly lower-triangular
primitive is not used. At each step every contributing positive
index \(k\) is at most \(\dim F_{j+1}-\dim F_j\), so the number
of contributing layers is at most that increment.

Choose \(J\coloneqq p-14\) and count only steps \(j<J\).
A complete layer \(k\) in (4) has \(p+4-8k^2\) steps. Layer 1
loses the 12 steps \(J,\ldots,p-3\), and no higher layer loses
a step because \(d_k\ge15\) for \(k\ge2\). All these increments
start at grade \(j\ge2\). Therefore
\[
 \dim F_J\ge\dim F_2+W_0(p)-12.
 \tag{5}
\]
At that cut degree-14 clock polynomials supply 15 independent
directions modulo \(F_J\), because \(J+14=p\) and \(28\le p\).
The [DIRK backward rank bound](../lean/RKCert/ReviewedNative/DIRKUniform.lean)
at level 12, paid by \(J+12+2=p\), supplies at least 11 independent
rows annihilating \(E_J\). Since the clock directions and \(F_J\)
lie in \(E_J\), the forward and backward dimensions add. The
bound for the tableau with a zero row is
\(s\ge W_0(p)+14+\dim F_2\).

## 3. Use a zero row without assuming one exists

Let
\[
 \mathbf q\coloneqq 2A\mathbf c-C\mathbf c .
 \tag{6}
\]
The normalized three-vertex chain and bush vectors differ by
\(3\mathbf q\), and \(3\) is a unit, so \(\mathbf q\in F_2\).
If \(\mathbf q=0\), its first component is \(a_{11}^2=0\);
over the field the first row is therefore zero.

If \(\mathbf q\ne0\), [append an isolated zero stage](../lean/RKCert/ReviewedNative/StagePadding.lean)
with output weight zero. The stage matrix remains lower triangular,
the original Butcher weight vectors on the old coordinates do not
change, and every elementary output weight is preserved. In
particular the old nonzero quadratic defect remains nonzero on
those coordinates. The augmented tableau then has
\(s+1\ge W_0(p)+14+\dim F_2\ge W_0(p)+15\), and the extra
defect direction pays for the added stage.

Over a nonzero commutative unital ring, reduce the tableau modulo
a maximal ideal, preserving order and lower triangularity. Apply
the field proof to that image, choosing the quadratic-defect
case only after reduction. The stage count itself is unchanged.

At order 256 the five retained layer lengths are
\(240,228,188,132,60\). Their sum is \(848\), and the 15 clock
directions and 11 backward rows give \(848+15+11=874\).

The typed [field and ring examples](../lean/DIRKAnchoredWindowStageBoundAudit.lean)
and the existing 871-stage theorem passed Lean 4.34.1 and 4.36.0.
See the [replay receipt](DIRK-ANCHORED-WINDOW-REPLAY.json) for the exact
proof sources and audit scope.
