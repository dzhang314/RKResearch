# Finite-prefix realization from a finite tree–stump algebra

The [complete-series criterion](../rk-tree-stump-existence/README.md) requires a split coordinate algebra, whereas the [rank-two example](../rk-tree-stump-finite-prefix/README.md) shows that finite prefixes of a nonsplit algebra can require unbounded width. There is nevertheless a quantitative general construction, polynomial in the prefix length at fixed algebra dimension, and linear for unrestricted RK over infinite perfect fields.

Let \(B\) be a finite-dimensional, nonzero, commutative unital algebra over a field \(K\), with a linear extension operator \(D:B\to B\) and linear output \(\lambda:B\to K\). Evaluate trees by sending the leaf to \(1_B\), extension to \(D\), and rooted sum to multiplication. Prescribe the elementary weight \(\lambda(w_t)\), where \(w_t\) is this evaluation. In particular this applies to the finite quotient by the kernel of the complete tree–stump pairing whenever that quotient is an algebra with these inherited operations, whether or not it splits.

## 1. A construction from polynomial evaluation

Choose a basis \(1_B,u_1,\ldots,u_k\) for the subspace \(K1_B+D(B)\). Let \(e:K[X_1,\ldots,X_k]\to B\) be evaluation at the \(u_j\). Each \(D v\) has affine-linear coordinates, defining an affine polynomial \(d_v(X)\) with \(e(d_v)=Dv\). Define scalar polynomials recursively by
\[
P_\bullet=1,\qquad P_{[t_1,\ldots,t_m]}=\prod_{j=1}^m d_{e(P_{t_j})}.
\tag{1}
\]
Then \(e(P_t)=w_t\), and \(\deg P_t\le |t|-1\), by induction.

**Sampling lemma.** Suppose the restriction of \(e\) to polynomials of degree at most \(q\) factors through evaluations at \(N_q\) points of \(K^k\). Thus there is a linear reconstruction \(E_q:K^{N_q}\to B\) returning \(e(P)\) from its sampled values. Let \(X_q:B\to K^{N_q}\) sample the affine polynomials \(d_v\) at these points.

- With \(q=p-1\), use \(A=X_qE_q\) and \(\mathbf b^{\mathsf T}=\lambda E_q\). For every tree of order \(\le p\), its Butcher weight vector is the sampled \(P_t\), by the ordinary tree recursion and (1). Its elementary weight is the prescribed one.
- For ERK, use layers \(q=0,\ldots,p-1\), with \(N_q\) rows in each. The first layer has all-zero rows; for every later layer the block from the immediately preceding layer is \(X_qE_{q-1}\), with every other block zero. By induction on the layer, the rows of layer \(q\) give the sampled \(P_t\) for every tree of order \(\le q+1\). All branches are evaluated in the preceding layer. Use output \(\lambda E_{p-1}\) supported on the last layer.

Thus the stage costs are \(N_{p-1}\) for unrestricted RK and \(\sum_{q=0}^{p-1}N_q\) for ERK (and hence DIRK). No diagonal structure for the unrestricted construction is asserted.

## 2. A polynomial bound over any sufficiently large field

If \(|K|\ge p\), choose distinct scalars \(a_0,\ldots,a_{p-1}\). For degree \(q\le p-1\) sample the simplex grid
\[
(a_{\alpha_1},\ldots,a_{\alpha_k}),\qquad \alpha_j\ge0,\quad |\alpha|\le q.
\]
The multivariate Newton basis \(\prod_j\prod_{i<\beta_j}(X_j-a_i)\) over the same index set has a triangular evaluation matrix (order by total degree) with nonzero diagonal. Hence interpolation recovers the entire degree-\(q\) polynomial. The lemma gives
\[
\boxed{s_{\rm RK}\le \binom{p-1+k}{k},\qquad
s_{\rm ERK}\le\binom{p+k}{k+1}.}
\]
Here \(k=\dim(K1_B+D(B))-1\le\dim B-1\). Zero extension corresponds to \(k=0\); the proof still applies. The bound depends on the dimension of the extension image rather than the number of trees. More generally, if all elements of \(D(B)\) are expressible as polynomials of degree \(h\) in \(k'\) fixed generators, choose a linear section for these expressions and replace the degree \(q\) by \(hq\) in the construction.

## 3. Linear unrestricted width at fixed algebra over infinite perfect fields

**Theorem.** For a fixed finite-dimensional algebra \(B\) and linear maps \(D,\lambda\) as above, over an infinite perfect field, all prescribed elementary weights through order \(p\) admit an unrestricted RK realization using \(O_B(p)\) stages, and an ERK realization using \(O_B(p^2)\) stages. The constants may depend on \(B\) and the selected generators, but not on \(p\) or the number of rooted trees.

**Proof.** Choose a finite separable splitting field \(L/K\) for the finite product of residue fields of \(B\). Then \(B_L=B\otimes_K L\) is a product of local finite-dimensional \(L\)-algebras with residue field \(L\). Write \(d=\dim_K B\); each local maximal ideal has \(d\)-th power zero (the strict descending chain of nonzero powers stops in at most the local dimension, by Nakayama's lemma). In each local factor the images of the generators have form \(u_j=v_j+n_j\), with \(v_j\in L\) and \(n_j\) nilpotent. The evaluation of \(P\) there depends only on the Taylor coefficients in \(P(v+Z)\) of total degree \(<d\). These are formal coefficients (no factorial division).

Choose finitely many directions \(w\in L^k\) at which evaluation is injective on polynomials of total degree \(<d\), for example a simplex grid. Each homogeneous component of the Taylor expansion is recoverable from the coefficients of \(P(v+Tw)\bmod T^d\) in these directions. Substituting the nilpotent \(n_j\) then recovers \(P(u)\) in the local factor.

It remains to sample at points in \(K^k\), not \(L^k\). Write \(L=K(\theta)\) by the primitive element theorem and let \(m\) be its minimal polynomial of degree \(h\). The substitution \(z\mapsto\theta+T\) induces an isomorphism
\[
K[z]/(m^d)\ \cong\ L[T]/(T^d).
\tag{2}
\]
Indeed, \(m(\theta+T)\) has vanishing constant and nonzero linear coefficient by separability. Repeated division by \(m\) proves that a polynomial not divisible by \(m^d\) cannot vanish to order \(d\) at \(\theta\); the two spaces have dimension \(hd\). For each point \(v\) and direction \(w\), choose \(g_j(z)\) of degree \(<hd\) whose image under (2) is \(v_j+Tw_j\). Interpolate the univariate polynomial \(P(g_1(z),\ldots,g_k(z))\) at \((hd-1)q+1\) distinct elements of \(K\) for \(\deg P\le q\). The interpolant, reduced by (2), yields the required directional Taylor coefficients. All original samples evaluate \(P\) at points in \(K^k\).

If there are \(r\) local factors, the simplex grid of directions uses at most \(M=\binom{d-1+k}{k}\) points per factor. Thus one can take
\[
N_q\le r M\big((hd-1)q+1\big),
\]
with the letters \(h,d\) denoting the splitting-field degree and algebra dimension. The resulting explicit bounds are
\[
s_{\rm RK}\le rM\big((hd-1)(p-1)+1\big),\qquad
s_{\rm ERK}\le rM\left((hd-1)\frac{p(p-1)}2+p\right).
\]
These constants are deliberately coarse. Finally use any fixed \(K\)-linear retraction \(B_L\to B\) which is the identity on \(B\); the reconstructed value for polynomials over \(K\) already lies in \(B\). This supplies the sampling lemma with \(N_q=O_B(q+1)\). Applying it to the unrestricted and layered explicit constructions proves the theorem. For a monogenic algebra no splitting argument is needed: express the generators as polynomials in a single generator and interpolate on that line. In a split local algebra the curves may themselves be affine lines.

These are upper bounds for *prescribed* elementary-weight series with a finite algebraic model, not new upper bounds for classical RK accuracy order. In particular, the exact flow's full elementary-weight series need not have finite tree–stump rank. The results clarify how much finite-width approximation is possible even in the presence of a complete-series algebraic obstruction.

## Reproduction

The proof is written, not Lean-certified. Exact replay verifies 458 actual tree-weight assertions and interpolation on the complete monomial basis at every layer, including the split algebra Q[x,y]/(x²,y²) and the nonsplit algebra Q[θ,ε,δ]/(θ²−2,ε²,εδ,δ²). The extension and output maps have signed rational entries and are not tailored to the fixtures. See `replay.py` and `replay.expected.txt`.
