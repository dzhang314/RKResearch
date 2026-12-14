# Check every rooted-tree order condition without listing the trees

For a rational tableau, it suffices to check at most \(s+1\) vectors
per order, where \(s\) is the number of stages. The vectors come from
exact basis reduction, not from selecting a small sample of trees.

Let \(D\) be the common denominator of \(A\) and \(\mathbf b\).
For a tree \(t\) of order \(n\), define
\[
  \mathbf x_t\coloneqq
  D^{n-1}\left(\frac{t!}{n}\boldsymbol\Phi_t(A),\,1\right).
  \tag{1}
\]
Here \(t!/n\) is the product of the factorials of the root's
branches. The extra coordinate lets us write the normalized order
condition as one homogeneous linear equation:
\[
  n(D\mathbf b)^{\mathsf T}\!\mathbf v = D\alpha,
  \qquad (\mathbf v,\alpha)=\mathbf x_t .
  \tag{2}
\]
The vectors in (1) have integer coordinates. Equation (2) is equivalent
to the usual rooted-tree condition after dividing by \(D^n\) over the
rationals. Once checked, the equality also holds in the localization
\(\mathbb Z[1/D]\), and hence in every commutative ring inverting \(D\).

If \(t\mathbin{\triangleleft}u\) attaches \(u\) as an additional
branch of the root of \(t\), its vector is
\[
  \mathbf x_{t\mathbin{\triangleleft}u}
   =\bigl(\mathbf v\odot(|u|(DA)\mathbf w),\;D\alpha\beta\bigr),
  \qquad
  (\mathbf v,\alpha)=\mathbf x_t,\quad(\mathbf w,\beta)=\mathbf x_u .
  \tag{3}
\]
The stage weight vector of the new tree is the entrywise product of
the old stage weight vector and \(A\boldsymbol\Phi_u(A)\);
the new root's branch factorial product acquires just the factor
\(u!\). This is the same normalized Butcher-product identity used in
the [Lean sufficient-flags proof](../../lean/RKCert/ReviewedNative/SufficientGradedFlags.lean).

Every nontrivial rooted tree is obtained by attaching a branch, so
(3) gives the exact span at order \(n\) from the basis pairs at
orders \(a,b\) with \(a+b=n\). Bilinearity is what allows replacing
trees by bases. Start with the all-ones augmented vector at order
one, and check (2) on each basis. The
[verifier](augmented_span.py) computes the bases over \(\mathbb Q\)
using integer cross-multiplication and removes common factors
along the way. For each order it tries at most \((n-1)(s+1)^2\)
basis pairs. This counts candidate pairs, not bit operations.
Unlike the proof of order, failure of the next order must survive
the intended coefficient changes; the literal verifier checks those
witnesses separately.

Use `verify.py --span` in place of `--all` for an exact
verification without tree enumeration. Both modes independently
pass for the 38-stage order-15 tableau; the span replay also checks
all the order conditions of the [order-16 tableaux](FACTORIAL-ORDER-16.md).
The Python span verifier is not a Lean proof.
