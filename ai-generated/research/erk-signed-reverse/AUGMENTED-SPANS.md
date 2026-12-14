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

## Which coefficient rings preserve an order condition?

Keep the **integer span** of each grade instead of its rational span.
The same bilinear recurrence applies over \(\mathbb Z\). Use
Euclidean row operations without dividing by the content of a row:
such a division can erase an obstruction in positive characteristic.

For fixed \(A,\mathbf b\), take the gcd of the values of
\(n(D\mathbf b)^{\mathsf T}\!\mathbf v-D\alpha\) on the integer
generators at grade \(n\). In any nonzero commutative ring inverting
\(D\), every order condition at that grade holds if and only if
this gcd is zero in the ring. There is no field or reducedness
assumption. Taking the gcd across grades gives the analogous
criterion for order at least \(p\).

If one checked tree gives a nonzero scaled defect, the unknown gcd
divides it. Strip primes dividing \(D\) from that defect to obtain
a modulus \(m\). Run the recurrence modulo \(m\), and take the gcd
of \(m\) and the final generator values. This computes the same
ideal after inverting \(D\), without factoring the witness.
The argument also works starting from the gcd of several checked
defects. Use `--complete-defect` on a literal to fall back to
this test if ordinary witnesses do not prove exact order.
If all supplied defects vanish, the fallback uses integer spans.

The [checker regression](check_integral_span.py) compares both
versions with exhaustive enumeration. One fixture has zero tall
and bushy defects at grade four but a unit ideal after inverting 6.
Another has grade-three ideal \((25)\) after inverting 6: order
three holds modulo 5 and 25, but not modulo 125.

The integer spans also retain the information necessary for a
fixed-\(A\) existence question. If \(D\) clears \(A\) and
\(\mathbf b\) is unknown, impose \(n\mathbf v^{\mathsf T}\mathbf b
=\alpha\) for each integer generator at each relevant grade.
Smith reduction of the resulting integer system uses only
invertible row and column operations over every target ring.
Its diagonal equations test divisibility in the target ring,
where a rank test over a field would lose that information.
