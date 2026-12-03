# Rigidity of a pure eighth fed by six uniform trapezoid stages

Keep the actual clean origin, at most six other literal stages
from any number of uniform cumulative trapezoid branches, and
then a clean row of nonzero clock. Each nonempty branch with
step \(a\) has actual consecutive states \(j a\), with the usual
origin and self coefficient \(a/2\), \(a\) on its strictly
earlier same-branch states, and no other taps. The endpoint row's
coefficients, including its own self, are unrestricted real
numbers. The uniform steps may initially be signed, zero or
coincident. Exact stage purity through size eight at this
endpoint forces exactly three nonzero branches of lengths
\(1,2,3\), with normalized steps \(2/3,2/5,2/7\), and the
ordinary zero-self half-terminal extrapolation row. This is only
a rigidity result for the stated uniform-branch inlet, not an
obstruction to arbitrary first-eight old donors.

## Original scalar and marked requirements

Normalize the endpoint to clock \(1\); let its actual self be
\(\sigma\). Each dirty branch coordinate \(x=j a\) has
\(h=x a^2/6,\ g=x a^4/6\) by the literal trapezoid actions.
Exact purity of the endpoint through size eight implies
integration of \(P_6\) and zero actions on \(hP_3,gP_1\):
these are actual rooted defects of size at most seven,
including \(g=6A(ch)-2c^2h\). Origin and pure terminal
have \(h=g=0\). Denote by \(M_{a,k}\) the endpoint's
weighted sum of \(x^k\) over dirty donors belonging to
the group with squared step \(a^2\). For \(k=1,2\),
the true \(h,g\) tests give
\[
  \sum_a a^2 M_{a,k}=\sum_a a^4 M_{a,k}=0,\qquad
  \sum_a M_{a,k}=\frac{1}{k+1}-\sigma .
\]
A zero-step branch contributes nothing here.
If there are at most two distinct nonzero squared step
groups (including coincident signed steps), the two
marked equations make all \(M_{a,k}\) zero for
\(k=1,2\); then \(\sigma=1/2=1/3\), impossible.
This handles the zero/coincident-group strata before
any distinct-squared-step division.

Next suppose there are at most two dirty donor
coordinates with branch index \(j\ge2\). Subtract the
\(hX^2,hX^3\) tests from the \(g,gX\) tests, with their
common factors removed, to give
\[
       \sum_{j\ge2} A_i(1/j^2-1/j^4)x_i^{5+k}=0,
                            \qquad k=0,1.
\]
Here \(A_i\) are the **actual endpoint taps**.
At two distinct nonzero such clocks the two equations
kill both high-index taps, so the \(h\) tests and scalar
moments would require \(\sigma=1/4=1/5\). If instead
all those nonzero clocks give at most one numerical
label \(t\), the scalar moments of degrees \(3,\ldots,6\)
minus the \(h\) tests give a quadrature for \(X^3dX\)
through degree three on \(t,1\), with arbitrary signed
weights. The test \((X-t)^2(X-1)\) has zero evaluations
but strictly negative integral, impossible. With no
high-index nonzero donor the same argument omits that
tap. Thus four or more nonempty nonzero branches
cannot fit (at most six actual stages), even if their
clocks or squared steps collide.

## Three distinct live step squares

Exactly three nonzero branches remain, with distinct
squares \(a^2,b^2,c^2\). Let \(\lambda_a,\lambda_b,\lambda_c\)
be the Lagrange coefficients for evaluation at zero
on those three squares. The first two moment groups are
\(M_{a,1}=e\lambda_a,\ M_{a,2}=(e-1/6)\lambda_a\),
where \(e=1/2-\sigma\), and analogously for \(b,c\).
Each \(\lambda\) is nonzero. Two one-stage branches
would give \(a e=b e=e-1/6\), forcing impossible
equality of their steps (and \(e=0\) is already impossible).
If fewer than six nonzero dirty donors remain, the only
other three-branch pattern has at most two higher
indices and has just been excluded. For six donors
the only remaining splits are \(1+2+3\) and \(2+2+2\).

In the \(2+2+2\) split the recurrence at each two-step
branch is \(M_{a,k+2}=3aM_{a,k+1}-2a^2M_{a,k}\).
If \(e-1/6=0\) then the scalar cubic moment is impossible
because \(\sum_a \lambda_a a^2=0\).
Otherwise the true \(hc^2\) test gives
\(\sum_a\lambda_a a^3=0\), using also
\(\sum_a\lambda_a a^4=0\).
Dividing by the common nonzero \(a^2b^2c^2\) says the
leading coefficient of the interpolation of the
signed values \(a,b,c\) on their squares is zero.
They would solve a single quadratic
\(\alpha+\beta y^2=y\); its coefficient of \(y\) is
nonzero and it cannot have three distinct roots.
Thus this split is impossible, without a sign assumption.

For the \(1+2+3\) split label the step of the respective
length by \(a,b,c\). The single branch gives
\(a e=e-1/6\), so \(a\ne1\),
\(e=1/[6(1-a)]\). Divide each moment by this live \(e\)
and write \(U_k,V_k,W_k\) for the three branch moments.
Then \(U_k=\lambda_a a^{k-1}\), \(V_1=\lambda_b,\ V_2=a\lambda_b\)
and \(V_{k+2}=3bV_{k+1}-2b^2 V_k\).
The scalar degree-three equation fixes
\(W_3=(1/4-\sigma)/e-U_3-V_3\), while
\(W_1=\lambda_c,\ W_2=a\lambda_c\).
The third branch recurrence follows from its actual
nodes \(c,2c,3c\):
\[
     W_{k+3}=6cW_{k+2}-11c^2 W_{k+1}+6c^3 W_k .
\]
Now the true \(hc^2\) and \(hc^3\) equations in order
give, with all denominators guarded,
\[
          b=\frac{a(3a-1)}{6a^2-3a+1},\qquad
          c=\frac{a(3a-1)}{12a^2-9a+3}.
\]
The two quadratic denominators are strictly positive
by their negative discriminants and positive leading
coefficients. The factors \(a,c,3a-1\) removed in
deriving these equations are live: a step is not zero,
and \(3a=1\) would give \(b=0\).
The exact scalar degree-four numerator after these
substitutions is
\[
 -8a^5(a-1)(3a-2)^2(3a-1)\big((3a-1)^2+1\big).
\]
Thus \(a=2/3\), and \(b,c,\sigma\) are \(2/5,2/7,0\).
The branch moments through degrees \(1,2,3\) that
were used uniquely fix the respective one-, two- and
three-stage tap sets by their nonzero within-branch
Vandermonde matrices. The origin is fixed by the
actual row sum. These are the tap sets of the
[verified original half-terminal inlet](../dirk14-degree-seven-half-trapezoid-old/README.md),
which proves realizability. Interleaving causally
independent branches or uniformly scaling the whole
row does not change this classification.

The symbolic replay independently checks the only
eliminations. It uses the real hierarchy of signed
groups and no numerical fit.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
