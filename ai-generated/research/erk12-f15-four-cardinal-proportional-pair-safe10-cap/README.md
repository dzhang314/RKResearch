# The literal safe size-ten bush excludes a nonzero proportional first pair

This is a scoped structural obstruction, not a stage-count
lower bound. It rules out replacing the first read of the
[rough-\(w\) cap](../erk12-f15-rough-w-independent-pair-order12-cap)
by an earlier pair proportional to the second while preserving
the same degree-eight old interpolation, actual four raw cardinals,
and a nonzero earlier second read on \(K_9\).

Let \(K_9\) be the monic nine-site old nodal polynomial.
The old decoder \(D\) has degree at most eight and is the
actual unit evaluation at the nine old sites, including \(w\).
The four raw clocks are \((a,b,w,1)\) in that order. Use
the original degree-three raw cardinal rule, scalar
exactness through degree eleven, and the actual strict
raw block \(N_{\rm raw}\). Let
\(d_j=\lambda T^j N_{\rm raw}-\lambda T^{j+1}/(j+1)\),
\(T=1-X\), and \(\rho=(d_{2,a},d_{2,b})\).

Take the true size-ten bush, with nine actual leaf children.
Its stage profile at the scalar evaluation sites is \(X^9\)
since each leaf input is the actual clock vector.
Thus the old decode is precisely \(X^9-K_9\):
it has degree at most eight and the nine original correct
evaluations. The raw minus decoded profile is exactly
\[
                f_t=(K_9(a),K_9(b),0,K_9(1)).
\]
The actual order-twelve comparison of its \(T\)-marked
unary parent with the \(T^2/2\)-marked root gives
\(d_1 f_t=0\). The cardinal transfers pay the \(\lambda T V\)
term exactly, and the two continuous Fubini polynomials
have degree at most ten on the old decode, so scalar
offsets cannot mask the comparison. The original terminal
coefficient of \(d_1\) is zero because the terminal column
is zero and that clock is \(1\). Necessarily
\[
              d_{1,a}K_9(a)+d_{1,b}K_9(b)=0 .
\]
In particular if \((d_{1,a},d_{1,b})=\sigma\rho\) and
\(\rho\cdot K_9|_{a,b}\ne0\), then \(\sigma=0\).
No sign of a weight, interval constraint for a clock,
or blanket \(w\)-quiet hypothesis was used.

An independent check builds an actual modification of the
raw block on the pinned retained-contact old bank with
\(\sigma=1/10\). The new strict block and its value
\(\rho\cdot K_9\ne0\) are checked. Both original rooted
recursions see the resulting size-twelve comparison
equal to \(\sigma\,\rho\cdot K_9\ne0\) with its actual
sign. This modified tableau is not asserted to retain a
prior ordinary order. The proof does not exclude an
independent earlier first-adjoint pair.

## Replay

Python 3 and python-flint. For out-of-tree replay set
RK_RESEARCH_DIR to ai-generated/research with the pinned
first-old-contact packet.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
