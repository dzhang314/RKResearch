# Both fresh extremal pairs cannot share the early physical half clock

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker width-nineteen real ERK12 chart with both genuine first-seven inlets fresh and both extremal middle pairs present. We exclude \(t+u=1\), i.e. equality of their early physical half clocks \(t\) and \(1-u\). The argument does not assume a scalar pool branch or a particular rank. In mixed \(L=10\) this removes the extra double label consisting of the two early half sites. The general asymmetric both-fresh case is not excluded. Unrestricted real ERK12 remains **19–20**. Exact written proof and arithmetic replay, not native Lean.

## 1. Five original two-variable projections

Use the [supported curves and cross singularity equations](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-extremal-equal-half-exit/README.md) \(U(t,a)=U(u,b)=L=L_t=L_u=0\). Here \(a=\lambda/t,\ b=\nu/u\) are the actual pair ratios in their respective orientations. The last three equations concern the original half-scale partial derivatives before any specialization.

Set \(u=1-t\) in all five original equations. Take the following \(b\)-resultants, and remove their indicated earned polynomial factors:
\[
\begin{aligned}
 W_0&=\operatorname{pp}\big(\operatorname{Res}_b(L,L_t)/(a^3(t-1)^3)\big),\\
 W_1&=\operatorname{pp}\operatorname{Res}_b(L,L_u),\\
 W_2&=\operatorname{pp}\big(\operatorname{Res}_b(L_t,L_u)/a^3\big),\\
 W_3&=\operatorname{pp}\operatorname{Res}_b(L,U(u,b)),\\
 W_4&=\operatorname{pp}\big(\operatorname{Res}_b(L_t,U(u,b))/a^{10}\big).
\end{aligned}
\]
They have exact bidegrees \((30,15),(36,18),(33,15),(88,30),(78,20)\) in \(t,a\), respectively. The original \(a\ne0,\ u=1-t\ne0\) justify all divisions. The replay checks that these are exact polynomial factors. These are necessary identities regardless of individual leading coefficients in the eliminated variable.

## 2. A sharp degree cap that makes the actual half scale integral

We bound the characteristic-zero degree of \(T_0=\operatorname{Res}_a(W_0,W_1)\) by the growth of the roots of \(W_0\) as \(t\) tends to positive infinity. This is a polynomial degree calculation, not an assumption about any real method parameter tending to infinity.

The replay tests all monomial support weights that give the following exact limits, up to nonzero scalar where indicated:

* \(t^{-12}W_0(t,t^{-3}Y)\) has a degree-three limit, with nonzero constant.
* \(t^{-33/2}W_0(t,t^{-3/2}Y)\) has a degree-nine limit divisible by exactly \(Y^3\) at zero.
* \(t^{-30}W_0(t,a)\) has coefficient limit proportional to \(a^9(a-4)^3(a-5)^3\).
* \(t^{-27}W_0(t,5+t^{-1}Y)\) has coefficient limit proportional to \(Y^3\).

By continuity of roots on bounded disks avoiding limit roots on their boundary, these give three roots \(O(t^{-3})\), six \(O(t^{-3/2})\) distinct from the first cluster (use the six nonzero limiting roots in the second scale), three tending to 4, and three with \(a-5=O(t^{-1})\). The four counts exhaust the \(a\)-degree 15; multiplicities need not be simple. On these clusters, \(W_1(t,a)\) has growth exponents bounded by \(12,18,36,30\), respectively, directly from its coefficient support at the corresponding weighted or shifted arguments.

The \(a\)-leading coefficient of \(W_0\) has \(t\)-degree 30, and \(W_1\) has \(a\)-degree 18. The resultant product formula therefore gives
\[
 \deg_t T_0\le 30\cdot18+3\cdot12+6\cdot18+3\cdot36+3\cdot30=882 .
\]
Modulo 12289 both formal \(a\)-degrees remain full and the exact finite-field resultant attains degree 882. Thus \(T_0\) is a nonzero integer polynomial of degree exactly 882 and its leading coefficient is a unit at this prime. Every actual \(t\) is algebraic and integral at a place above 12289.

## 3. The original projection restrictions have empty common residue locus

At the same prime, compute the five necessary \(t\)-projections using the \(a\)-resultants \(W_i,W_j\) for \((i,j)=(0,1),(0,2),(1,2),(0,3),(1,4)\). Their exact degrees are \(882,783,864,1890,1824\); their common gcd is one. The characteristic-zero first resultant supplies integrality, after which the empty modular intersection contradicts the reduction of any actual \(t\). We make no assumption about integrality of \(a,b\) themselves.

The replay computes these residue resultants by exact interpolation over powers of a root of unity, taking more samples than the Sylvester degree cap and verifying every reconstructed evaluation. At an interpolation point where only one input loses degree, multiply the actual specialized resultant by the other input's leader to the lost-degree power, with the resultant orientation sign when the first input loses degree. If both lose degree, the homogeneous forms share infinity and the formal resultant is zero. Thus the residue computations always use the original specialized formal resultants.

## Replay

The replay reuses the pinned supported-pair curve construction, verifies the root-growth bounds and all exact interpolation values, and checks the final coprimality. Combined exact cold replay: 2.371 s, exit zero. Requires Python and python-flint.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
