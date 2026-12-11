# One fresh and one repeated inlet, no shared singleton, unequal scales: causal three-step exit

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker width-nineteen real ERK12 chart with nonuniform square and zero pooled \(Bv\). Suppose exactly one genuine first-seven inlet is fresh and the other repeats its sixth harmonic label at the seventh stage. Orient the fresh end forward. The early singleton sets have no cross match, and the two half scales \(t,u\) are unequal. The no-cross equal-scale and all one-fresh cross cases were excluded in earlier packets.

**The entire remaining one-fresh chart is impossible**. The proof uses the new causal three-step pairing, linear in the repeated harmonic clock, from the [sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md). This reduces the previous much larger fresh-pair-norm elimination to a degree-352 resultant with one modest number field; the derivative/linear-coefficient degeneracy is checked exactly rather than discarded. Consequently no independent-marker nonuniform zero-pool tableau can have any repeated inlet, combining the prior both-repeat closures. The unrestricted real ERK12 interval remains **19--20**. Written exact proof, not native Lean.

## 1. The actual three-step pairing is zero

Write \(p=2t,\ r=1-u,\ q=1-2u\) for the paired and first-half clocks, and write the repeated reflected physical harmonic clock as \(c=1-u w\). Here \(t,u\ne0\); the four known early labels \(t,p,r,q\) are distinct nonfixed labels. The two forward new harmonic labels \(a,b\), and the reflected repeated label \(c\), are all distinct from these and each other. There is one further silent label \(\eta\), distinct and nonfixed.

Because there are no shared singleton labels between the fresh and repeated inlets, the five middle sites contain no complete active pair; their clocks are all distinct. The sparse-endpoint theorem gives the exact middle causal commutators and therefore forces the mixed grade-four three-step pairing to vanish. With the genuine scalar seed at the fresh forward end \(f(X)=X^2(X-2t)^2\), and using the reflected repeat seed up to a nonzero scalar, the equation is
\[
0=I_3(t,u,w)=\int_0^1(1-X)(X-r)(X-q)(X-(1-u w))J^3 f(X)\,dX .    \tag{1}
\]
This is an actual order-twelve paid condition, not a speculative test. The polynomial \(J^3f=X^7/210-pX^6/60+p^2X^5/60\), so the primitive integer numerator \(H(t,u,w)\) of (1) has multidegree \((2,3,1)\). It is linear in \(w\), but we do not assume its leading coefficient is nonzero.

## 2. The repeated clock and the ordinary Cauchy hull

The prior exact [four-known-clock reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md) applied to \(J_4=(X-t)(X-2t)(X-(1-u))(X-(1-2u))\) gives the jointly scaled integer Cramer vector \(N_i(t,u)\), with \(N_4\ne0\) at the actual point. The monic complementary quartic
\[
N(X)=N_4^{-1}\sum_{i=0}^{4} N_i(t,u)X^i
\]
has precisely the four roots \(a,b,c,\eta\). In particular
\[
N_w(t,u,w)=\sum_i N_i(t,u)(1-u w)^i=0 .
\]
The genuine reflected repeat marker theorem says that
\[
16D_5(uw)-w^3(3w^2-15w+20)D_5(2u)=0 .
\]
Its numerator is exactly divisible by \(w-2\); the actual repeated label is different from its completed first-pair clock, so \(w\ne2\). Let \(R_r(u,w)\) be the primitive integer quotient, the same repeat quartic as in the earlier packet.

Thus \(R_r,H,N_w\) have a common actual \(w\). Form the bivariate primitive integer resultants
\[
G=\operatorname{pp}\operatorname{Res}_w(R_r,H),\qquad
F=\operatorname{pp}\operatorname{Res}_w(N_w,H),
\]
and discard the factor \(u^4\) of \(F\) (nonzero at the actual point). After this guard their bidegrees are \((8,14)\) and \((16,16)\) respectively. The exact integer resultant \(\operatorname{Res}_u(G,F)\) has degree 352 in \(t\). Its exact factorization consists of three simple degree-eight factors, a simple degree-sixteen factor, a simple degree-184 factor, and one degree-eight factor of multiplicity sixteen. The replay reconstructs the factors and checks their exact product.

All these resultants necessarily vanish at any actual common root even if the eliminated leading coefficient drops. We make no converse assertion. The low-degree and exceptional factors are resolved as follows.

## 3. Exact small-field and zero-linear-coefficient strata

For each of the four simple small factors \(h(t)\) (degrees \(8,8,8,16\)), compute the univariate common gcd of \(G,F\) in \(u\) over \(\mathbb Q[t]/h\), using exact inverses of their normalized leading coefficients. The gcd is linear and divides the nonzero early-clock guard
\[
tu(t-u)(t+u-1)(2t+2u-1)(t+2u-1)(2t+u-1)
D_5(t)D_5(2t)D_5(u)D_5(2u).
\]
Every factor is nonzero in the stated chart: the two scales are nonzero and unequal, and the four known early physical labels are pairwise distinct and nonfixed. Reflected nonfixedness uses \(D_5(1-X)=-D_5(X)\). Hence these four strata cannot be actual points. The quotient ring arithmetic is valid for any root of each factor because all inverses used in the Euclidean identities are verified modulo that factor.

The degree-eight multiplicity-sixteen factor is a genuinely different case. Here the exact common \(u\)-gcd has degree four and its squarefree radical is linear. Recover \(u\) as its unique root, an explicit rational polynomial in the class of \(t\). Substitute this value in the three original \(w\)-polynomials. The polynomial \(H\) is now identically zero, so the preceding resultant gates alone really have lost the original repeat-clock condition. But the actual repeat polynomial \(R_r\) and actual \(N_w\) still have degree four and their exact common gcd is **one** in this same quotient algebra. Thus this entire genuine zero-linear-coefficient exception is also excluded. No division by the vanishing coefficient of (1) occurs.

## 4. The remaining degree-184 field and a cubic fresh-pair norm

The remaining factor \(P_{184}(t)\) is irreducible over \(\mathbb Q\). For a compact independent verification, the replay checks full-degree squarefree factorizations modulo \(13,17,19,23,29\), each factor's Rabin irreducibility test, and the intersection of all possible integral factor degrees. Only degrees \(0,184\) remain.

Use the good place at prime 31 where \(P_{184}\) retains its full degree and has the simple root \(t=4\). This gives a place of \(\mathbb Q[t]/P_{184}\). At \(t=4\), the reductions of \(G,F\) retain their full respective degrees 14 and 16 in \(u\), and their common gcd is \(u-26\). Therefore any actual \(u\) is algebraic over the \(t\)-field and integral at an extension of the chosen place, because at least one leading coefficient is a unit. Its reduction is forced to be \(26\).

At \(t=4,u=26\), the monic ordinary quartic \(N\) has reduction
\[
N=[14,4,19,8,1]
\]
where here and below coefficients are ascending. Its numerator leader \(N_4\) is a unit and the quartic is squarefree in this residue field. The specialized original \(N_w\) retains degree four, and its common gcd with the specialized \(R_r,H\) is \(w-10\). Thus the same integrality and forced-reduction argument applies to the actual \(w\), whose residue is 10. The repeated physical clock \(c=1-u w\) then has residue 20.

The three remaining distinct actual labels \(a,b,\eta\) are precisely the roots of the monic cubic \(C=N/(X-c)\). They are integral at any further place extension. Its residue polynomial is
\[
C=[21,21,28,1].
\]
Because \(N\) is monic with squarefree residue, all four actual roots retain distinct reductions in a splitting residue field; in particular \(a,b,\eta\) stay in this complementary cubic. No field-degree bound or real ordering is used at this step.

Write \(C=X^3+c_2X^2+c_1X+c_0\). If \(\eta\) is its silent root, the two actual forward fresh harmonic roots \(a,b\) have sum and product
\[
S=-c_2-\eta,\qquad P=c_1+\eta(c_2+\eta).
\]
They must satisfy the true fresh-marker relation
\[
K_t(S,P)=tD_5'(2t)P^2-(4t^2-2tS+P)((20t-2)P-tS)=0 .
\]
Thus \(\eta\) is a common root of the monic cubic and the polynomial \(K_t(-c_2-X,c_1+X(c_2+X))\). At the specified good place this second polynomial reduces to \([16,5,24,11,2]\), and its resultant with \(C\) is \(19\ne0\) modulo 31. All coefficients and divisions used in this last step are integral at the good place, so no such common root can exist in characteristic zero. This rejects the entire degree-184 number field, not just a sampled candidate.

Combining the strata excludes the last unequal-scale no-cross one-fresh chronology and completes the independent-marker zero-pool exclusion for every chronology containing a repeated inlet. The still-open zero-pool both-fresh alternatives and the other pool charts are separate.

## Replay

The exact replay uses python-flint 0.9.0, the pinned Cramer and prior repeat quartic generator, and the precise finite-field factor partition and good-place checks above. Measured read-only Dot cloud cold runtime 43.991s, exit 0. No giant CRT or unverified modular saturation is used.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
