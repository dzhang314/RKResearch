# Both fresh extremal pairs cannot have equal normalized clocks

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with two genuine fresh inlets and complete pairs at both middle ends. Let \(a=\lambda/t,\ b=\nu/u\) be the actual pair clocks in their own orientations divided by the corresponding half scales. We prove \(a\ne b\), without any pool premise. In combination with the [equal-half-scale exclusion](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-extremal-equal-half-exit/README.md), the remaining both-extremal configuration satisfies both \(t\ne u\) and \(a\ne b\). This is a scoped exclusion; unrestricted real ERK12 remains **19–20**. Exact proof and arithmetic replay, not native Lean.

## 1. Symmetric consequences of the supported-pair equations

The normalized supported rows, their genuine fresh hull curve \(U(t,a)=0\), and the three actual disjoint-support equations \(L=L_t=L_u=0\) are from the equal-half-scale proof. In this packet suppose \(a=b\). Since equal half scales are already independently excluded, \(t\ne u\). Put \(S=t+u,\ P=tu\). The cross polynomial at \(a=b\) has symmetric expression \(W(a,S,P)\), and the chain rule gives
\[
 L_t=W_S+u W_P,\qquad L_u=W_S+t W_P.
\]
Subtracting and using \(t-u\ne0\) gives \(W_P=0\), hence \(W_S=0\). Thus \(W,W_S,W_P\) vanish, of respective multidegrees \((6,4,4),(6,3,3),(6,3,3)\) in \(a,S,P\).

The genuine fresh hull curve holds at both \((t,a),(u,a)\). Dividing \(U(X,a)\) by \(X^2-SX+P\) yields zero remainder, since its two roots \(t,u\) are distinct. Let its two remainder coefficients be \(U_0(a,S,P),U_1(a,S,P)\); they have multidegrees \((10,8,5),(10,9,4)\). These are additional necessary polynomial equations. Their construction divides by a monic polynomial, not by a potentially zero leader of the U curve.

## 2. Exact projections and four residue-field exclusions

The respective \(P\)-resultants of \((W,W_S),(W,W_P),(W_S,W_P),(W,U_0),(W,U_1)\) have bidegrees
\[
 (42,12),(42,12),(36,9),(70,36),(64,36)
\]
in \(a,S\). Compute the three pairwise \(S\)-resultants of the first three. Their exact degrees in \(a\) are \(1008,810,810\), and their common primitive gcd has degree 516:
\[
 a^{348}(a-1)^3(a-5)^{51}(a^2-2a-2)^3 P_{12,1}P_{12,2}P_{84}.
\]
The factors \(a,a-1\) are earned nonzero: the true pair clock is nonzero by the paired proof, and it cannot equal the earlier singleton half clock because its two middle peers are already used. The remaining two degree-12 factors, degree-84 factor and the quadratic are distinct irreducible factors, verified by full-degree squarefree residue partitions and Rabin checks.

Use the four respective simple-root places \((p,a)=(17,13),(19,14),(19,12),(13,10)\) for \(P_{12,1},P_{12,2},P_{84},a^2-2a-2\). At each, at least one of the five original \(S\)-projections retains its formal degree and unit leader, so \(S\) must be algebraic and integral. But the exact common residue gcd of all five projections is one. A dropped leader of another polynomial is not used as an exclusion; at the quadratic place the first projection even becomes identically zero. The original remaining equations still yield coprimality in every field.

## 3. The rational value \(a=5\) is a genuine leading-degree drop

It would be invalid to use the five formal \(S\)-projections at \(a=5\): their reductions need not give a nonzero coefficient. Instead specialize the original symmetric cross equations \(W,W_S,W_P\) over the integers at \(a=5\). Their actual bidegrees in \(S,P\) become \((3,3),(2,2),(2,2)\). Take their pairwise \(P\)-resultants with precisely those degrees. The three resulting \(S\)-polynomials have degrees \(6,6,4\) and exact common gcd one. Hence this remaining rational value is impossible too.

The projection exhausts the actual equal-normalized-ratio case, leaving distinct ratios and distinct half scales. It does not treat the general asymmetric four-parameter supported-pair system. No change to the unrestricted stage interval is inferred.

## Replay

Uses the pinned fresh curve/cross computation from the equal-half-scale packet, verifies the total exact factorization and both kinds of specialized leading-degree behavior. Combined exact cold replay 11.558 s, exit zero, requiring Python and python-flint.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
