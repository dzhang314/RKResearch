# Predeclared tiny factor-support selector for the joint secant drop

**Purpose.** Factor only the degree-at-most-\(35\) projection proved in the [small original secant-drop locus](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-shared-secant-drop-small-locus/README.md), in \(\mathbb F_{47}\). At each irreducible projected factor specialize the two small equations over its coefficient field, compute their exact univariate \(r\)-gcd, and remove only named necessary guard failures: \(t=0,\ A=0,\ r=0,2\), the already excluded \(r=1\), and \(K=0\) via its numerator (with \(f(r)\ne0\) already). The actual \(\pi\)-unit and other original guards are not assumed from these fibre calculations.

Inputs are the explicit two low-degree polynomial formulas, prime \(47\), and the pinned structural proof; there is no heavy \(F,M\) or exact resultant reconstruction, no characteristic-zero lifting, no sweep across primes or other leaves, and no change to the unrestricted ERK12 interval. Static wall cap: ten seconds. An empty surviving fibre support would exclude this named joint secant-drop leaf only under its already paid guards. Nonempty output is a necessary residue list, not proof of any lift. This immutable selector was not executed when sealed.

Expected invariants, not results: nonzero projection of degree at most 35, exact factor reconstruction, preserved input \(r\)-degrees \(4,3\), and every specialized first polynomial preserving its fixed nonzero constant \(-8\). The output lists \(t\)-factor coefficients (low order first), the raw and guarded \(r\)-gcd degrees, and a support summary. An irreducible \(t\)-factor of even degree cannot arise in an odd-degree finite old residue field, but the driver reports even factors separately rather than discarding them as global cases.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B replay.py
