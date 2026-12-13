# Held singular rank-two intra-plus ordered representative

**Held source, no execution.** Test one of the ten oriented Frobenius representatives in the [fixed-line reduction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits/README.md): both supported markers are the roots of \(Z^2+8Z+34\), with \(a\) the matched forward residue and \(b=-8-a\) the other. The opposite orientation of **this pair** is its exact Frobenius conjugate. The selector does not consider midpoint supports, cross-quadratic supports, the other intra-quadratic pair, or any unit marker or unrestricted RK bound (**19–20**).

The wrapper changes only the fixed line construction and its read assertion (plus labels) in the [previous single-orbit selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md). It verifies the parent replay bytes and the new formula proof before compiling. The field is still \(K=\mathbb F_{47}[a]/(a^2+8a+34)\). It checks \(b=a^{47}\ne a\), \(\rho=1-a,\ y=1-b\), \(\rho y=43,\ y^2=10a\), and the **forward** expression
\[
          s=y/\rho,\qquad
          w=s^3(6s^2-15s+10)
            = y^3(6y^2-15\rho y+10\rho^2)/\rho^5
            =43+31a .
\]
No reciprocal version of the \(C_2\) identity is substituted. The two exact monic quintic quotients are evaluated in the line \(w\ell_a-\ell_b\), not separately taken as candidate actual rank-one points. Direct evaluation on the two fixed support slots verifies the original cleared divided-marker ratio including its sign. The actual five coefficients in the common homogeneous basis must match
\[
                (42a+5,\ 12a+32,\ 39a+24,\ 24a+24,\ 31a+42).
\]
The combined polynomial need not be monic; neither the asserted reads nor the inherited three equations invert its \(B_4\) or any actual old denominator.

The inherited tests are unchanged: the same degree-\(\le44\) necessary scale projection, exact allowed geometric \(T\) union over \(K\), factorization with verification including linear splits, then subtraction of only the known **same \(T,r\) pairs** where the canonical matrix is zero. A constant result after these tests would exclude this one ordered Frobenius orbit. Any vertical or surviving support stays OPEN and is not an actual lift. No other orientation, prior rank-zero replay, broad resultant reconstruction, fallback or search is supplied.

The inherited 20-second internal cap, hard outer 25 seconds, 1 GiB, 64 KiB file and 32 KiB stdout caps remain fixed; the inherited lifetime-safe success exit occurs only after complete output.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 25s python -B replay.py
