# Two fixed compensated T=5 witnesses for the F₂/J₃ pencil projection

**Scope.** Check only the exact algebraic nonidentity witness at the two original canonical \(\Delta\)-roots \(T=5,r=1,19\). These are already excluded physical points in the paid finite-distinct unit-marker rank-two chart; they can nevertheless witness nonvanishing of a projection polynomial. No global resultant, old \(F,M\) reconstruction, coordinate scan or unrestricted ERK12 claim (**19–20**).

The [cancelled line test](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-cancelled-line-selector/README.md#1-exact-polynomial-cancellation-before-any-r-evaluation) furnishes literal \(7U+V=(32,13,5)\Delta\) at \(T=5\) and the true compensated normalized pencil
\[
      B_4=1,\quad B_3=7,\quad m=(32,13,5)+\lambda U .
\]
This selector independently rechecks the literal polynomial identity and all three exact high coefficients at the two simple roots of \(\Delta(5,r)=29+14r+4r^2\). It then computes the [true third inverse cubic](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-global-inverse-cubic-syzygy/README.md) \(J_3\) and the original \(F_2\), and verifies the full syzygy \(\beta F_1-\gamma F_2=\alpha J_3\). With coefficients ascending in the displayed \(\lambda\), the exact reads are
\[
\begin{array}{c|c|c|c}
r & U & F_2 & J_3\\ \hline
1 &(6,2,12)&(17,0,5,36)&(19,22,29,30)\\
19&(17,20,44)&(17,1,28,20)&(19,33,41,10).
\end{array}
\]
The exact Euclidean remainder chains for \(F_2,J_3\) are respectively \(((13,30,36),(28),0)\) and \(((26,29,40),(0,27),(26))\). Both gcds are units. In contrast, at \(r=1\) the first two inverse cubics \(F_1,F_2\) have common factor \(\lambda-3\); at its root \(\alpha=\beta=0,\gamma=13\), and \(J_3=\gamma^2\ne0\). Thus \(J_3\) is not an assumption of generic independence.

For a later global projection using \(B_4=U_0\), \(B_3=-V_0\) and unnormalized low reads \(\lambda' U+W_0\), the exact \(T=5\) scalar quotient has \(W_{0j}=U_0 c_j-U_j c_0\), \(c=(32,13,5)\). Normalizing its top read by the unit \(U_0\) yields the displayed pencil with \(\lambda=(\lambda'-c_0)/U_0\). Thus the parameter change is affine with unit slope at both roots. Any cubic homogeneous version obtained by multiplying these equations by \(U_0^3\) has the same nonzero padded \((3,3)\) resultant there. Since both actual simple roots of \(\Delta(5,r)\) are covered and its leader is \(4\), their product witnesses nonidentity of the later \(r\)-projection (fixed padded degrees only introduce a nonzero power of \(4\)). No generic resultant is formed in this selector.

## Held fixed replay

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 8s python3 replay.py /path/to/ai-generated/research

Python 3.10+ stdlib only; hard caps: 5s wall, 4s CPU, 128 MiB address space, 16 KiB output, 256 KiB checked reads. Exactly two predetermined scalar-field cubic checks; no factor search, no nonconstant \(T\) or \(r\) expansion. No worker replay.
