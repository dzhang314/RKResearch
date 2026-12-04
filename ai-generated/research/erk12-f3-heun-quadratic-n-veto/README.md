# Extending the Heun two-clock exclusion to quadratic \(N/\nu\)

Keep the physical chart of the [two-clock exclusion](https://github.com/dzhang314/RKResearch/tree/f4279ba3d7a4f5c02d74de04551fdeb914b9a296/ai-generated/research/erk12-f3-heun-independent-two-clock-order12-veto): the first honest clock is \(b=1/5\), the next two are free, and the suffix is \(3/14,\ldots,12/14\). Use the [arbitrary-second-abscissa head extension](https://github.com/dzhang314/RKResearch/tree/f404e3d29ebff4e144789eb0088a690acdfc3705/ai-generated/research/erk12-f3-heun-flexible-head-extension), including the derived cubic barycentric numerator for \(\nu\). The three lower adjoint identities and the genuine quadratic \(D_3/\nu\) are unchanged, but this packet allows **any multiplier of degree at most two for \(N=\nu B\)** instead of the former affine multiplier. The result is a scoped order-twelve exclusion, not an unrestricted ERK12 lower bound.

## The literal late columns

At a late honest column with reflected clock \(T_j\), normalize by its own nonzero output score and write
\[
          \rho_j\coloneqq \nu_j/\lambda_j,\qquad
          w_i\coloneqq \lambda_i B_{ij}/\lambda_j\quad(i>j).            \tag{1}
\]
The only eligible receivers are the later actual honest rows and the retained endpoint; the latter has \(\rho=0\). The first three adjoints give
\[
             \sum_{i>j} T_i^k w_i
                =\frac{T_j^{k+1}}{k+1}+r_k\rho_j,\qquad 0\le k\le2.   \tag{2}
\]
For \(N=n(T)\nu\) and \(D_3=s(T)\nu\) the two other equations are
\[
       \sum_{i>j}\rho_i w_i=n(T_j)\rho_j,\qquad
       \sum_{i>j}T_i^3 w_i=\frac{T_j^4}{4}+s(T_j)\rho_j.                \tag{3}
\]
The last two honest columns at \(v=6/7,w=11/14\) have the same two nonzero ratios as before. Equations (2) and the first equation of (3) fix \(n(v)=0\) and \(n(w)\), so
\[
                  n(T)=\frac{v}{3v-2w}(T-v)+\beta(T-v)(T-w).           \tag{4}
\]
At \(u=5/7\), solve (2) and the first equation of (3). The values of \(s\) at \(u,w,v\) then fix its quadratic, and the column at \(l=9/14\) uses both equations of (3). The exact ratios are
\[
       \rho_u=\frac{4625}{57(3\beta+125)},\qquad
       \rho_l=\frac{1573425(25\beta-93)}
                 {304(14535\beta^2+144281\beta-759420)}.               \tag{5}
\]
The replay computes these from the causal systems and verifies all equations of the selected columns. If a determinant in these solves vanishes, the corresponding Cramer numerator is nonzero, so the literal column is inconsistent. In the fourth column the already-excluded third-column pole is omitted before checking this. A zero ratio at a late clock is also impossible for an order-twelve candidate: the forced dependence
\(\lambda_jT_jJ_5(T_j)+\nu_jd(T_j)=0\) has \(\lambda_j T_j J_5(T_j)\ne0\) there. In particular \(25\beta-93=0\) is not an omitted branch.

## The signed mass at the central Jacobi site

The original size-five errors give the same independent isotropic triple as in the head extension. That proof uses the actual first four honest rows and the two honest primitive identities, not the shape of \(N/\nu\). The signed kernel and the scalar quadrature therefore still force
\[
                   C W=(1-T)dJ_5,\qquad Cd+MJ_5=QH,\qquad d(0)=0,    \tag{6}
\]
with the notation of the pinned proof. On every genuine honest site \(z\), its signed mass fixes the actual value
\[
                       W(z)=\frac{(z-1)d(z)^2}{M(z)}.                 \tag{7}
\]

If such a site is a Jacobi root and \(d(z)\ne0\), (6) gives \(C(z)=0\). Differentiate its first identity at \(z\) and use (7); this gives \(C'(z)d(z)+M(z)J_5'(z)=0\). But the derivative of the second identity is then \(Q(z)H'(z)=0\), impossible: \(Q\) and \(J_5\) are coprime, and the honest clock is simple in \(H\). Thus every honest Jacobi root forces **\(d(z)=0\)**. This uses the literal signed mass at a shared clock, not only the polynomial identities in (6).

In particular \(d(1/2)=0\) at the fixed honest stage. The four ratios and \(d(0)=0\) determine the quartic \(d\). Substitution gives the irreducible equation
\[
                  183724917750\beta^2-2022102408343\beta
                          +4632744523725=0.                            \tag{8}
\]
It has two real roots, isolated respectively within \((3.251,3.253)\) and \((7.753,7.756)\). The replay checks both in their common exact quadratic field. In particular all physical ratios and pivots are guarded, the coefficient of \(T^2\) in \(s\) is nonzero, and \(d\) has degree four. Its roots at zero and \(1/2\) are simple, its value at \(1\) is nonzero, and it is coprime to the four noncentral Jacobi roots. The exact test above then rules out any noncentral Jacobi clock among the two moving labels.

## The remaining polynomial choices

Write \(d(T)=T(T-1/2)d_2(T)\); the quadratic \(d_2\) is squarefree and coprime to these known factors and \(T-1\). Also \(C(0)\ne0\) by (6) and the actual zero \(W(0)=0\). The root of \(C\) at \(1/2\), if present, is simple: there the first identity in (6) has a zero of order two, and (7) gives \(W(1/2)=0\). The first identity also forces \(\deg C\ge2\), since \(\deg W\le8\). Consequently \(C\) is, up to scale, a degree-two or degree-three divisor of \((1-T)(T-1/2)d_2\). These are the four fixed factor types and the three types using one individually chosen root of \(d_2\) in the replay.

Let \(J_4\) be the noncentral Jacobi quartic and \(H_f\) the product over the fixed honest clocks, including \(b\). Modulo \(J_4\) the second identity in (6) requires
\[
                       (QH_f)^{-1} C d
                                  \equiv (T-x)(T-y)\pmod {J_4}.        \tag{9}
\]
The coefficient of \(T^3\) of the canonical remainder must be zero. It is nonzero for all four fixed factor types in the quadratic field of (8). For each individually chosen root type, the coefficient is affine in that root, and is coprime to \(d_2\). This excludes the entire quadratic multiplier family, before any choice of additional tableau entries.

Run `python3 replay.py` with SymPy and compare the exact output with `replay.expected.txt`. The upstream files for the original rooted prefix and kernel/Jacobi proof are pinned in `UPSTREAM_SHA256SUMS`.
