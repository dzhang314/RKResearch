# Five nonzero live offseed clocks are impossible in the degree-eight kernel hull

Use the actual real seed-only rank-one chart of the [exact complementary quadrature and chronology](../erk16-rank-one-eighth-exact-complement-chronology/README.md): \(f_6,f_7,f_8=7,8,10\), \(\dim(P+CP)=8\), and nonzero living offseed clocks in its distinct generic case. If its hull \(G=B_0p_8-A_0p_7\) has degree eight, there are at most **four** such physical stages. This does not assume that any complementary roots are simple or real.

The affine \(B_0\) is constant and nonzero, since otherwise \(B_0p_8\) has uncancelable degree nine. After dividing by this constant and writing \(A_0=\alpha+\tau X\), the paid unit root gives \(\alpha+\tau=p_8(1)/p_7(1)=\eta\). Thus
\[
          G=(X-1)\bigl(\beta_7-\tau p_7\bigr),\qquad
          \beta_7=\frac{p_8-\eta p_7}{X-1}.
\]
Here \(p_j\) is monic orthogonal for weight \(X\), and \(\beta_7\) is monic orthogonal for weight \(X(1-X)\). The degree-eight guard is \(\tau\ne1\). Let \(a\) be the first physical nonzero live offseed clock. If five such stages existed, \(a\ne0,1\), since the unit stage is the unique physical terminal in this generic case. Coprimality of \(p_7,p_8\) gives \(p_7(a)\ne0\): both \(G(a)=0\) and \(p_7(a)=0\) would force \(p_8(a)=0\). Hence \(\tau=\beta_7(a)/p_7(a)\), and all the remaining proper factors, including the possible complementary cubic \(M\), occur in the degree-six polynomial
\[
        K_a(X)=\frac{p_7(a)\beta_7(X)-\beta_7(a)p_7(X)}{X-a}.
\]
Its leading coefficient \(D(a)\) is nonzero by \(p_7(a)\ne0,\ \tau\ne1\). Both \(a\) and \(1\) are simple as actual live roots, so neither is in the complementary selection. In particular \(M\) is the monic product of three of the six root positions of \(K_a\), counting multiplicity. No assertion of pairwise distinctness of the six algebraic positions is needed.

The actual grade-six support construction provides the first-stage integrals \(\int_0^a XM=0\) and \(\int_0^a X^2M=0\). For any selected root positions \(r_1,r_2,r_3\), with elementary symmetric coefficients \(e_i\), their normalized values (after division by the nonzero \(a^{j+2}\)) are
\[
    L_j=\frac{a^3}{j+5}-\frac{e_1 a^2}{j+4}
                    +\frac{e_2a}{j+3}-\frac{e_3}{j+2},\qquad j=0,1 .
\]
The attached replay computes the two products over all twenty selections over the integers, including all multiplicities, with no numerical root finding or modular inference.

In detail, first multiply \(p_7,\beta_7\) by a shared positive integer to clear their rational coefficients; the resulting \(K_a\) and \(D\) acquire a common nonzero constant factor, which does not change the preceding guards. Use the \(6\times6\) companion matrix \(T\) of the monic \(K_a/D\), scaled to the integral polynomial matrix \(DT\). On the third exterior power, the coefficient matrices of \(\bigwedge^3(I+tDT)\) have simultaneous eigenvalues \(D^i e_i\) on the root selections. To see this even at repeated roots, triangularize \(DT\) over the algebraic closure; the exterior-power coefficient matrices are then simultaneously triangular with exactly the stated diagonals. If \(E_i\) are these coefficient matrices, the determinant of
\[
                   \sum_{i=0}^3(-1)^i
                  \frac{L}{j+5-i}(Da)^{3-i}E_i
\]
is the product of \(L D^3 L_j\) over the twenty root selections, with \(L\) the positive least common multiple of the four denominators. Therefore both integer determinant polynomials must vanish at any actual \(a\) in this chart. The replay computes them by exact Bareiss division (every remainder checked). Both have degree 420; dividing each by the 50th power of the primitive \(D\) leaves degree 120 and no factor of \(D\). This removal is safe by the paid nonzero leading guard. The characteristic-zero gcd of the two remaining polynomials is constant. Hence they cannot both vanish at the actual \(a\). The previous chronology already excludes six or more sites, giving \(l\le4\) when \(g=8\).

This is an exact characteristic-zero scoped exclusion, not a standalone Lean theorem or a statement about the degree-nine hull.