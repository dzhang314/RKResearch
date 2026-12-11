# Uniform independent marker with one repeated inlet and no middle pair

**Scope.** Retain the real width-nineteen full ordinary-image independent fifth endpoint-marker chart, with uniform square \(v^2=vR(c)\), \(R\in P_3\). Suppose one genuine first-seven inlet is fresh and the other is repeated, and all five middle numerical clocks are distinct (no complete equal-clock pair in the middle). Reflect to orient the fresh inlet forward.

**The entire stated subchart is impossible.** The proof combines a genuine causal three-step equation, the fresh uniform marker and repeat harmonic identities, and the inactive Cauchy theorem. It includes all possible degrees of the uniform cubic and the genuine zero-linear-coefficient exception. The other one-repeat middle-pair counts and both-repeat cases remain separate. Unrestricted real ERK12 remains **19--20**. Exact arithmetic, not native Lean.

## 1. Paid causal and uniform inlet equations

Put \(p=2t,r=1-u,q=1-2u\), with nonzero half scales \(t,u\). The repeat harmonic physical clock is \(c=1-u w\), where \(w\ne0,1,2\). The first active labels \(t,p,r,q\) are pairwise distinct by the uniform active census and the repeated label \(c\) is another distinct active label.

By the [middle sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md), the two grade-four seed commutator identities are exact on these five middle sites. If a three-step pairing of the seeds were nonzero, a length-three strict causal path between their first/last nonzero sites would either force nonzero endpoint subdiagonals at two disjoint pairs, or require one of those taps in each possible path. With all middle clocks distinct those two taps are zero by the commutators, a contradiction. Thus the genuine mixed three-step condition gives
\[
I_3(t,u,w)=\int_0^1 (1-X)(X-r)(X-q)(X-c)\,
                 J^3[X^2(X-p)^2]\,dX=0.
\]
The primitive integer numerator \(H(t,u,w)\) has multidegree \((2,3,1)\), with no assumption that its linear coefficient in \(w\) is nonzero. This is the same paid equation used in the earlier [nonuniform no-cross causal exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-one-fresh-no-cross-causal-exit/README.md); its derivation required only the actual middle clock distinctness and seed commutators, not the nonuniform pool formula.

Normalize \(R(t)=t^3,\ R(p)=-4t^3\), and put \(k=R(r)\ne0\), so \(R(q)=-4k\). These four distinct nonzero active reads determine the polynomial \(R\), of degree at most three, by the usual Lagrange formula. Write \(\Delta=\prod_{i>j}(x_i-x_j)\), \(x=(t,p,r,q)\). Its integer numerator \(\mathscr R=\Delta R\) is affine in \(k\) and \(\Delta\ne0\).

The true uniform fresh-marker equation is
\[
E_f=tD'(p)\mathscr R(0)^2+
\mathscr R(p)\bigl((20t-1)\mathscr R(0)+t\mathscr R'(0)\bigr)=0 ,
\quad D=D_5.
\]
Here we used the exact uniform marker derivative calibration from the [independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md). It applies without assuming the uniform polynomial has full degree three.

At the reflected repeat harmonic label the actual active \(v\)-read is \(k w^2(2-w)\) by the true normalized harmonic reads. Since the square is uniform, this is exactly \(R(c)\). Also the genuine repeat marker requires \(D(1-u w)/D(q)=M(w)\), with the usual \(M(w)=w^3(3w^2-15w+20)/16\). Using \(D(1-X)=-D(X)\), these give the two integer equations
\[
G=\mathscr R(1-u w)-\Delta k w^2(2-w)=0,\qquad
16D(u w)-w^3(3w^2-15w+20)D(2u)=0.
\]
Divide the latter exactly by \(w-2\), which is nonzero, giving the repeat polynomial \(R_r(u,w)\) of degree four in \(w\). The uniform polynomial \(G\) has the exact factor \(tu(w-1)\), nonzero in this chart. Its primitive quotient \(G_0\) is linear in \(k\) and quadratic in \(w\), of multidegree \((5,5,1,2)\). Likewise strip \(t^7\ne0\) from \(E_f\), giving primitive \(E_{f0}\) of multidegree \((10,10,2,0)\).

## 2. Exact finite half-scale elimination

Let \(\mathcal C=(t+u-1)(t+2u-1)(2t+u-1)(2t+2u-1)\); all four factors are nonzero because the four initial active labels are distinct. The exact resultant
\[
S_0(t,u,w)=\operatorname{pp}\frac{\operatorname{Res}_k(E_{f0},G_0)}
 {tu^2\mathcal C^2}
\]
has multidegree \((9,8,4)\). It is another necessary gate on the actual half/repeat clocks, with only earned nonzero guards divided out. In particular the actual \(w\) is a common root of \(R_r,H,S_0\).

Define the two primitive integer bivariate resultants
\[
A=\operatorname{pp}\operatorname{Res}_w(R_r,H),\qquad
B=\operatorname{pp}\operatorname{Res}_w(S_0,H)
\]
of bidegrees \((8,14),(17,16)\). The exact integer resultant in \(u\) has degree 366 in \(t\), and is, up to integer content,
\[
(44t^2-12t+1)^{16} h_8(t)^{16} P_{206}(t) ,
\]
where the explicit octic is
\[
h_8=14374800t^8-19819800t^7+12126400t^6-4286590t^5+
956725t^4-138160t^3+12638t^2-672t+16,
\]
and the primitive remaining polynomial \(P_{206}\) has degree 206. Every actual common root forces vanishing of these resultants, including any exact eliminated-degree drop.

The quadratic has discriminant \(-32<0\), so no real \(t\) belongs to that factor. The octic is a genuine degeneracy and is handled exactly. Work in \(\mathbb Q[t]/h_8\): the exact common \(u\)-gcd of \(A,B\) has degree four, with a single linear squarefree radical. Substitute its unique root in the original \(w\)-polynomials. The equation \(H\) is then indeed identically zero; one must not divide by its lost linear coefficient. But the original \(R_r\) and \(S_0\) have exact common gcd **one** in \(w\) over this quotient algebra. All inverses used in these Euclidean identities are verified units modulo \(h_8\), so they specialize at any characteristic-zero root. Thus this entire octic case is excluded.

## 3. The remaining irreducible field fails the inactive Cauchy rank

The replay verifies \(P_{206}\) is irreducible using full-degree squarefree factor partitions at primes \(23,29,31,37,41\), each finite factor's Rabin irreducibility test and the intersection of possible characteristic-zero factor degrees \(\{0,206\}\). Use its simple root \(t=29\) at prime 37.

At this residue the two \(u\)-polynomials \(A,B\) retain full degrees 14 and 16 and their common gcd is \(u-10\). Any actual \(u\) is thus algebraic and integral at a place extending this one with forced residue 10. The specialized original \(R_r\) retains degree four, and its common gcd with \(H,S_0\) is \(w-29\). The same integrality argument applies to \(w\), whose forced residue is 29. The original \(E_{f0}\) retains degree two in \(k\), and with the specialized \(G_0\) has common gcd \(k-20\); hence \(k\) is integral with residue 20. The uniquely determined integer interpolation numerator \(\mathscr R\) therefore reduces to \([12,30,30,34]\) (ascending coefficients).

In the uniform branch the five distinct inactive labels include the two first-paired clocks \(p,q\) and the repeat clock \(c=1-u w\): there is an inactive \(v=0\) peer at each. Thus
\[
H_5=J_3 Q_2,\qquad J_3=(X-p)(X-q)(X-c)
\]
for some monic quadratic \(Q_2\). The exact weighted inactive Cauchy theorem gives \(R H_5\equiv-\sigma K\pmod D\), where \(K=42X^2(1-X)^2D'\), \(\sigma\ne0\). With \(\mathscr R=\Delta R\) this means the four columns
\[
\mathscr R J_3,\quad X\mathscr R J_3,\quad X^2\mathscr R J_3,\quad K
\]
in the five-dimensional residue space modulo \(D\) have a nontrivial relation. Their characteristic-zero coefficient matrix must have rank at most three. This is a polynomial-minor condition on the reconstructed clocks and \(k\); it does not assume integrality of any unknown coefficients of \(Q_2\).

At the chosen place \(D\) retains degree five and is squarefree, with unit leading divisor. The repeat physical clock reduces to 7. The matrix of those four columns in ascending residue-power order is exactly
\[
\begin{pmatrix}
36&23&9&31\\
22&20&28&15\\
14&7&27&18\\
36&33&8&8\\
2&4&6&33
\end{pmatrix}\quad\pmod {37},
\]
and has rank four. Some four-by-four minor is nonzero in this integral reduction, contrary to the necessary characteristic-zero dependence. This rejects the entire degree-206 field and completes the zero-middle-pair one-repeat exclusion, including the zero-linear-coefficient stratum treated separately above.

## Replay

The standalone exact FLINT replay reconstructs the actual integral numerator \(H\), the interpolation and marker polynomials, all guard quotients and exact resultants, the octic quotient-algebra gcd and the degree-206 irreducibility/good-place rank proof. Measured read-only Dot cloud cold runtime 2.408s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
