# Sufficient original-order conditions for the affine signed DIRK14 fold

This is a conditional construction theorem for the surviving real **affine** cofactor chart. It identifies a complete literal set of scalar/marked reads sufficient for ordinary order fourteen in the two-copy eight-old/twelve-new fold. It uses the actual original rooted conditions, proves that the final \(\sigma\) restore is automatic on a full live frame, and separates pre-anchor receiver tests from the final actual row. It does not construct a new tableau.

## Inputs and the old band, defined before any restoration

Use physical forward clock \(c\), \(X=1-c\), and \(Y=X/\eta\), \(\eta\ne0\). Put \(B_2=(X-1)(X-b)\) for the two genuine old weighted copies, \(a\) for the final reverse anchor distinct from those, and
\[
 F=((X-a)B_2)^2,\qquad \sigma(c)=\frac{d}{dc}F(1-c).
\]
The notation \(P_j\) means scalar polynomials of degree at most \(j\) in either clock coordinate. Let the actual old degree-five decoder \(D\) and two copy identities give the literal full new block
\[
 (Az)_{\rm new}=EJ_cD(z_{\rm old})+N Z(z),\qquad
 Z(z)=z_{\rm new}-ED(z_{\rm old}).
\]
Both copy evaluations and primitive evaluations hold on arbitrary old inputs, and there are no other old nonzero output weights. Keep \(N\) lower triangular in forward chronology. Its transpose \(M=N^T\) in reverse chronology is the actual tested matrix.

Require the old data established by the [null-restore old bank](../dirk14-eight-old-null-restore/README.md): the decoder reads the pure scalar profile of every rooted vector through size five. At size six its discrepancy from that pure profile is a scalar multiple of \(\sigma\). On the old bank this pure profile for a tree of size \(n\) and density \(\gamma\) is the polynomial \(n c^{n-1}/\gamma\), whether or not off-copy old rows themselves are pure. Before using \(N\), form \(U\) as the span of the **polynomial** discrepancies between those pure profiles and the old decoded profiles through size seven. Thus \(U\subset B_2P_4\), \(\sigma\in U\), and the polynomials are determined by old data alone. Evaluations on the new clocks are implicit in vector pairings. With the restored fold the true residuals through size seven will equal these evaluations; that fact is proved below rather than used to impose the reads.

Let \(w\) be the signed new scalar weights, \(W_j=wX^j\), \(D_j=MW_j-W_{j+1}/(j+1)\). Assume the full ordinary scalar quadrature through degree thirteen. On eleven distinct marked carriers with nonzero \(B_2\) let the true raw \(\mathsf H\) obey the leading-cardinal law \(\mathsf H_i B_2(X_i)=K/L'(X_i)\), \(K\ne0\), where \(L\) is the carrier hull. It is zero on the remaining new coordinate. In particular \(\mathsf H B_2P_9=0\), in sum notation; this does not assume any individual sign. Set \(G=\lambda\mathsf H\) for a genuine affine polynomial \(\lambda(Y)\), with the true mark/cofactor guards for the chosen construction.

## Complete actual read list

The low scalar outputs and three low marked outputs required are
\[
 \begin{array}{ll}
 D_0=D_1=0,& D_2\in\langle G\rangle,\quad D_3\in G P_1,\\
 D_4\in G P_2,& D_5\in\mathsf H P_4,\\[2pt]
 MG\in G P_1,& M(YG)\in G P_2,\quad M(Y^2G)\in\mathsf H P_4 .
 \end{array}
\]
The true high conditions are
\[
                  D_6\perp U,\qquad M(\mathsf H P_4)\perp U .
\]
These are full actual targets, including the final anchor, not just the projections onto \(U'=U\cap\{u:u(a)=0\}\). They permit the \(Y^2G\) output to have a degree-four numerator not divisible by \(\lambda\). They retain the earlier divisibilities of the two low marked outputs; in particular the forced exceptional \(\mathsf H\)-read in the [affine repeated-origin cap](../dirk14-diffuse-d2-cardinal-original-tree-caps/README.md) cannot be substituted here.

## The actual restore costs no additional comparison on a full live input square

Let \(e=F-N\sigma\) on the new rows. For \(0\le j\le6\),
\[
 W_j^Te=\int_0^1 X^jF-\frac1{j+1}\int_0^1X^{j+1}\sigma-D_j\cdot\sigma=0.
\]
The two weighted sums are true scalar integrals with degrees at most twelve, since \(F,\sigma\) vanish at both old copy labels. Forward integration by parts cancels them. Every \(D_j\) kills \(\sigma\in U\), by the stated high condition or the indicated low cofactor budgets. For \(f\in\mathsf H P_4\), also \(f^Te=0\): \(f\) kills \(F\) by \(F/B_2\in P_4\), while \(Mf\) kills \(\sigma\in U\). Thus if the actual full evaluation square \((wP_6,\mathsf H P_4)\) spans the twelve physical coordinates, then **\(e=0\)**. No cyclic invocation of already-pure new rows is involved.

If the square is not assumed live but the usual null-anchor restoration is instead used, a nonzero divisor \(\sigma\) at the second forward new column allows adding \(e/\sigma\) to that column. Its first entry is zero, since \(F,\sigma\) are zero at \(a\) and \(N\) is causal. The two orthogonality calculations just given show that this correction preserves all literal reads in the list. Either route earns \(N\sigma=F\) in the actual tableau. Also \(A\mathbf 1=c\) by decoder reproduction of the constant. Inducting on trees now gives pure actual new profiles through size seven: for a child through size five the decoder is exact, and for a size-six child its sole missing primitive is repaired by \(N\sigma=J_c\sigma\). The same small-child pure primitives hold at the two old weighted copies by their literal primitive identities and the zero values of \(F\) there. Consequently the actual residuals through size seven do evaluate \(U\).

## Graded original-tree argument

For an actual rooted vector of size \(n\) between eight and eleven, either every child is at most six, or there is just one child of size \(\ell\ge7\). Scalar purity of the small child primitives shows the residual has a polynomial part in \(B_2P_{n-3}\). When there is such a child, the only additional term is
\[
 c^{n-\ell-1}N Z(z_\ell)
\]
times the constant of the small sibling primitives. This follows immediately by inserting the literal fold for the heavy child: its decoder primitive has degree at most six, the products have degree at most \(n-1\), the decoder subtracted at the root has degree at most five, and the two old copy identities make the polynomial difference vanish at both copies. It does not assume that either the heavy child or the full root is pure. Two heavy children of size seven would first give size fifteen.

Use the following successive vector spaces of tests:
\[
 V_8=\mathsf H P_4,\qquad V_9=GP_2,\qquad
 V_{10}=GP_1,\qquad V_{11}=\langle G\rangle .
\]
Each \(V_n\) kills the polynomial part by the actual cardinal budget: \(n-3\) plus its largest degree over \(\mathsf H\) is nine. For a heavy child, multiply the test by \(c^{n-\ell-1}\), which puts it in \(V_{\ell+1}\) by clock degrees. For \(\ell=7\), its actual transpose output annihilates \(U\). For \(\ell>7\), the three low marked laws give \(MV_{\ell+1}\subset V_\ell\). Induction shows \(V_n\) annihilates the actual residuals of every tree through grade \(n\); the flags are nested, and grades through seven were already paid. The low scalar and high scalar read conditions now give
\[
                     D_j\cdot Z(z_\ell)=0
                     \quad (\ell\ge7,\ \ell+j+1\le14).
\]
For \(\ell>11\) only \(j=0,1\) can occur, and those vanish outright.

Finally prove all actual padded moments \(L_q(z)=\sum_i b_i X_i^qz_i\) of any root \(z\) with size \(n\) and \(n+q\le14\), by induction on the size of the **unpadded** root. At a root with no heavy child the small-child primitive purity of the actual weighted stages and scalar quadrature give the pure value. If there is a heavy child, expand the small siblings' power \(c^k=(1-X)^k\). Each term uses the true primitive transfer \(L_j(Az_\ell)=L_{j+1}(z_\ell)/(j+1)\) from the literal fold and the last displayed \(D_j\) annihilation, where \(j\le q+k\). Apply the induction hypothesis to that smaller child with its new padding exponent. The identical integration by parts on the pure reference polynomial proves the correct rooted target. This pays every ordinary tree through fourteen, not just the shallow census.

## Explicit target scope for a construction search

For a live affine \(\lambda\), the three paid mark inputs \(G,YG,Y^2G\) and the two complements \(\mathsf H,Y^4\mathsf H\) span \(\mathsf HP_4\). Thus after the nine literal lower inputs, only the projected scalar-six and those two genuinely additional marked outputs need targeting. The prior [actual pairing](../dirk14-diffuse-d2-direct-signed-four-control-ledger/README.md) can remove one of those three equations before the anchor when its **true** primitive orientation is paid. It does not permit dropping all three. To finish the last row, if \(U'\) is already paid and some \(u\in U\) has \(u(a)\ne0\), each remaining full high target is uniquely fixed by its one remaining annihilation equation at \(a\). At a live full twelve-input square all resulting targets select the literal last row. Thus there is a concrete sufficiency route from an actual pre-anchor solution, not permission to accept an incompatible ninth or tenth. The original quadratic-cofactor bush cap explains why one cannot gain another scalar attachment parameter merely by multiplying every numerator and the cofactor by a second linear factor.

The exact small replay checks the finite grade, padding, primitive and restore budgets; the complete weighted rooted induction is written above. No Lean theorem or ordinary DIRK14 existence claim is made.

Use Python and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
