# A last supported silent offseed row is impossible at fifteen original seeds

Take an original strictly explicit real width-26 order-16 tableau with \(f_8=10\), zero first reflected seed, and actual \(\dim L_6=7\). Suppose the original quadratic seed has fifteen physical sites on at least fifteen numerical labels, and \(P=L_6=E_8^\perp\) has an offseed part. The [actual early band](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands) writes \(P=D_6+\mathbb R\mathbf h\) with the original corrected localized or divided row \(\mathbf h\). Let \(T\) be its nonzero original **offseed** support, all at one numerical forward clock \(\xi\). Then the physically latest site of \(T\) cannot have zero ordinary weight. The assertion applies whether or not the extra has a later original seeded support. Earlier silent supports, and an entirely living support, are not excluded here.

The point is to remove one actual silent dimension while preserving both of the needed causal read formulas. All fifteen distinct original seed sites stay. The resulting ten-slot argument uses original grades and does not claim order sixteen for a reduced tableau.

## 1. The untouched original graded data

Write \(\mathbf d\) for the original quadratic signed row and \(D_j=\mathbf d\,\mathbb R[X]_{\le j-1}(\mathbf c)\). If \(r=\max T\) and \(b_r=0\), then at this offseed coordinate \(b_r=d_r=0,\ h_r\ne0\). For every actual \(w\in F_7\), the true ordinary fit \(\mathbf b\odot w\in P\) has zero coefficient of \(\mathbf h\), by inspection at \(r\). Thus it is \(\mathbf d P_0(\mathbf c)\), \(\deg P_0\le5\), and every originally living offseed stage is genuinely quiet through \(F_7\). The fifth seed trace is ordinary of degree at most five and nonzero by the [actual fifth ingress](../erk16-real-rank-seven-high-nonzero-fifth-seed-trace/README.md).

On the fifteen distinct seeds the seven independent constraints \(D_7\subset P+CP\subset E_7^\perp\) leave dimension eight. The ordinary scalar powers through degree seven fill that space, so the entire actual \(E_7\) trace on the seeds is of degree at most seven. Taking genuine first and second marks bounds \(F_6\) and \(F_5\) seed degrees by their ordinary grades, respectively. For any consecutive genuine seventh marks \(Q,XQ,\ldots,X^vQ\), their ordinary fits on the original seed sites are the same successive marks of the first signed polynomial fit. Distinctness and the degree-five cap give \(\deg P_0\le5-v\). The true signed moments through thirteen and ordinary ones through fifteen pay the [usual ten-slot scalar rule](../erk16-real-rank-seven-high-seed-supported-closed/README.md#3-exact-scalar-moments-and-both-meanings-of-a-reverse-slot) for probe degrees at most \(8+v\) within the ordinary degree budget.

## 2. Remove precisely the latest supported offseed coordinate

Let \(R\) delete \(r\). If \(T=\{r\}\), use the [two-site localized](../erk16-real-rank-seven-high-offseed-two-site-localized-excluded/README.md) or [divided single-support](../erk16-real-rank-seven-high-offseed-divided-single-excluded/README.md) exclusion: a pure localized singleton is already impossible by its zero sum, and a mixed localized singleton offseed must have one original supported seed since the fifteen seed clocks are distinct. Otherwise \(\#T\ge2\), so the deleted stage is not the literal origin; it is not the literal terminal either because the terminal axis lies in \(E_8\).

Use the same-clock insertion from the [all-silent divided proof](../erk16-real-rank-seven-high-offseed-divided-all-silent-excluded/README.md#2-one-silent-dimension-is-removable-with-exact-input-and-weighted-pairings), now allowing originally living sites in \(T\setminus\{r\}\):
\[
                 (S v)_r=-\sum_{i\in T\setminus\{r\}}(h_i/h_r)v_i .
\]
This recovers original vectors that are both seed-zero and annihilated by \(\mathbf h\), in particular all required genuine \(G(\mathbf c)-w\in E_7\) discrepancies of a scalar polynomial and its true same-seed lift. It need not recover arbitrary original pure vectors. The retained array \(\widehat A=RAS\) is strictly causal: only rows after \(r\) can have a tap in its old column, and that tap is redistributed solely to earlier original offseed sites in \(T\). Any later seeded **support** site of the original localized row is irrelevant, since a reconstructed input is seed-zero. Clock marks commute with this insertion because all its participating sites have numerical clock \(\xi\).

We retain the literal times \(R\mathbf c\) and actual ordinary weights \(R\mathbf b\). We do not use \(\widehat A\mathbf 1=R\mathbf c\) as a hypothesis. For a genuine scalar input \(G\) and its actual same-seed lift \(w\), the original forward error is
\[
 A(G(\mathbf c)-w)-\left(\int_0^{c_i} G\right)_i
           =\left(A G(\mathbf c)-\left(\int_0^{c_i}G\right)_i\right)-Aw.
\]
Both right-hand terms have the genuine pure grade prescribed by the original forward primitive and advance laws. Its projection is exactly the retained scalar error evaluated by \(\widehat A\) on \(R(G(\mathbf c)-w)\), since this input is recovered by \(S\). If a retained silent axis or subspace is earned in a seed-zero pure kernel, its original lift is also seed-zero and originally quiet at every live site. It is recovered by \(S\), so every such pure-axis advance is earned. In particular actual silent inputs need not be assumed to have zero \(\mathbf h\)-contraction before the deletion; the redistribution explicitly incorporates supported living donor inputs, while preserving their causal order.

The projection \(R\) is injective on each original \(E_j,\ j\le8\): a nonzero missing vector along \(\mathbf e_r\) alone is not annihilated by \(\mathbf h\in P\). All ranks are the original ones, and the pure clock marks commute with deletion. Invariant gain arguments use the true inverse of \(R\) on the projected pure spaces: if a projected subspace is invariant, each original clock mark and the lift of its projected mark are in the next genuine grade and agree by injectivity. This does not require the auxiliary insertion \(S\) to be an inverse on an arbitrary pure space. Finally, every genuinely paired \(E_7\)-versus-\(F_8\) product is unchanged by simply omitting the original site \(r\), whose \(b_r=0\). No commuting of arbitrary coordinatewise products with \(S\) is used.

## 3. The same correction pays the reflected stops even at a retained live support

For a needed degree-at-most-six scalar input \(G\) with genuine seeded fit \(\mathbf dP_1(\mathbf c)\), \(\deg P_1\le4\), set
\[
         \boldsymbol\rho=\mathbf dP_1(\mathbf c)\in D_5\subset L_5,
             \qquad \boldsymbol\ell=\mathbf b\odot G(\mathbf c)-\boldsymbol\rho.
\]
The original reflected primitive discrepancy and \(N\boldsymbol\rho\) belong to \(P\), where \(N=A^{\mathsf T}\). Hence
\[
       N\boldsymbol\ell-\mathbf b\odot\left(\int_{c_i}^1 G\right)_i\in P .
\]
The original \(\ell_r=0\) implies \(\widehat A^{\mathsf T}R\boldsymbol\ell=S^{\mathsf T}N\boldsymbol\ell\). Moreover \(S^{\mathsf T}\mathbf h\) has **no retained offseed entry** by the reconstruction coefficients, even at any originally living support; \(S^{\mathsf T}D_6\) is seed-supported too. The primitive output row is literally restricted because \(b_r=0\). Therefore at every retained offseed column \(j\)
\[
  [\widehat A^{\mathsf T}R\boldsymbol\ell]_j=b_j\int_{c_j}^1 G .
\]
The actual retained \(\boldsymbol\ell\) is zero on seeds by its genuine fit. This is the exact causal right rule required at any original live receiver, not an assertion of quietness at that column in the uncorrected \(N\)-formula.

There are now exactly ten retained offseed slots, with the original living sites and literal endpoints. The entire ordinary protected \(E_7\) trace, nonzero uniform fifth trace, genuine grade ranks and invariant gains, ordinary scalar moments, actual forward masked discrepancies, original weighted higher probe pairings, and paid right reads are precisely the [audited ten-slot proof data](../erk16-real-rank-seven-high-seed-supported-closed/README.md#4-audit-the-complete-ten-offseed-slot-proof-on-these-data). That chain excludes them. No other original high fifteen-seed support pattern is inferred from this argument.
