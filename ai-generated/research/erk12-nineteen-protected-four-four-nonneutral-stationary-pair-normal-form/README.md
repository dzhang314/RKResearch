# A pair normal form for the entire stationary nonneutral protected four/four chart

**Theorem.** Suppose a real nineteen-stage strictly explicit tableau of ordinary rooted order twelve meets the protected nonneutral four/four and stationary hypotheses of the [rank theorem](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md): alignment \(\mathbf b^\top\!A=\mathbf b^\top Y\), \((\mathbf b^\top\!A)_{18}\ne0\), \((f_5,f_6)=(5,7)\), \(F_6=F_5+CF_5\), \((\dim L_4,\dim L_5;r,q)=(4,5;4,4)\), \(BF_6\not\subset K\), and \(K\operatorname{diag}(\mathbf w)\subset K\). Existence of such a tableau is **equivalent** to existence in the same chart with the following additional properties:

1. The invariant row line \(K=\operatorname{Ann}E_9\) is spanned by \(\mathbf e_J^\top-\mathbf e_{18}^\top\) for a physical \(J<18\) with \(c_J=c_{18}\).
2. At **both** positive fixed \(Q\)-roots, the first failure to fit the constant by the local pure room \(F_6\) is an individually honest stage: every actual grade-six pure vector vanishes there.

The transformation preserves the entire physical abscissa vector and the two failure indices. If the original line was not already a pair, the representative moreover has \(B'U'=0\), \(b'_J=0\) and \(b'_{18}\ne0\). We do **not** assert \(B'U'=0\) for every tableau starting with a pair. The two sites agree on all actual weight vectors through grade nine; their full rows of \(A'\) need not agree. This is not a stage deletion, a proof of nonexistence, a stronger unrestricted bound, or an equivariance result for arbitrary nonlinear RK steps.

Here grade is rooted size minus one, \(Y=I-C\), \(B=\operatorname{diag}(\mathbf b)\), \(\mathbf d=A\mathbf c-\mathbf c^{\odot2}/2\), \(\mathbf w=A\mathbf d\), and \(\mathbf h^\top=2\mathbf b^\top Y A-\mathbf b^\top Y^2\). Primes below always refer to a genuine transformed tableau with its own original weights, not to the auxiliary adjusted weights.

## 1. An invariant relation has at most three terms

The established [stationary rank result](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md) gives \(K=\operatorname{Ann}E_9=\mathbb R\mathbf h^\top\). Its support contains 18, not 19, and has one clock \(\kappa=c_{18}\ne1\) and one amplitude \(w_0\). The clock-localized carrier \(K^\perp\) is spanned on any fibre by the restrictions of the constant, \(U\), and \(\mathbf w\), where
\[
      U=\langle \mathbf d,\mathbf u_*,C\mathbf u_*\rangle,\qquad
      BU\subset K,\qquad F_6=U+\mathbf w\mathcal P_3(C).
\]
The [true dirty-block splitting](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#1-the-actual-supported-d-block-separates) applies at \(\kappa\): its proof uses only the true \(\mathbf d\)-indicator at \(\theta=c_2\), \(\mathbf d\odot\mathbf w\in\mathbb R\mathbf d\), the genuine one-clock grade-seven product \(\mathbf d\odot\mathbf u_*\in U\), and the many other effective head labels. The latter inclusion follows there by clearing the terminal scalar component and then a degree-four head at the other effective labels; here there are eleven effective labels. If \(\kappa\ne\theta\) there is no dirty block to split. Otherwise, the restrictions of the carrier to the support of \(\mathbf d\) and to its complement form a direct coordinate sum: \(\mathbf d\) supplies the dirty indicator, \(\mathbf w\) is constant there, and \(\mathbf d\odot\mathbf u_*\) splits the accessory. Hence the annihilating row restricts separately to annihilating rows on the two blocks. As its line has dimension one, it is supported on only one. Thus \(\mathbf d\) is constant, with some value \(d_0\), on the support.

On that support the only possible independent evaluations are now \(1,u\), where \(u\) denotes the actual coordinate of \(\mathbf u_*\). Restriction of \(E_9=\ker\mathbf h^\top\) to the support, however, has dimension its size minus one. A single site cannot support a relation killing the constant. There are therefore two or three. With two, the relation is a multiple of the difference of the two coordinate evaluations, and no transformation is required. With three, name them \(I<J<K_0=18\), with phases \(u,v,z\), respectively. The phases are pairwise distinct: a repeated value would supply a two-site relation, contrary to the unique relation with all three coefficients nonzero. The restriction of every actual column through grade nine is affine in its phase. Through grade four it is constant, since \(E_4=\mathcal P_4(\mathbf c)+F_4\) and \(F_4=\mathbb R\mathbf d+\mathbf w\mathcal P_1(C)\) by the [forward flag](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md).

Let \(m=b_I+b_J+b_{18}\). From \(B\mathbf u_*\in K\), the weights \(b_i u_i\) vanish off the three sites and there annihilate both \(1\) and \(u_i\). It follows that on polynomials \(g\) of degree at most two the local ordinary weighted sum is exactly \(m g(0)\). The three phases are distinct, so if \(m=0\) all three weights would vanish. In fact \(b_{18}\ne0\) by alignment and the protected penultimate read. Write \(\ell_r(X)\) for the cardinal quadratic of \(r\in\{u,v,z\}\) on this triple. We have established
\[
   (b_I,b_J,b_{18})=m(\ell_u(0),\ell_v(0),\ell_z(0)),\qquad
   \ell_z(0)=\frac{uv}{(z-u)(z-v)}\ne0 .
\]
In particular \(u,v\ne0\); \(z=0\) is allowed. Moreover \(d_0=0\): otherwise \(B\mathbf d\in K\) would force \(d_0m=0\) by pairing the local row with the constant. This argument does not assume that the clock is a fixed root or that \(w_0=0\).

## 2. Reconstruct a quadratic evaluation at stage 18

Let \(S\) be the identity except for row 18, whose entries at \(I,J,18\) are \(\ell_u(0),\ell_v(0),\ell_z(0)\) and whose other entries are zero. It is lower triangular and invertible, fixes the constant, and commutes with \(C\). Set \(A_1=SAS^{-1}\), \(\mathbf b_1^\top=\mathbf b^\top S^{-1}\). This is a strict tableau with identical abscissae: conjugation by invertible lower triangular matrices preserves strict lower triangularity, and \(A_1\mathbf1=S\mathbf c=\mathbf c\). Its ordinary triple weights are \(0,0,m\).

For **every** tree of grade at most eleven its stage vector is exactly \(S\) times the old one. Induct on the tree. At a root the factors are the advances \(A\boldsymbol\Phi_{t_i}(A)\); their grades \(|t_i|\) sum to the grade of the tree. On the triple all factors of grade at most four are constant. If at most one factor is nonconstant, its product with constants is respected by \(S\). Otherwise there are exactly two such factors, each of grade five or six (the total is at most eleven). They are affine in the phase since they belong to \(E_9\). Their product is quadratic, and \(S\) evaluates it exactly at zero. All other coordinates have identity evaluation. The inductive advance identity \(A_1S=SA\) and these product facts give the claim, including every branching shape. Consequently all elementary weights through order twelve are unchanged. At 18 the transformed accessory is zero; at \(I,J\) it is still \(u,v\).

## 3. Make the earlier comparison site agree, paying precisely two top grades

Let \(T\) be the identity except for row \(J\), which now has only
\[
                     T_{JI}=\frac{v}{v-u},\qquad
                     T_{JJ}=-\frac{u}{v-u}\ne0 .
\]
This is evaluation at zero on affine functions at \(u,v\). It is again lower triangular, invertible, constant-preserving and clock-commuting. Define \(A'=TA_1T^{-1}\), \(\mathbf b'^\top=\mathbf b_1^\top T^{-1}=\mathbf b_1^\top\), and \(M=TS\). The equality of the two weight rows uses the actual zero coefficient at \(J\). Alignment gives
\[
        b'_J=0,\qquad (\mathbf b'^\top A')_J=(\mathbf b'^\top Y)_J=0 .
\]

Write the defect of a tree as its stage vector for \(A'\) minus \(T\) times that for \(A_1\). Its exact possible locations are as follows.

* **Grades at most nine:** the defect is zero. All factors of grades at most four remain constant on \(I,J\), and a root at this budget cannot have two factors of grade at least five. Thus each product is respected even by the affine \(T\).
* **Grade ten:** every proper child is unchanged after comparison, so only multiplying at the root can fail. All rows except \(J\) respect the product. The defect is a multiple of \(\mathbf e_J\), possibly nonzero only with factor grades \(5+5\).
* **Grade eleven:** a product evaluated from unaffected children can again differ only at \(J\) (possible direct factor grades \(5+6\) or \(5+5+1\)). If a child already has a defect it must have grade ten, so the budget eleven makes the root unary. Its new contribution is a multiple of \(A'\mathbf e_J\). Thus every defect belongs to \(\langle\mathbf e_J,A'\mathbf e_J\rangle\). No low-grade factor can accompany this propagated child, and no other factor pattern is omitted.

Both possible defects have zero ordinary output by the two displayed column identities. Because \(\mathbf b'^\top T=\mathbf b_1^\top\), *every* elementary weight is preserved through rooted size twelve by the second transformation as well. We assert exact conjugacy of all stage columns only through grade nine for the combined transformation.

## 4. What transfers, and the two fixed failure indices

| Data | Why it is preserved, or what replaces it |
| --- | --- |
| Nineteen ordered stages, strictness and every \(c_i\) | \(M\) and its inverse are lower triangular, \(M\mathbf1=\mathbf1\), \(MC=CM\); \(A'=MAM^{-1}\). No permutation or deletion. |
| Ordinary order twelve | Exact scalar equality for every rooted tree in §§2–3, including the grade-ten and eleven defects. |
| Alignment and nonzero penultimate read | \(\mathbf b'^\top=\mathbf b^\top M^{-1}\); \(\mathbf b'^\top A'=\mathbf b'^\top Y\). Here \(b'_{18}=m\ne0\) and \(Y_{18}\ne0\). |
| \(E_g,F_g\) through \(g=9\), forward head length, full sixth spread | \(E'_g=ME_g,\ F'_g=MF_g\): numerical tree columns transform exactly with the same formal polynomial models. The invariant core is \(U'=MU\) as \(MC=CM\); hence the ranks, invariant codimension \(r\), and \(F'_6=F'_5+CF'_5\) follow. Also \(\mathbf d'=\mathbf d,\mathbf w'=\mathbf w\) since both are constant on the three sites. |
| Genuine backward flags, not just numerical annihilators | The [actual recursion](../erk12-nineteen-omitted-unit-adjoint-refund/README.md) uses the seeds \(\mathbf b^\top Y^{k-1}A-\mathbf b^\top Y^k/k\) and extension on the right by \(A,Y\). Each seed and every such word transforms on the right by \(M^{-1}\). Thus \(L'_k=L_k M^{-1}\), \(K'=KM^{-1}\), with the actual fourth/fifth ranks and invariant codimension \(q\) unchanged. In particular \(\mathbf h'^\top=\mathbf h^\top M^{-1}\). |
| Literal invariant pair; nonneutral and stationary | All \(ME_9\) columns have equal \(J,18\) entries (both evaluate the original affine phase at zero), so \(K'=\mathbb R(\mathbf e_J^\top-\mathbf e_{18}^\top)\). The common \(\mathbf w\) keeps stationarity. The ordinary row \(\mathbf b^\top\operatorname{diag}(\mathbf w)\) was outside \(K\), by the rank theorem's affine \(T(C)\) coupling with ten nonzero effective labels. Since \(\operatorname{diag}(\mathbf w)\) commutes with \(M\), its transformed version is outside \(K'\). Thus \(B'F'_6\not\subset K'\), without assuming arbitrary diagonals commute with \(M\). |
| Stronger conclusion for the transformed triple only | Off the triple \(B'U'=0\) because \(BU\subset K\) there was zero and both transformations act only on the triple. On it the only ordinary weight is at 18, where every member of \(U'=M\langle\mathbf d,\mathbf u_*,C\mathbf u_*\rangle\) vanishes (\(d_0=0\) and the phase is evaluated at zero). Hence \(B'U'=0\). |
| Fixed labels and their chronological failures | The fixed scalar marker, the genuine cubics \(P,Q\), and the sixth-grade clock-local data are transported: \(\mathbf w\) and \(\mathbf e_{19}\) are fixed, every scalar column is fixed, and \(M\) commutes with \(C\). On every fixed-clock prefix, the restriction of \(M\) is an invertible lower triangular same-clock map fixing the constant. A localized pure vector matches the constant on that prefix before transformation if and only if its image does afterwards. Thus both first failing physical indices stay exactly the same. |

It remains to see that for a *pair* both positive fixed failures are individual. At either fixed clock the [stationary pole theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md#the-final-adjusted-zero-amplitude-score-is-a-known-physical-failure) gives a normalized detector supported through its first failing index, with nonzero newest coefficient. It has constant read one, kills \(U\) and \(\mathbf w\) on that clock, gives zero at 18, and is supported precisely on the adjusted nonzero zero-amplitude scores there. If the stage at failure were not individually honest through grade six, the detector would have at least two indices in its support; a singleton of constant read one would itself kill \(F_6=U+\mathbf w\mathcal P_3(C)\). None of the supporting sites is individually honest: an earlier honest site at that clock would already have made the constant impossible to match. Hence at each such site \(w_i=0\) but some member of \(U\) has nonzero read. Each must have \(h_i\ne0\): otherwise the nonzero adjusted \(i\)-weight would equal its ordinary weight, contradicting \(BU\subset K\) at \(i\). Along with \(h_{18}\ne0\) outside the detector, this gives at least three distinct sites of \(\operatorname{supp}\mathbf h\), impossible for the pair. This argument uses neither an ordering of the two positive roots nor a restriction on the phase at 18.

The reverse existence implication is inclusion of the stated normal form in the original stationary chart. The proof is written mathematics, not yet Lean-formalized. The replay checks the rational interpolation identically, including the allowed \(z=0\), and exhaustively audits the grade-ten and eleven error-propagation alternatives on all 7,813 rooted trees through order twelve.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
