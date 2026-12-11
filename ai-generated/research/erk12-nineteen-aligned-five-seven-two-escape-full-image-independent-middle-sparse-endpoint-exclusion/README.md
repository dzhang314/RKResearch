# Anchored clock pairing forbids all sparse middle-endpoint columns

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker width-nineteen real ERK12 chart, with its actual fresh/repeat first-seven inlet descriptions. This argument applies to **all** uniform and nonuniform scalar pool branches. It strengthens the earlier [hidden endpoint and uniform hull theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-hull-and-hidden-endpoint/README.md) and [causal rank-three theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-causal-rank3-and-all-cross-fresh-exit/README.md).

We prove:

1. Both actual grade-five zero-inlet spaces restrict injectively to the five middle sites, in every pool branch.
2. Their two pure hidden annihilator lines have nonzero forward first and reflected last middle entries. Thus there is no hidden-zero endpoint to evaluate: the earlier conditional cubic gate is automatically unneeded in this chart.
3. The rank of the actual strict middle \(5\times5\) matrix equals the rank of its \(4\times4\) once-advanced scalar pairing \(G_A\). The grade-four causal commutator identities are exact on the middle, with or without nonsingularity of \(G_A\).
4. In particular the **entire both-fresh zero-pool exactly-one-overlap chronology is impossible**, by the positive three-step pairing and the clock census. In the remaining one-fresh/no-cross chronology the analogous three-step pairing must vanish, giving a new low-degree equation linear in the repeated harmonic clock.

These are new exact scoped results. The unrestricted real ERK12 interval remains **19--20**. Written algebraic proof and small rational matrix replay, not native Lean.

## 1. Three full anchored pairings

Use the complete anchored polynomial bases \(X^j\) and \((1-X)^i\), \(1\le i,j\le5\), for forward and reflected scalar models. The two true four-dimensional model spaces are hyperplanes in these five-dimensional spaces, with defining nonzero row functionals \(\ell_f,\ell_r\) from the genuine inlet theorem.

The three full pairing matrices in these bases have entries
\[
\begin{aligned}
B_J(i,j)&=\int_0^1(1-X)^i J[X^j]\,dX=\frac{i!j!}{(i+j+2)!},\\
B_0(i,j)&=\int_0^1(1-X)^i X^j\,dX=\frac{i!j!}{(i+j+1)!},\\
B_C(i,j)&=\int_0^1(1-X)^i X^{j+1}\,dX=\frac{i!(j+1)!}{(i+j+2)!}.
\end{aligned}
\]
Here \(J\) denotes integration from zero. Their product and once-advance restrictions to the two hyperplanes are paid by order twelve: each scalar model has grade at most five, and either one extra clock or one extension adds one grade. These are exactly the ordinary, clock and once-advanced actual middle pairings, since the prefix/suffix zero conditions and strictness eliminate the outside-middle contributions.

Put \(D_*=\operatorname{diag}(2,3,4,5,6)\). Two immediate numerical identities are
\[
B_C=B_JD_*,\qquad B_0=D_*B_J+B_JD_* .                     \tag{1}
\]
The rational matrix \(B_J\) is invertible (its determinant was already verified in the previous packet). The replay computes the following fixed matrix exactly:
\[
T=B_J^{-1}D_*B_J=
\begin{pmatrix}
38&2&0&0&0\\
-360&-3&3&0&0\\
1200&0&-4&4&0\\
-1650&0&0&-5&5\\
792&0&0&0&-6
\end{pmatrix}.
\]
The key fact is only its simple last four columns:
\[
(\ell T)_j=j\ell_{j-1}-(j+1)\ell_j,\qquad 2\le j\le5.     \tag{2}
\]

## 2. Middle restriction is always injective

Let \(\mathcal P_f=\ker\ell_f\) be the forward scalar model hyperplane. Suppose a nonzero actual suffix-zero grade-five column on the reflected side vanished on the entire middle. Its scalar model has a nonzero coefficient column \(d\), because the actual zero-inlet model theorem identifies this space with its scalar model space. The actual column is supported only in the first seven sites.

Pairing it against any forward zero-inlet column after one advance, or after a clock multiplication, gives zero by the original strict prefix zeros. Thus both \(d^{\mathsf T}B_J\) and \(d^{\mathsf T}B_C\) vanish on \(\ker\ell_f\). Since \(B_J\) is invertible and \(\ell_f\ne0\),
\(d^{\mathsf T}B_J=\mu\ell_f\) for some \(\mu\ne0\). Equation (1) then says \(\ell_fD_*\) is proportional to \(\ell_f\), impossible if that row has two distinct nonzero entries.

For a fresh inlet, \(\ell_{f,j}=j p^{j-1}-\rho\delta_{j1}\), with \(p=2t\ne0\) and \(\rho\ne0\); all four entries \(2\le j\le5\) are nonzero. For a repeat inlet it is \(\ell_{f,j}=a^j-Mp^j\), where \(a,p\) are distinct nonzero harmonic pair labels and \(M=D_5(a)/D_5(p)\ne0\). Two consecutive components cannot both vanish: their ratio equations would force \(a=p\). Hence this row also has at least two nonzero entries. In either case proportionality is impossible since the five diagonal entries of \(D_*\) are distinct.

This proves rank four of the reflected actual middle restriction, and reflection proves the forward one as well. There is no local clock-count requirement in this argument, and no assumption on either middle matrix determinant.

## 3. No genuine middle endpoint is a sparse column in the opposite zero-inlet space

Let \(V\) be the rank-four actual reflected suffix-zero middle space, and let \(z_f\ne0\) be its pure forward hidden annihilator, i.e. \(V^{\mathsf T}B_M z_f=0\). Such an actual pure hidden column was constructed in the earlier hidden-pairing theorem; its nonzero middle restriction there uses only the local peer rank and paid pure moments and also transfers to the uniform branch. The rank-four result of §2 shows that its annihilator line is exact.

Suppose \(z_f\) vanished at the first middle coordinate. Then the first coordinate axis vector lies in \(V\), because \(V\) is precisely the weighted annihilator hyperplane of \(z_f\). Hence there exists an actual suffix-zero grade-five column whose middle restriction is a nonzero multiple of that first coordinate axis. Let \(d\ne0\) be its scalar model coefficients, and \(x\) the numerical clock at the first middle stage.

Pairing this column against the first advance of any original prefix-zero column is zero by the strict first middle row. Thus \(d^{\mathsf T}B_J=\mu\ell_f\), \(\mu\ne0\), just as above. Pairing instead against its clock-multiplied column equals \(x\) times the ordinary pairing, because the reflected column has only that one middle coordinate. Hence \(d^{\mathsf T}(B_C-xB_0)\) vanishes on \(\ker\ell_f\). By (1) and (2) there is a scalar \(\gamma\) with
\[
(1-x)\ell_f D_*-x\ell_f T=\gamma\ell_f .
\]
Reading the last four entries yields the particularly simple recurrence
\[
\boxed{(j+1-\gamma)\ell_{f,j}=xj\ell_{f,j-1},\qquad j=2,3,4,5.}     \tag{3}
\]
This equation has no solution for either genuine inlet type.

For a fresh inlet, use \(j=3,4\) and divide by the nonzero \(j p^{j-1}\). These two equations give \(x/p=1\) and \(\gamma=2\). But the \(j=2\) equation then gives \(2p=2p(1-\rho)\), so \(\rho=0\), contrary to the true distinct nonzero harmonic labels. Thus the first hidden read cannot vanish.

For a repeated inlet, substitute \(\ell_{f,j}=a^j-Mp^j\) in (3):
\[
\bigl((a-x)j+(1-\gamma)a\bigr)a^{j-1}
-M\bigl((p-x)j+(1-\gamma)p\bigr)p^{j-1}=0
\quad (j=2,3,4,5).
\]
The four columns \(j a^{j-1}, a^{j-1}, j p^{j-1}, p^{j-1}\) on these four consecutive integers have confluent Vandermonde determinant \(a^3p^3(p-a)^4\ne0\), also verified explicitly in the replay. Therefore all their coefficients vanish, in particular \(a-x=0\) and \(-M(p-x)=0\). This forces \(a=x=p\), contradiction. Again the first hidden read cannot vanish.

Reflection gives the corresponding nonzero last middle read of the pure reflected hidden column \(z_r\). The entire argument uses real field arithmetic (in fact characteristic zero suffices for the displayed fixed rational identities), and no information about the unknown amplitudes or the numerical clock hull.

## 4. Consequences for actual middle rank and three-step pairings

Let \(U,V\) be the actual rank-four middle column spaces with the usual annihilator lines \(z_r,z_f\), respectively. Since \(z_r\) has nonzero last read, the first four rows of \(U\) have rank four. Indeed a vector of \(U\) supported only at the last coordinate would have nonzero pairing with \(z_r\). Likewise the last four rows of \(V\) have rank four because \(z_f\) has nonzero first read.

The actual strict middle matrix \(A_M\) has zero first row and zero last column. Its only possibly nonzero block is its four-by-four last-row/first-column block. The once-advanced pairing
\[
G_A=V^{\mathsf T}B_M A_M U
\]
is the product of that block with two invertible four-by-four matrices, by the just-proved extreme restrictions and the nonzero weights. Thus
\[
\boxed{\operatorname{rank}A_M=\operatorname{rank}G_A\ge3.} \tag{4}
\]
The last lower bound uses the anchored hyperplane pairing theorem from the previous packet. This equality holds without any scalar pool assumption, and not merely when \(G_A\) is invertible.

At each end the paid grade-six pure commutator of the grade-four seed,
\((AC-CA+A^2)u\), lies in its one-dimensional hidden middle annihilator, as established earlier. Its first middle read in that orientation is zero by strictness. The hidden extremal read is nonzero by §3, hence the commutator is exactly zero on the middle. This now requires no nonsingularity assumption on \(G_A\).

If both inlets are fresh, the actual paid three-step pairing is strictly positive by the previous theorem, since the scalar seeds are \(f=X^2(X-p)^2\) and \(g=(1-X)^2(X-q)^2\). Let \(j\) and \(k\) be the first nonzero forward-seed middle index and last nonzero reflected-seed middle index. A nonzero three-step pairing requires a genuine ordered four-index path between them, so \(k-j\ge3\). If the two adjacent clock differences \(c_j-c_{j+1}\) and \(c_{k-1}-c_k\) are both nonzero, the exact commutator identities force both corresponding subdiagonal taps zero. But every four-index path in these at most five positions uses one of those two taps, contradiction.

Thus there must be a complete adjacent equal-clock pair at one of the indicated support ends. In the zero-pool both-fresh chronology with exactly one cross singleton match, the number of new complete pairs in the middle is zero, and all five middle clocks are distinct. This excludes that **entire chronology**. No computation over the continuous harmonic parameters is needed.

The same reasoning has a further exact consequence when one inlet is fresh and one repeats. If the five middle clocks are all distinct, the paid three-step pairing must vanish, regardless of its sign. Orient the fresh inlet forward, with scalar seed \(f=X^2(X-p)^2\), and the repeat reflected, with first half \(r=1-u\), paired clock \(q=1-2u\), repeated clock \(a\). Its grade-four seed is a nonzero scalar multiple of
\[
g=(1-X)(X-r)(X-q)(X-a).
\]
Therefore an actual tableau in this case satisfies
\[
\boxed{\displaystyle
0=\int_0^1(1-X)(X-r)(X-q)(X-a)J^3[X^2(X-p)^2](X)\,dX .} \tag{5}
\]
This is a rational polynomial equation **linear in \(a\)**, with the other coefficients depending only on \(p,u\). In particular it applies to the remaining zero-pool one-fresh/no-cross unequal-scale chronology (which has no complete middle pairs). No assertion about invertibility of the linear coefficient in (5) is made here. It is a much smaller additional eliminant for that chart than the earlier fresh pair-norm resultant alone.

## Replay

The exact rational replay verifies (1), the matrix \(T\), the repeat confluent determinant and the fresh recurrence implications. The support, rank and path arguments are the algebraic proof above and the previously verified finite path enumeration.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
