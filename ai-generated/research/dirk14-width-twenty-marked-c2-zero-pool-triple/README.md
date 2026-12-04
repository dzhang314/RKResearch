# Marked width-20 DIRK14 with zero pools: only one proper dirty triple remains

**Scope.** Let an original real ordinary lower triangular order-14 tableau have width 20, \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\), and all numerical pools of the genuine \(q\in\operatorname{Ann}E_{11}\setminus\{0\}\) vanish. The preceding non-\(C(2)\) exclusion then forces \(C(2)\), so there is a literal first zero clock/row and unit pure advance \(F_7=F_6+CF_6\). We reduce the original remaining zero-pool family to one proper dirty triple on the fixed Lobatto mesh, with an explicit physical ordering restriction. We do not exclude that triple or the general width-20 tableau.

Use \(F_j,E_j\) for genuine pure and numerical spaces, grade equal to tree order minus one, and \(C=\operatorname{diag}(\mathbf c)\). The [terminal-one normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) leaves all actual spaces used below unchanged, gives leading reflected defects zero and \(A\mathbf e_s=0\), and pays the genuine terminal-zero \(q\)-polynomial bands through degree seven of the adjoint grade. A bar again denotes only linear restriction to the first nineteen coordinates. A \(q\)-dirty coordinate has \(q_i\ne0\); a *clean* coordinate here means \(b_i\ne0,\ q_i=0\), other than the terminal. The literal joint-zero nonterminal axes have \(b_i=q_i=0\).

## 1. The actual clean count is at most two, with at most one proper clean row

The [unit-case zero-pool mesh proof](../dirk14-width-twenty-marked-nonc2-zero-pools-complete/README.md#1-transfer-of-the-actual-zero-pool-census-to-the-unit-pure-case) first gets seven nonterminal numerical \(b\)-live labels with degree-seven scalar
\[
             S=K_6^{(1)}(x,1)+(1/b_s-49)L_7 .
\]
This part does not assume the forward defect is nonzero. The actual representation \(\mathbf e_s=b_s S(c)+f_s\), \(f_s\in F_7\), evaluated at the literal first origin, gives \(S(0)=0\). The endpoint identities \(K_6^{(1)}(0,1)=7,\ L_7(0)=-1\) therefore give \(b_s=1/56\) and \(S=xL_7'(x)\). So the seven contributing nonterminal labels are \(0\) and the six distinct interior roots of \(L_7'\); the terminal value is the Lobatto endpoint one. Weighted \((1-x)\)-quadrature on the seven nonterminal labels is exact through degree twelve with positive weights.

Every clean coordinate must occur at one of those labels. Indeed the actual whole-clock indicator lies, when restricted, in \(\bar E_6\) under the zero-pool hypothesis. At a clock whose weighted \((1-c)b\)-pool is zero, its scalar component would be zero by the weighted Gram, making it a restricted true pure \(F_6\) vector. That contradicts its value one at a clean coordinate: the true \(b F_6\subset q\mathcal P_4(1-C)\) kills the \(F_6\) value there. This also excludes clean nonterminal rows at clock one.

For a clean row \(j\), the exact retained scalar reconstruction of the coordinate vector is the degree-six cardinal \(H_j\) for those seven labels. Indeed the weighted kernel reproduces \(b_j(1-c_j)\) times evaluation at that label, and \(H_j(c_j)=1\) since \(F_6\) vanishes there. This fixes the whole node weight on that clean row and also makes two clean rows at one clock impossible. Lifting the representation may add a multiple of \(\mathbf e_s\), which has zero \(A\)-image. Therefore at every clean row \(i\), \(A_{ij}=(JH_j)(c_i)\) because the actual \(F_7=F_6+CF_6\) vanishes there. Every ordered pair of distinct proper Lobatto roots gives a nonzero such primitive. The exact check is the symmetric product of 30 numerators \(\int_0^\zeta S(x)/(x-\xi)\,dx\) with \(\xi\ne\zeta\) among the six roots of \(L_7'\); split primes 1237 and 1361 give products 578 and 1033. The leading coefficient and primitive denominators are units there, and all six roots are distinct. The symmetric-polynomial reduction certifies nonvanishing for the characteristic-zero class, without reducing an arbitrary tableau. Thus two proper clean rows violate triangularity in one direction. At most a single proper and a single origin clean row are possible.

## 2. The seven-label core must have a non-indicator local direction

As in the [proved retained band](../dirk14-width-twenty-marked-delta-one-zero-pool-mesh/README.md#2-all-nine--and-eight-label-possibilities-are-impossible), \(\bar E_6\) contains every whole-clock constant and \(\bar E_7=\mathcal P_6(\bar c)\oplus\bar F_7\). Let \(U\) be the maximal clock-invariant subspace of \(F_6\), \(r=6-\dim U\). The true one-exit pure and retained ordinary bands give
\[
   F_6=U\oplus w\mathcal P_{r-1}(c),\quad
   F_7=U\oplus w\mathcal P_r(c),\quad
   \bar E_j=\mathcal P_6(\bar c)\oplus\bar U\oplus\bar w\mathcal P_{r+j-7}(\bar c)
                       \quad(6\le j\le12).
\]
The same band proof applies because \(\mathbf e_s=b_s S(c)+f_s\) eliminates the scalar degree-seven direction on the restriction, and \(F_7\) is already terminal-zero. The \(\sigma_x=\sum_{c_i=x}q_iw_i\) are nonzero at every dirty label by the full \(E_{12}\) rank, and their vanishing moments through \(r+4\) require at least \(r+6\) dirty labels. Each dirty label uses at least two physical rows, so there are seven, eight or nine labels.

At most two clean weights outside the \(q\)-support implies at least five of the seven contributing nonterminal labels keep nonzero \(b\)-mass on dirty raw coordinates. For \(f\in F_k\), \(k=4\) or 5, the actual product tests give \(q f=qP_k(1-c),\ bf=qQ_{k-2}(1-c)\). Pooling the latter gives a zero of \(P_k\) at each such retained contributing label. Thus \(F_4\) is jointly pointwise silent (\(qf=bf=0\)), and all of it lies in the literal joint-zero coordinate space \(K\). At nine dirty labels only one retained coordinate can be joint-zero, contradicting \(f_4\ge2\). At eight labels at most three retained rows remain outside the dirty support; two already must be literal joint ghosts. Then at most one clean weighted row exists, giving at least six retained contributing dirty labels and hence making \(F_5\) joint silent too. That forces \(F_5=K\) dimension three, \(f_4=2\); the [two-debut exact primitive rank test](../dirk14-width-twenty-tight-quadratic-nonzero-pools/README.md#3-the-true-fourth-to-fifth-advance-contradicts-the-coordinate-mask) works with these dimensions, contradicting rank at most one. Thus there are seven labels, \(r=1\), \(\dim U=5\).

Here \(F_6=U+\mathbb Rw,\ F_7=U+w\mathcal P_1\) and \(F_5\subset U\) by the true clock cap. Also \(bU=0\) pointwise, by localizing in \(U\) and using \(bU\subset q\mathcal P_4(1-c)\) and the six other dirty labels. Every joint-zero retained axis belongs to \(U\): it is in \(\bar E_6\) by \(q=0\), its true scalar component is zero by the weighted Gram, and \(F_6\) is genuinely terminal-zero.

A general observation here is that \(U\) cannot be spanned by disjoint physical indicators of whole same-clock masks. Indeed the first actual origin is not in their support since **every** true \(F_6\) vector vanishes at the first row. At the first three distinct proper clocks \(a_1,a_2,a_3\) outside those masks, use \(p=x\prod_j(x-a_j)Q(x),\ \deg Q\le2\), so \(\deg p\le6\). Its exact values on those masks are a genuine vector in \(U\subset F_6\). Subtract them, making the input vanish through the entire prefix. The grade-seven error then gives the three read values \(-Jp(a_j)\), independently by the four-double-root argument in degree seven. But the true outside \(F_7\) trace has only the affine head and dimension at most two. This excludes all such mask spaces, irrespective of the ranks of \(F_4,F_5\) inside them.

The actual \(f_5\) is three or four: if it were five it would equal invariant \(U\), whose outgoing two-detector gain forces \(f_6\ge7\). If \(f_5=4\) and \(F_5\) is noninvariant, \(U=F_5+CF_5\) by dimensions; the genuine pointwise \(qF_5\) polynomial identity makes every \(U\) member constant on its dirty coordinates at each clock. Subtracting its joint-ghost coordinates, its nonzero local value is therefore a multiple of the literal dirty-block indicator at an all-weight-zero dirty block. Along with \(K\) these are disjoint masks, impossible by the preceding observation. If \(f_5=4\) and \(F_5\) is invariant, localize \(f\in F_5\) at each clock; its dirty value is constant and \(q^{\mathsf T}(wf)=0\) by the grade-eleven product. Since every \(\sigma_x\ne0\), it is dirty-zero there; thus \(F_5\subset K\). If \(f_5=3\), \(f_4=2\) and \(F_4\) is not invariant (the genuine grade-four outgoing two-detector cut contradicts a unit increase if invariant), so \(F_5=F_4+CF_4\subset K\). When in this last case \(\dim K=3\), the two-debut test on \(F_5=K\) rules it out just as above.

It follows \(\dim K\ge4\), and five is impossible since then \(U=K\) has actual coordinate masks. Hence **\(\dim K=4\)**, \(F_5\subset K\). In the \(f_5=4\) case, \(F_5=K\) and the two-debut test also rules out \(f_4=3\). We have \(f_3,f_4,f_5=1,2,3\) or \(1,2,4\).

## 3. The only extra direction has two unequal amplitudes on a delayed proper triple

Now \(U\) adds only one dimension to the four coordinate axes. Localize this extra direction at its clock and remove its \(K\) coordinates. The resulting vector \(v\) is supported on the dirty coordinates of one clock, vanishes wherever \(b_i\ne0\), and satisfies \(q^{\mathsf T}v=0\). A dirty singleton would not support it. On a dirty double the two \(q\) entries are opposite, so the two amplitudes would be equal, again producing a genuine indicator mask with \(K\), impossible. Since nineteen slots have fourteen dirty rows and at least four ghosts, at most one extra dirty raw slot is available: the chosen clock is a triple.

There are therefore exactly fifteen dirty rows, four literal joint-zero axes and no weighted clean rows. The seven dirty labels must be the seven nonterminal Lobatto weight labels since there is no other support for these weights. In particular the triple has nonzero total \(b\)-mass. It follows \(v\) has exactly two nonzero amplitudes on two dirty rows of the triple, both weight-zero; the third carries its full nonzero ordinary weight. Those two amplitudes differ: otherwise their two \(q\) entries would cancel and the remaining triple \(q\) entry would vanish, against real dirty support. At the b-live triple row, \(w\) also vanishes: \(b w=qP_4(1-c)\), whose multiplier is zero at the triple clock because of the two b-zero dirty rows. Thus all actual \(F_7\) vectors vanish on the live triple row.

Finally let \(Z\) be the literal four ghost axes together with the two physical rows supporting \(v\), and let \(a_1,a_2,a_3\) be the first three distinct proper clocks in the physical complement of \(Z\). At each of the following tentative placements use \(p=x\prod_j(x-a_j)Q,\ \deg Q\le2\). Its \(K\)-values can always be refunded using actual \(K\subset F_6\).

* If the triple clock is zero, \(p\) vanishes on its two \(v\)-coordinates automatically.
* If the \(b\)-live triple row is at one of \(a_1,a_2,a_3\), \(p\) also vanishes on its two other copies.
* If neither \(v\)-coordinate is present before the third of those debuts, neither needs a refund in the prefix.

In each placement the corrected input is zero through the third actual debut. The exact grade-seven primitive reads at the three unmasked rows have rank three by the same root count, whereas \(F_7\) outside \(Z\) is at most the affine head of rank two. Thus all three placements are impossible: the triple clock is proper, at least one weight-zero copy precedes the first three proper unmasked debuts, and the b-live carrier at that clock strictly follows all three.

This is a true necessary chronology, not a proof of existence or a global lower-bound increase. In particular the unequal two-amplitude direction is not treated as a literal mask, and neither raw row is silently folded.

## Replay

Both exact modes verify the fixed Lobatto proper-pair products and the retained dirty/triple rank ledger using independent arithmetic. The actual order, Gram and physical-prefix statements above are mathematical, not a new Lean-native whole-tableau claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
