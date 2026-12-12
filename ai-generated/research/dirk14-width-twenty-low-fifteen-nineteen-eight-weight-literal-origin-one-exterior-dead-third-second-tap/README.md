# The dead-third row needs its second live input

In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((12,15,19,20)\), eight ordinary weights, a weighted literal first class and one weighted exterior singleton, suppose the third proper retained debut is head-dead. Let \(a,b\) be the earlier two proper retained clocks in physical order, and \(r\) the dead clock.

* The second live raw, of clock \(b\), is at physical stage \(7\) or \(8\).
* The actual dead row \(9\) has a **nonzero tap into the second live raw** of clock \(b\).
* If the two live raws are at stages \(7,8\), this row also has a nonzero tap into the first live raw.

These are exact source-only exclusions and restrictions on the dead-third chart, not a closure of the remaining nonzero-tap cases.

## 1. The original prefix and its first adjoint row

By the [dead-prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md), the original dead raw is the physically weighted stage \(9\), has proper clock \(r\ne0\), and has diagonal zero. All five exterior ghost raws precede it, none is a non-ghost physical class, and there is no pair completion in this prefix. The literal origin, the five ghosts, and the two earlier live proper rows are all eight preceding raws. The rank-four \(U=\ker_K\alpha\) is noninvariant on the five physical ghost axes, and
\[
             F_4=\ker_K(\alpha,\alpha C,\alpha C^2),\qquad
             F_3=\ker_K(\alpha,\alpha C,\alpha C^2,\alpha C^3).
\]
The actual ghost tap row at stage \(9\) is \(\kappa\alpha\) with \(\kappa\ne0\). Its scalar primitive identity holds for every polynomial of degree at most six, by physically weighted \(F_7\) vanishing. In particular normalized output weights on ghost raws of the leading order-seven prefix are proportional to \(\alpha\).

We use the following exact first adjoint identity **before** any deletion of one of the live raws. The literal scaled stiffly accurate prefix through row \(9\) is genuine order seven, and its \(E_5\) is full by the dead-prefix theorem. Therefore its first adjoint row \(b^{\mathsf T}A-b^{\mathsf T}(I-C)\) is zero by the order-seven extension and rooted-sum tests. Deleting the zero-output last row \(9\) does not alter this row on any retained column: its own output weight is zero, and no earlier row has a tap into it. Thus in the actual trimmed order-seven width-eight tableau we already have
\[
                         \widehat b^{\mathsf T}\widehat A
                                   =\widehat b^{\mathsf T}(I-\widehat C).
\tag{1}
\]
This exact \(D_1'\) identity is separate from the \(D_2'\) identity used only after a later full-rank proof.

## 2. The live raws cannot be consecutive at 5 and 6

The first live proper raw is no earlier than stage \(5\). The [three-early-ghost argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-low-clock/README.md#1-physical-prefix-and-real-affine-identities) uses only exact \(C(5)\) at the first non-ghost proper row and vanishing of the actual \(A\mathbf g,AC\mathbf g\) there, so it applies before a dead third as well. A pair completion at zero cannot insert another non-ghost raw before it.

If \(a,b\) were stages \(5,6\), the physical ghosts at stages \(7,8\) would be later than both. Neither of these late axes can be inactive under \(\alpha\): its axis would then lie in \(F_3\) by the four moment kernel, and the rank-one \(F_3\) would be that late axis. But the actual cubic head has nonzero value \(c^3/6\) at the earliest physical nonzero clock \(c\), by \(C(2)\), and this is earlier than either late ghost. Nor can two \(\alpha\)-active later ghosts have the same clock: a nonzero vector supported on those two axes whose \(\alpha\)-sum is zero would be in all four moment kernels, forcing the same late support for \(F_3\). Thus the two actual later ghost coefficients are active at distinct clocks.

The ghost tap row at either non-ghost live raw annihilates \(F_4\), since \(AF_4\subset F_5\) and \(F_5\) is supported on ghosts. It is therefore \(\alpha\) multiplied by a quadratic in the clock. Lower triangularity forces both quadratics to vanish at both later active ghost clocks. Hence the two actual ghost tap rows are proportional (allowing a zero row). For \(P\in x(x-a)(x-b)\mathcal P_1\), all their non-ghost input values including their own diagonals vanish. Exact scalar primitives through input degree four give output values \((\mathcal JP(a),\mathcal JP(b))\) which would consequently span at most one dimension. In fact they span two: a kernel primitive of degree at most five would have double zeros at \(0,a,b\) (both value and derivative), so would vanish identically. This contradiction gives the second live raw at stage \(7\) or \(8\).

## 3. A zero output weight at the second live raw creates a forbidden seven-stage prefix

Suppose that the original weighted row \(9\) does not tap the raw at \(b\), equivalently its weight in the scaled trimmed output is zero. If \(b\) is physical stage \(8\), this row can be deleted as a last zero-output row. If it is stage \(7\) and stage \(8\)'s output is also zero, deleting both last zero-output rows would give a six-stage order-seven method, contrary to the [native seven-stage floor](../../lean/evidence/reviewed-native-dirk-uniform/README.md). Otherwise stage \(8\) has a nonzero output weight. Equation (1) at column \(7\) then forces \(\widehat A_{8,7}=0\), so every retained row is independent of the zero-output row at \(b\). It can be deleted exactly, by restriction of the true rooted recursion. In either viable deletion the resulting genuine order-seven tableau has seven actual retained raws, the ghosts and the non-ghost clocks \(0,a\). Its first adjoint row is still zero, since (1) restricts across a deleted zero output with no retained dependency.

Its \(E_4\) is full by the same two-clock Gram calculation as in the [dead-second tail proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-tail/README.md#1-an-exact-gram-condition-for-the-trimmed-prefix). To check the transfer, a row killing the new trace \(E_4\) is quadratic in the clock times \(\alpha\) on the five ghost axes. Pair it with \(x(x-a)\{1,x,x^2\}\). The original weighted row \(9\) still calibrates these ghost evaluations and their first two clock multiples by exact primitives at \(r\): the only other non-ghost taps are at \(0,a\), where the input is zero, and the raw at \(b\) and own diagonal have zero taps. The input degrees are at most six. The scaled three-by-three moment determinant is the nonzero \(J_3(a/r)\) factor from that proof. Nonvanishing follows from the same proper-pair norm and place argument because \(a,r\) are two actual distinct proper weighted class clocks. Thus all ghost entries are zero, and the remaining endpoint entries are zero by the scalar \(1,x\) tests. The restriction after deleting \(b\) leaves all actual earlier rooted columns intact, so this is genuinely full \(E_4\) of the seven-stage tableau.

Consequently its second adjoint row \(D_2'\) is zero: the rooted order-seven identities for extension and adding one or two leaves make it annihilate \(E_4\), as in the cited dead-second tail proof. Its final weight is nonzero by the seven-stage floor. The end column of \(D_1'=0\) gives diagonal \(1-c_{\rm final}\), and the end column of \(D_2'=0\) is then \(b_{\rm final}(1-c_{\rm final})^2/2=0\). Thus the last retained actual raw is at original clock \(r\), not \(a\) or zero. It is a ghost later than the live \(a\), with nonzero output weight, hence \(\alpha\)-active.

Now the first live row's actual ghost tap polynomial is \(\alpha q_a(C)\), \(q_a\in\mathcal P_2\), by \(AF_4\subset F_5\). Its zero tap into that later active ghost gives \(q_a(r)=0\), so \(q_a=(x-r)(\lambda x+\mu)\). For \(P=x(x-a)x^j,\ j=0,1,2\), the first live row spends degree at most four and the original dead row spends degree at most six on \(q_a P\). The live row's non-ghost inputs are zero, and in the dead row the input even at \(b\) is immaterial because that physical tap was assumed zero. After normalizing \(r=1\), these are exactly the two row-moment sources in the [positive mask determinant](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-complete/README.md#2-two-row-moment-sources-are-incompatible). Their three-component primitive column cannot be in the span of the two weighted-moment columns by the strictly positive sum-of-squares determinant. This contradiction proves the nonzero second-live tap.

If \(a,b\) are stages \(7,8\) and the tap into \(a\) has zero output weight, the now nonzero last output at \(b\) and (1) force no later dependency into \(a\). Deleting \(a\) gives a width-seven order-seven tableau with only the proper retained \(b\) and the ghosts; the same full-\(E_4\) test uses the proper pair \(b,r\) because the original \(a\) tap is now zero. Its last physical raw is \(b\), and the two exact adjoint rows would require \(b=r\), impossible. This proves the extra assertion for placement \((7,8)\), without asserting it for earlier positions of \(a\).

## Replay

Source-only transfer; the replay verifies the exact direct endpoint manifests. No large arithmetic sweep or Lean compilation is needed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
