# The middle double cannot carry a weighted origin

**Theorem (real, scoped).** In the original real ordinary lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), assume zero ordinary weighted moving coupling, \(\dim U_r=2\), \(U_r\not\subset M_4\), and \((\dim M_4,\dim M_5)=(3,5)\). The remaining local clock after projecting the true \(M_2\) line is not reflected clock zero. Combined with the [origin reduction](../dirk14-width-twenty-rank-nineteen-k2-middle-double-zero-complement/README.md), this closes all zero-complement placements in this cell. The nonzero-complement placements are not excluded.

The origin reduction leaves precisely two physical pairs at original clock one. We show that those pairs require eight other stages with distinct moving-head labels. The resulting factorization of the Gauss polynomial then contradicts a scalar primitive at the first forward weighted Gauss row.

## 1. Identify the only quadratic-defect stage

Use original forward indexing for \(A,C,\mathbf b\), and put \(B=\operatorname{diag}(\mathbf b)\). Grade is rooted tree size minus one. The [origin reduction](../dirk14-width-twenty-rank-nineteen-k2-middle-double-zero-complement/README.md) shows that the original terminal clock is one, the true \(M_2\) generator \(\mathbf q\) has four support rows at clock one, and their \(E_3\) profiles distinguish two equal-profile pairs. Both local lines \(U_r\) are supported on these four rows; the entire raw weight block \(\mathbf b_0\) at original clock one is supported there and is independent of \(\mathbf q\), since a nonzero origin weight remains after its projection.

Write
\[
             \mathbf g\coloneqq A\mathbf c-\mathbf c^{\odot2}/2
\]
for the nonzero genuine generator of \(F_2\); non-\(C(2)\) is paid by the [original pure-rank ingress](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md). The product \(\mathbf q\odot\mathbf g\) is a local member of \(M_4\) by the \(2+9=11\) pairing and hence a multiple of \(\mathbf q\). Thus \(\mathbf g\) is constant on the four rows. Also \(B\mathbf g\in M_2\). If the common value of \(\mathbf g\) on those four rows were nonzero, the clock-one restriction of \(B\mathbf g\) would make \(\mathbf b_0\) proportional to \(\mathbf q\), impossible. Consequently \(\mathbf g\) vanishes on all four rows and \(B\mathbf g=0\) on the original tableau, since \(B\mathbf g\in\mathbb R\mathbf q\).

Choose \(\mathbf f\in F_3\) that separates the two pairs, so \(F_3=\mathbb R\mathbf g+\mathbb R\mathbf f\). Now \(C\mathbf g\in F_3\) and both \(C\mathbf g\) and \(\mathbf g\) vanish on all four rows. The coefficient of \(\mathbf f\) in \(C\mathbf g\) is therefore zero. This puts \(\mathbf g\) on a single numerical clock \(\gamma\) and in the invariant forward core \(U_f\). The [forward fibre theorem](../dirk14-width-twenty-rank-nineteen-k2-zero-last-double-complete/README.md#3-every-fibre-already-has-its-grade-six-numerical-trace-at-grade-three), in its part common to both fourth-rank-three placements, gives \(z=\dim U_f\le2\) and \(F_3=(U_f+\mathbf w\mathcal P_{2-z}(C))\cap\ker\mu\), where \(\mu\) is the true weighted map to the complementary quotient. Here \(\mu(\mathbf g)=0\). If \(\mu|_{U_f}=0\), then \(z\le1\) and in fact \(U_f=\mathbb R\mathbf g\). In that case \(F_3=U_f+\mathbb R(C-I)\mathbf w\), since \(\mu\) on the head polynomials is evaluation at the original complementary clock one times \(\mu(\mathbf w)\ne0\). This would make \(F_3\) zero on all four pair rows, impossible. We conclude
\[
                      z=2,\qquad U_f\cap\ker\mu=\mathbb R\mathbf g .
\]
The other invariant direction of \(U_f\) may be chosen supported only at original clock one, since \(\mu\) is nonzero only on that local component.

Both \(\mathbf g^{\odot2}\in F_4\) and \(\mathbf g\odot\mathbf f\in F_5\) are genuine clock-local pure vectors and have zero \(B\)-image, so they belong to \(U_f\cap\ker\mu\). It follows that the nonzero entries of \(\mathbf g\) are constant and \(\mathbf f\) is constant on its support. All \(E_3\) profiles there are consequently equal, since its clock is fixed and its only pure directions are \(\mathbf g,\mathbf f\). By the actual fibre equality \(E_6|_\gamma=E_3|_\gamma\), any two of those physical rows would give a difference covector in \(M_7\). Every clock-local vector of \(M_7\) is in \(U_r\), which is supported entirely on the pair rows and is disjoint from the nonzero support of \(\mathbf g\), including if \(\gamma=1\). Thus \(\mathbf g\) is supported at exactly one physical stage \(p\). That stage has \(b_p=0\); no claim about its position is required.

## 2. Count the exterior rows and factor the Gauss polynomial

The true \(E_6\) trace on clock one has dimension at most \(2+\mathbf1_{\gamma=1}\), from the corresponding \(E_3\) trace spanned by a constant, \(\mathbf f\), and \(\mathbf g\) only if \(\gamma=1\). The annihilator of this trace is local in \(M_7\) and has dimension at most two. Therefore there are at most \(4+\mathbf1_{\gamma=1}\) rows at clock one, and all are already accounted for by the four pair rows and the singleton \(p\) if it also has clock one.

The original proper Gauss weight pools are nonzero, and each has exactly one raw weighted row. Indeed all raw weighted rows at such a clock have zero pure \(F_6\) values since \(BF_6\subset U_r\), and two such rows would agree on \(E_6\) and give a forbidden local relation outside clock one. There are no raw weights at other clocks outside one, by the zero-coupling weight identity. Thus, after accounting for the four pair rows, the separate unweighted singleton \(p\), and the seven proper weighted Gauss rows, there are exactly **eight** other physical rows. Every one of them is outside clock one and outside the support of \(\mathbf g\).

Since \(F_3\cap U_f=\mathbb R\mathbf g\), the chosen \(\mathbf f\) has genuine nonzero constant moving numerator in the grade-three cap with \(z=2\). It can therefore serve as the head in the actual forward bands. In particular \(\mathbf f^{\odot2}\in F_6\) and \(L_7(\mathbf c)\in F_7\) give
\[
          \mathbf f^{\odot2}=\mathbf u+\mathbf f\odot R(\mathbf c),\qquad
          L_7(\mathbf c)=\widetilde{\mathbf u}+\mathbf f\odot S(\mathbf c),
          \qquad R\in\mathcal P_3,\quad S\in\mathcal P_4 ,
\]
with \(\mathbf u,\widetilde{\mathbf u}\in U_f\). Their entries are zero on the eight exterior rows: \(U_f\) is spanned by the singleton \(\mathbf g\) and a line at clock one. If \(f_i=0\) at one such exterior row, its clock is a proper Gauss root by the second identity. That exterior row then has zero pure \(F_6\) values, agrees with the raw weighted Gauss row in all \(E_6\) profiles there, and yields a forbidden one-clock relation. So all eight have \(f_i\ne0\). Each consequently has \(f_i=R(c_i)\) by the first identity. If two of the eight shared a clock, their head values would agree, as would the whole \(F_6\) band there and hence all \(E_6\) profiles. Again this gives a forbidden one-clock relation. The eight clocks are therefore distinct. At all eight \(L_7(c_i)=R(c_i)S(c_i)\). The difference has degree at most seven, so
\[
                                  L_7(x)=R(x)S(x)
\]
as real polynomials. In particular \(R\) has degree three and, up to a nonzero scale, is the product of three distinct Gauss root factors.

## 3. Contradict the first forward weighted Gauss primitive

Let \(i\) be the **first physical** raw weighted proper Gauss row in forward order, with numerical clock \(d\). At this row the genuine scalar primitive is exact through input degree five: for a scalar polynomial \(H\) of that degree, \(A H(\mathbf c)-(JH)(\mathbf c)\in F_6\), which vanishes at \(i\) since \(b_i\ne0\) and \(U_r\) vanishes at \(d\). Also \(A(\mathbf f\odot Q(\mathbf c))\in F_6\) for \(\deg Q\le2\), so that output is zero at \(i\). Finally \(A\mathbf g\in F_3\) vanishes at \(i\), proving \(A_{i,p}=0\) for the singleton, wherever it occurs.

Take \(Q(x)=(x-1)(x-d)\). The numerical output at \(i\) of the input \((R(\mathbf c)-\mathbf f)\odot Q(\mathbf c)\) is zero. In fact the only inputs allowed by lower triangularity are from the pair rows, killed by the factor \(x-1\); the singleton \(p\), whose tap is zero; the eight exterior rows where \(R(c_j)=f_j\); and the weighted proper Gauss rows up to this point, just \(i\) itself, killed by \(x-d\). The exact scalar and marked reads therefore require
\[
                              \int_0^d R(x)(x-1)(x-d)\,dx=0 .                 \tag{1}
\]
Normalize \(R\) to monic, which leaves (1) unchanged as a zero condition. Every coefficient is now algebraic: it is the monic product of its three Gauss roots. There are 35 possible root triples and seven possible \(d\), including when \(d\) is one of the three roots.

The exact replay verifies nonvanishing for all 245 roles at each of the split primes \(673,1321,2819,3877\). At each place the degree-seven polynomial has unit leading coefficient and seven distinct residue roots, so its original roots are integral and reduce bijectively. The only integration denominators are \(1,\ldots,6\), units at those places. Thus any exact vanishing over the reals would give a vanishing in one of the roles checked after reduction at a place of the Gauss splitting field. This contradicts (1) and closes the remaining zero-complement case.

## Replay

One exact mode uses successive polynomial multiplication and the other uses elementary symmetric coefficients and Horner evaluation of the primitive. The proof is for the stated real cell, not a whole-tableau Lean result or a new unrestricted lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
