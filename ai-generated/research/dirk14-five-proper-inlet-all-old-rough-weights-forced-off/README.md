# A fixed-inlet quartic test forces all seven old rough weights to zero

**Theorem.** Append six lower-triangular real stages to the [fourteen-row inlet](../dirk14-degree-nine-five-proper-full-original-profile-inlet/README.md). Suppose the six new abscissae are pairwise distinct and different from the six distinct abscissae of the seven old rough stages. If the full method has order fourteen, **all seven old rough weights vanish**. No sign restriction or nonzero-weight assumption on the six new stages is required here. New clocks may coincide with an old measured clock which is not also rough.

In particular the [disjoint-terminal exclusion](../dirk14-five-proper-inlet-thirteen-distinct-output-obstruction/README.md) now applies to *arbitrary* old output weights: if the six new live stages are pairwise distinct and off every old stage abscissa, this old inlet has no order-fourteen completion. The argument is not a no-go for shared clocks, a dead-helper completion with unmeasured new profiles, a different inlet, or arbitrary twenty-stage DIRK methods.

## 1. Remove the repeated old abscissa using actual low defects

In physical coordinates put \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c)\),
\[
          \mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\qquad
          \mathbf f=A\mathbf h .
\]
These are genuine homogeneous stage-profile differences of sizes four and five with zero exact scalar profile. Multiplying by \(C^j\) corresponds to adding \(j\) leaves at the root, and entrywise products correspond to root identification. Hence ordinary order gives zero weighted moments for \(\mathbf h,\mathbf h^{\odot2},\mathbf f,\mathbf f^{\odot2}\) through scalar degrees \(10,7,9,5\), respectively.

On the old array only rows 2 and 4 have \(\mathbf h\ne0\); these share the same clock and their values are nonzero and opposite. The new stages add at most six other distinct clocks. Consequently Vandermonde applied separately to the weighted first and second moments of \(\mathbf h\) at these at most seven clocks gives zero at every clock. At the old repeated clock, \(b_2h_2+b_4h_4=b_2h_2^2+b_4h_4^2=0\), forcing \(b_2=b_4=0\). At each new clock with a nonzero weight, \(h_i=0\). In particular dropping any old or new weight without justification is unnecessary.

## 2. The five remaining potential rough weights cannot enter either

On the seven old measured sites \(\mathbf f=0\), and its five remaining old raw values, at physical rows 3,5,7,8,9, are all nonzero and at distinct abscissae. Thus all weighted values of \(\mathbf f\) may be considered on exactly eleven **distinct** potential clocks: those five old sites and the six new ones. The former raw row five shares a clock with the old measured sixth row, but the sixth contributes zero to both defect moments; it is not a twelfth potential clock in this calculation.

Let \(H\) be the monic eleven-clock hull. The ten zero moments of \(\mathbf b\odot\mathbf f\) give either the zero vector or
\[
                       b_i f_i=\alpha/H'(c_i),\qquad \alpha\ne0,
\]
by cardinal interpolation. In the second case the six zero moments of the genuine square \(\mathbf f^{\odot2}\) imply \(\sum_i f_i c_i^j/H'(c_i)=0\) for \(0\le j\le5\). The scalar interpolant of the \(f_i\) consequently has degree at most four: the highest coefficient is zero for \(j=0\); after it vanishes, \(j=1\) kills the next coefficient without any modular reduction, and so on. Its values on the five old raw rows uniquely determine this polynomial \(p\).

Write \(B\) for the monic degree-seven hull of the measured old abscissae. The scalar quadrature is exact through degree thirteen. Since \(\deg Bp\le11\), the zero weight of rows 2 and 4 and vanishing of \(B\) at every measured old row give
\[
 \int_0^1 B(x)p(x)\,dx
 =\mathbf b^\top B(C)p(\mathbf c)
 =\mathbf b^\top B(C)\mathbf f
 =0 .
\]
The last equality is one of the already paid degree-at-most-nine scalar paddings of the size-five defect. But the actual old five values and seven measured abscissae give
\[
               1.6600\,10^{-6}<\int_0^1 Bp<1.6602\,10^{-6}.
\]
The replay obtains this strict interval by the original physical rows, a guarded five-by-five interpolation and exact polynomial integration with outward balls. Thus the nonzero barycentric alternative is impossible. All five old raw \(f_i\ne0\), so their individual weights vanish, as claimed. The proof uses no proposed values of the new clocks, coefficients, weights, or defect entries.

Run python replay.py with the pinned original inlet; compare stdout to expected.txt. No Lean formalization is claimed.
