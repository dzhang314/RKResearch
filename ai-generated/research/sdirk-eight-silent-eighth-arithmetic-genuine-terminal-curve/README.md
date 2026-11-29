# Genuine arithmetic terminal data lies on a single (45,11) curve

Every strict ten-stage order-eight SDIRK tableau in the [arithmetic mixed-quintic, quadratic-reverse, actual silent-eighth chart](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md) must satisfy one explicit characteristic-zero clock equation \(T_{45}(\gamma,s)=0\), \(s=c_4/\gamma\), of bidegree **(45,11)**. The other components of the earlier (101,24) ratio resultant are not genuine alternatives. Intersection points between candidate components are not discarded: any actual point at one of them must **also** lie on the displayed curve. The original fifth companion gives at most 15,980 clock pairs and 255,680 full tableaux per fixed pair of literal embeddings. No ten-stage witness or global stage-bound change is asserted.

## Physical input, with only paid open conditions

Use the [whole arithmetic clock/ratio proof](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md) and the [exact three-row rank-two and full-tableau theorem](../sdirk-eight-silent-eighth-entire-arithmetic-tableau-finite/README.md). Physical first is the only nonzero quadratic defect; first and eighth alone are ordinarily silent, with eighth reverse-live. Physical clocks 2–10 are distinct. The normalized shape has vector \((1,\rho,\eta)\) with \(\eta\ne0\). \(W_0,W_1,W_2,W_3\) are the four true terminal/cofactor/derivative shape rows, now considered **before adding fifth or other order equations**. The physical \(z=F(x)/S(x)\ne0\) as [both signed amplitudes at the ordinary terminal peg are nonzero](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md). The nonzero fourth amplitude and calibration, strict diagonal and head/tail gaps are those established in the clock proof, even for a shared sixth/seventh. We may restrict to \(L_4(x)\ne0\) and \(P_9(\gamma)\ne0\) for every genuine tableau by the separate [physical terminal Gauss exclusion](../sdirk-eight-silent-eighth-arithmetic-four-gauss-contacts/README.md) and [whole affine-terminal exclusion](../sdirk-eight-silent-eighth-arithmetic-affine-diagonal-closed/README.md). No argument assumes a nonzero Gaussian value at \(q=c_4\).

## Exact primary decomposition

Let \(h,j\) be the paid degree-(3,4) ratio parents and \(R\) their saturated terminal clock resultant from the clock proof. Write \(A=2+2t,B=3+4t,a=\gamma A,b=\gamma B,q=\gamma s,x=1-\gamma,c=x-\gamma u\) and \(H=H_4(s)\). For either \((e,v,h_e)=(a,A,h_a),(b,B,h_b)\), put
\[
 \Lambda_e(X)=\frac{(q-X)H L_4(e)/h_e+(X-e)L_4(q)}{s-v},\qquad
 P_e=k\Lambda_e(c)L_4(x)-2\Lambda_e(x)L_4(c).
\]
These are original polynomials; \(s-v\ne0\) at every physical point. The degree-(9,3) zero-ratio component \(U\) is the constant coefficient \([z^0]h\) after the paid fourth gauges specified in the [no-flat proof](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md). Define \(E\) by taking the determinant of the three vector coefficients of \(W_0\times W_1\) at \(z^0,z^1,z^2\), then dividing by the true gauges
\[
(\gamma,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H)
\]
with exponents \((4,3,3,1,1,1,1,1,1,1)\). The exact identity
\[
 R=P_9(\gamma)P_aP_b U E T_{45}
\]
is verified by original-field multiplication, with the bidegrees (9,0), (9,3), (9,3), (9,3), (20,4), (45,11), respectively. All five positive-\(s\)-degree factors remain irreducible at the degree-preserving residue place \((1783,79,191)\). Hence each is irreducible over \(K=\mathbb Q(t,u)\). To see the lift, choose primitive factors over the DVR of that place; their reductions are nonzero, and preservation of each coordinate degree of the product forces both coordinate degrees of every factor to be preserved. Any nonconstant source factor would have nonconstant reduction. No assertion of absolute irreducibility is needed.

## Generic artificial ratios and a proper-locus test for each deleted curve

On \(P_e=0\) there is an exact **artificial** normalized shape \((1,e',0)\), with \(e'\) the other early clock (\(e'=b\) for \(e=a\), or \(a\) for \(e=b\)). At the ratio
\[
 z_e=\frac{\Delta\Lambda_e(x)}{\gamma H L_4(x)}
\]
all four rows annihilate it. For each row the source substitutes the displayed ratio, clears its paid denominator to the nominal row degree, and verifies exact divisibility by \(P_e\). This is valid at singular fourths and is not a continuation across a zero hole. With rank two, this ratio cannot also carry an actual shape with \(\eta\ne0\). Both \(z_e\) and the different true \(z\) would be finite roots of \(h,j\). On \(U=0\), both \([z^0]h\) and \([z^0]j\) vanish by source factorization, producing instead the artificial root zero, again distinct from the true ratio.

Two distinct finite common roots annihilate the image of the fixed 7-by-7 (3,4) Sylvester via independent evaluation functionals, so **all** six-by-six cofactors vanish; no pointwise leading coefficient need be nonzero. On each of \(P_a,P_b,U\), that is a proper algebraic sublocus, not the whole curve. At \(\gamma=2\) one fixed cofactor is coprime to the corresponding degree-three fourth polynomial: delete row/column (0,0), (0,0), (0,6), respectively. These tests are replayed at two split places including full first-parent degrees and Bézout certificates.

For the degree-(20,4) factor \(E\), any genuine common ratio must also kill the raw minors \(m_{023},m_{123}\). Thus the fixed \(\operatorname{Res}^{(3,4)}_z(h,j+m_{023}+m_{123})\) vanishes at a genuine point. At \(\gamma=2\), its fourth polynomial is coprime to the full quartic \(E\) (both residue places). These reductions prove that the corresponding additional polynomial is not identically zero modulo the indicated **irreducible source factor**, not that an actual unknown point specializes to this slice. Coprimality over \(K\) rules out a shared curve after algebraic closure as well. These checks alone would still leave isolated intersections; the next argument is essential.

## Why isolated physical exceptions cannot remain off the retained curve

Work over \(\overline K\), so the argument includes every real method. A true point lies in the five-variable affine incidence
\[
 W_i(\gamma,s,z)\,(1,\rho,\eta)^\mathsf T=0\qquad (0\le i\le3).
\]
Near that point restrict to the Zariski-open locus of the paid gauges above, \(z\eta\ne0\), \(P_9L_4(x)\ne0\), a nonzero two-by-two minor of the first three rows, and a nonzero coefficient (as polynomial in \(z\)) of either \(h\) or \(j\). Such a local choice of minor and coefficient is guaranteed by the exact-rank and no-flat theorems; it does not decree a particular choice globally. In this open set the true project's two clock coordinates have **finite fibers**: at most four ratios from the selected nonzero ratio parent, and at most one normalized shape per ratio because the rank-two kernel is a line. This is a finite-type, locally quasi-finite projection on the chosen incidence open.

There are just **four equations in five variables** before the fifth and other order constraints. The height theorem implies that every irreducible component of this incidence meeting the open has dimension at least one. Its image lies in the nonzero plane curve \(R=0\), since rank at most two is forced by the normalized kernel vector. By the dimension-of-fibers theorem and quasi-finiteness, the image of each such component has dimension exactly one; its closure dominates an irreducible base curve. This step applies to the four-row incidence, **not** to the isolated fully physical solution set.

None of the four deleted positive-\(s\)-degree factors can contain such an image: for a component lying in any of them the corresponding additional polynomial from the preceding section would vanish on the entire image and hence on its closure, contrary to the proper-locus test. The diagonal factor is excluded by the separate affine law. Therefore every component through a genuine point projects into \(T_{45}=0\), including points at intersections of deleted factors or a disappearing local pivot. The conclusion does not remove any physical point by cancelling its vanishing factor. It does not claim all points of \(T_{45}\) give methods.

The earlier true fifth companion \(C\) of bidegree at most (430,250) shares no curve with \(R\), hence shares none with \(T_{45}\). Proper closure on \(\mathbb P^1\times\mathbb P^1\) gives \(45\cdot250+11\cdot430=15,980\) pairs at most. The independently proven two fifths, four ratios, and at most two sixth/seventh assignments then permit \(15,980\cdot2\cdot4\cdot2=255,680\) tableaux per base embedding.

Run `python3 genuine.py` and `python3 direct_curve.py` with python-flint 0.9.0. `--graph DIR` is optional for an out-of-tree original pencil. The independent direct replay reconstructs all four slice tests and their matching 1783 Bézout digests from 40 actual-coordinate fourths. The [portable Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8ArithmeticGenuineTerminalCurve.lean) checks the four degree-bearing finite certificates and counts in 4.34.1 through 4.37.0-rc1. The incidence-dimension argument, characteristic-zero factorization and irreducibility are source-level.
