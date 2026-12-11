# Deficient low-rank plateaus reduce to a marked terminal disjoint from the missing relation

**Scope.** Consider an original real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with \(E_{11}=E_{12}\ne\mathbb R^{20}\). Let \(\eta\) span the annihilator of this plateau, and let \(a\) be its physical support clock. An order- and rank-preserving normalization and, if necessary, interchange of the last two rows and columns make the final clock one and gives a genuine terminal axis in \(E_7\), disjoint from the support of \(\eta\). In the three known double-gain cases the support of \(\eta\) has respectively at most eight stages (gain \(E_7\to E_8\)), eight stages (gain \(E_8\to E_9\)), or six stages (gain \(E_9\to E_{10}\)). In the last case the distinct physical cubic amplitude classes on the support each have zero \(\eta\)-pool, and there are at most three such classes. No one of the three plateau cases is excluded as a whole.

## 1. The original section and a terminal lift

Use the [plateau theorem](../dirk14-width-twenty-deficient-twelfth-plateau/README.md). Its hypotheses and conclusions apply to the original tableau before any change. Write \(W=E_{11}=E_{12}\); it has dimension nineteen and is invariant under the actual \(A,C\). The original method has \(C(2), e_6=12,e_7=14\), and \(E_7=E_6+CE_6\). Thus \(\eta\) is clock-local at \(a\), the true missing relation. Let \(r\) be its latest physical supporting coordinate. In the actual same-clock compact section \(S\) of \(W\) from that theorem, omit \(r\). Its lower triangular nineteen-stage test array has first two reflected defects zero, last clock one, nonzero last ordinary weight, and a genuine terminal axis in its \(E_7\). Its actual \(E_j\) through grade twelve are the restrictions of the original ones. No compact order-fourteen assumption is made.

If \(r\) is not the original final row, the compact final index is the original final index. Its ordinary weight and clock are unchanged. The compact terminal axis lifts by \(S\) to the original literal terminal axis: the omitted coordinate only reads earlier same-clock coordinates, none the later original terminal. Thus the desired terminal data are already present.

Suppose instead \(r\) is the original final row, denoted \(s=20\). The compact array uses the actual original leading nineteen-row matrix, since lower triangularity makes the removed final column invisible to its earlier rows. Thus original row \(19\) has clock one and diagonal zero. Its compact terminal axis lifts to the true grade-seven vector
\[
                           u=e_{19}-(\eta_{19}/\eta_s)e_s .
\tag{1}
\]
If \(\eta_{19}=0\), this is the actual \(e_{19}\). By lower triangularity \(A e_{19}=a_{s,19}e_s\). Since \(u\in W\), \(A u\in W\), and \(\eta_s\ne0\) forces \(a_{s,19}=0\). Thus the last two rows have both mutual taps zero. Interchange them simultaneously with their columns and weights. This preserves lower triangularity, permutes all rooted data exactly, and makes row \(19\) of the original array the new marked terminal. Its ordinary weight was its unchanged compact ordinary weight, hence nonzero.

It remains to show the case \(\eta_{19}\ne0\) is impossible. Then both original rows in (1) have clock one. The safe last-row \(D_1\) normalization preserves original rooted data through grade thirteen and makes \(A e_s=0\), as in the [original terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md). The indicated addition is zero on \(W\), so its invariance is preserved. Row \(19\) is unaffected. From (1), \(A u=A e_{19}\in W\), and the same argument now gives \(A e_{19}=0\) too in this representative.

Let \(I=\operatorname{supp}\eta\). The actual restrictions of \(E_7\) to \(I\) equal those of \(E_6\) because \(E_7=E_6+CE_6\) and \(C\) is scalar there. Hence some true \(v\in E_6\) agrees with (1) on \(I\). Since \(E_6E_6\subset W\),
\[
       0=\eta^{\mathsf T}(v\odot v)
         =\eta_{19}+\frac{\eta_{19}^2}{\eta_s}.
\]
This proves \(\eta_{19}=-\eta_s\), so \(v\) is the two-stage indicator on \(I\). Also \(\eta^{\mathsf T}(v\odot w)=0\) for every \(w\in E_6\), proving that the actual two stages \(19,s\) have equal values on every genuine stage vector through grade six.

Now set
\[
 S_\ell=I+\ell e_s(e_{19}-e_s)^{\mathsf T},\qquad
 \ell=\frac{b_{19}}{b_{19}+b_s}.
\]
The denominator \(b_{19}+b_s\) is exactly the compact last ordinary weight, by (1), and \(b_s\ne0\) by trailing trim against the [width-nineteen theorem](../dirk14-width-nineteen-original-complete-audit/README.md). Thus \(1-\ell\ne0\). Conjugate \(A\) by \(S_\ell\) and replace \(b\) by \(S_\ell^{-\mathsf T}b\). This is lower triangular and commutes with the numerical clocks. The row-stochastic \(S_\ell\) transforms a coordinatewise product covariantly unless both factors differ at the two mixed stages. Here every true factor through grade six agrees there. The first possible new product error is therefore at grade fourteen; unary extension is exactly covariant. By rooted induction all stage vectors through grade thirteen are exactly mapped by \(S_\ell\), so all elementary weights through order fourteen remain unchanged with the transformed weights. This argument does not assume either original ordinary weight is zero. The transformed weight at row \(19\) is zero, and both columns \(19,s\) remain zero because \(S_\ell^{-1}\) preserves their span. Removing row \(19\) now preserves every order condition, contradicting the width-nineteen theorem. This finishes the terminal reduction.

## 2. The support bound and its dependence on the genuine double

On the compact test array the actual \(F_6E_7\) pairing and all scalar moments survive, as in the prior plateau proof. Its terminal is marked and is not in \(E_6\), by the genuine \((1-x)\) pairing and the literal zero origin. Thus in reflected chronology the compact \(M_6=\operatorname{Ann}E_7\) is terminal-zero of rank five, and \(M_7^0\) has rank six. The scalar primitive errors spend exactly these compact signed spaces by their preserved adjoint memberships.

For any clock-invariant subspace \(U\subset M_6\), project causally along its local clock blocks. Ordinary scalar moments are preserved because \(U\) kills summation. The actual degree-six scalar primitive error, including the omitted advance \(NU\), belongs to the image of \(M_7^0\). The three independent primitive evaluations of \(X V_3\mathcal P_2\), on the first three distinct nonzero retained weighted labels, force this image to have rank at least three. Hence \(\dim U\le3\). The analogous two-detector argument with \(X V_2\mathcal P_1\) through degree four implies that every invariant subspace of \(M_4\) has rank at most two when \(M_5\) has rank four: the projected error and the omitted advance lie in the image of \(M_5\). These are linear tests on the compact scalar/adjoint data, not an assertion of compact order fourteen.

Let \(I=\operatorname{supp}\eta\), \(m=|I|\), and \(l=\dim(E_6|_I)\). The original \(E_6E_6\subset W\) makes \(E_6|_I\) totally isotropic for the nonsingular real diagonal form \(\operatorname{diag}(\eta_i)_{i\in I}\), so \(l\le m/2\). The compact restriction to the \(m-1\) retained members of \(I\) has the same rank \(l\) through \(E_7\), since reinserted values are its one fixed relation and \(E_7|_I=E_6|_I\). Its local annihilator of rank \(m-1-l\) is a compact clock-invariant subspace of \(M_6\). Thus \(m-1-l\le3\) and \(m\le8\).

For the double \(E_9\to E_{10}\), the two previous clock-generated additions of the [plateau theorem](../dirk14-width-twenty-deficient-twelfth-plateau/README.md), §4, give \(E_9|_I=E_6|_I\). The same local compact annihilator lies already in \(M_4\), and \(M_5\) has rank four in this double placement. Thus \(m-1-l\le2\) and \(m\le6\). In this placement an actual lost product must use the cubic with a nonconstant restriction to \(I\). Multiplication by its cubic values preserves \(E_6|_I\) because \(E_3 E_6\subset E_9\) and \(E_9|_I=E_6|_I\). Applying interpolation polynomials in that multiplication operator to the unit gives each cubic-amplitude class indicator in \(E_6|_I\). Thus each class has zero \(\eta\)-pool and needs at least two physical nonzero entries, giving at most three classes.

## 3. A further necessary condition for a late local increase

For any of the three plateaus, if \(E_{10}|_I\subsetneq E_{11}|_I\), the unique compact \(M_3\) line is supported on the clock \(a\). Indeed the local compact trace then grows by one, while the compact \(E_{11}\) is full and compact \(E_{10}\) has codimension one. A nonzero local annihilator therefore spans that line. The true compact \(D_3\) spans it: at the first actual reflected nonzero \(y_i b_i\), exact \(D_2,D_3\) would impose the incompatible diagonals \(y_i/2,y_i/3\). In particular \(a\) must equal the last compact ordinary-weighted clock different from one, and cannot equal one if that local increase occurs. This is a necessary condition on the rank geometry and actual chronology, not a closure of any plateau.

## Replay

Replay verifies the direct mathematical parents. Terminal lifting, same-clock conjugation, upper bounds on local isotropic rank and scalar/adjoint projections above are written arguments. No new Lean-native certificate or unrestricted stage lower bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
