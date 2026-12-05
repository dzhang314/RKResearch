# The resonant abscissa cannot be fixed at thirteen clocks

**Theorem.** In the real thirteen-clock minimal-interior-donor chart of the [fixed-fifth exclusion](../erk12-late-surplus-one-adjoint-thirteen-fixed-fifth-exclusion/README.md), \(e=2s\) is not a fixed abscissa. Consequently the original cubic defect must vary on exactly **two distinct clean numerical fibres**, each of local dimension two. The remaining labels are one-dimensional. A fixed label other than \(e\) may still be the second cubic-varying label.

Suppose \(e\) is fixed. The previous rank count then gives local dimension three on \(e\) and one everywhere else. The dirty label \(f\) is pure, distinct from every fixed or Gaussian node; dirty \(v,H\) vanish. The case \(e=1\) is impossible: the first clean nonzero clock \(s=1/2\) would be a different truthful fixed label, yet \(v_s=-1/4\) in normalized units. Thus \(e\) is one of five fixed interior nodes and \(s=e/2>0\).

## The initial Gaussian data do not rely on a fifth-grade donor mean

There are five nonfixed clean labels besides the exceptional fixed \(e\). If all Gaussian cubic transfers vanished, at most \(e\) and the two non-Gaussian nonfixed labels could be cubic-active, fewer than the required four. Hence the nonzero cubic transfers on \(e\) and the Gaussian triple obey the four-site barycentric relation. The first four distinct nonzero clean labels \(1,2,x,y\) are aligned as in the [six-clock proof](../erk12-late-surplus-one-adjoint-solitary-six-clean-closure/README.md): the cubic is constant outside \(e\) and the multiplier \(z-2\) removes it at \(e\). On the first, third and fourth labels \(v=P(z)=z^2(z-2)/4\); on all four \(\chi=K(z)=J(z)+D_0(z)P(z)\), with \(D_0(z)=-z^2/4-5z/4+7/2\). In particular the two observed cubic classes at 2 have common \(\chi=1/3\), not necessarily shared by later stages there.

Among \(1,x,y\) there is at least one Gaussian node \(\gamma\): only two of the five nonfixed labels are not Gaussian. Two aligned Gaussian sites would have to be the two extremes by the signed square comparison, forcing \(e=t\) or \(e=4t/5\), where \(t\) is the physical donor. In the first case the aligned label 1 is itself the Gaussian midpoint and cannot coexist with an aligned extreme. In the second case the required equality between two of the five interior nodes fails on all 25 pairs at the common field place. Thus \(\gamma\) is the sole early Gaussian.

The fifth distinct nonzero clean label must be one of the two other Gaussian nodes, say \(w\). Every different positive fixed stage is truthful and could not follow only cubic-aligned rows because its integral of \(B(z)=(z-2)P(z)\) is nonzero. The two remaining Gaussian cubics \(v_w,v_b\) are determined by the signed law (3) in the [fourteen-clock proof](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md), without a fifth-grade assumption. At \(w\) we have \(\chi_w=J(w)+D_0(w)v_w\). Also \(\Delta_w=(w-2)v_w-B(w)\ne0\): otherwise the two Gaussian sites \(\gamma,w\) would be aligned, again forcing \(e=4t/5\) or \(e=t\); in the latter case \(\gamma=1\) is the midpoint, inconsistent with the two extremes.

## A third exceptional read cannot intervene before the final Gaussian

Before \(w\), every clean row at \(e\) has \(\chi=1/3\) by the aligned-predecessor formula and \(D_0(2)=0\). Now consider a further row at 2 after \(w\), before any new clean site other than an exceptional repeat. The global defect \(Y_0=L\chi+v\) has \(Y_0=-\chi\) at every clean stage there. Indeed on the first two observed distinct cubic classes at 2 its value is \(-1/3\) and \(\chi=1/3\). In the sixth-grade representation \(Y_0=vP_3(z)+\chi D_1(z)\) on clean sites, these two evaluations force \(P_3(2)=0,\ D_1(2)=-1\) regardless of the local dimension three.

Let \(\lambda_w\) be the grouped incoming coefficient at \(w\). If all prior repetitions have retained \(\chi=1/3\), the only mismatches in the cubic and fifth-grade quartic interpolants are at \(w\). Then \(\lambda_w\Delta_w=4(\chi-1/3)/5\), and, subtracting the old value of \(Y_0\) via the clean quartic input \(K\), we get
\[
 -(\chi-1/3)=\tfrac45\left([X^4]K+
                         \frac{\chi_w-K(w)}{\Delta_w}\right)(\chi-1/3).
\]
Here \([X^4]K=-1/2\) and the ratio is \(D_0(w)/(w-2)\). Moving to the left gives a nonzero multiplier: \(1+\tfrac45(-1/2+D_0(w)/(w-2))=-(w+4)/5\). The physical Gauss node and \(s\) are positive, so \(w\ne-4\). Thus \(\chi=1/3\) still. Even if a new cubic value were contemplated there, the three incoming inputs used below are independent of it on 2 while \(\chi\) remains fixed (also \(v^2\) is then affine in \(v\), allowing just the two previously seen roots).

A new fixed clock other than \(e\) is impossible before \(b\) by the [fixed-row ratio theorem](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md): the only clean discrepancy is at \(w\), the dirty stages have zero marked values, and the Gaussian/fixed ratio cannot generate a cubic extension in the fixed degree-eight number field. This is an induction on the stage index until the first \(b\); ordinary repeats at one-dimensional sites cannot change the inputs. Hence the six nonzero clean labels have order \(1,2,x,y,w,b\). Unlike the fourteen-clock proof we now leave \(\chi_b\) **completely free**: the donor may later see nonconstant \(\chi\) on the fixed fibre \(e\).

## Four linear conditions with the new fifth-grade parameter

Work with \(\phi=x+y,\ \pi=xy\). The three interpolation determinants (8) in the [fourteen-clock proof](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md) still vanish on this prefix. Their derivation uses only the two observed equal-\(\chi\) classes at 2, not constancy on its eventual full fibre. Compute the true values on \(b\) using the original grouped coefficient equation
\[
       \lambda_w\Delta_w=\tfrac45\bigl(\chi_b-J(b)-D_0(b)v_b\bigr).
\]
For each of the three conditions the row coefficients on \((\phi,\pi,1)\) are now affine polynomials in the unknown \(\chi_b\). Indeed the differences at \(w\) are independent of \(\chi_b\), and their partners at \(b\) are affine in it by the displayed equation. The reference difference for \(Y_0\) in those determinants is independent of \(\phi,\pi\).

We use one further condition of exactly the same form. The original fixed polynomial marker \(F(\mathbf c)-\mathbf e_{19}\), \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), takes value \(F(sz)\) on all six prefix clocks, including the **interior** fixed clock \(e\). None is the terminal abscissa 1 in physical units. For the earlier notation \(M=X(X-1)(X-2)(X^2-\phi X+\pi)\), the polynomial
\[
                            2\pi F(sX)+sM(X)
\]
belongs to \(X^2\mathcal P_4\) (its linear coefficient cancels), and agrees with \(2\pi F(sX)\) on the four early labels. Accordingly its two marked interpolation differences relative to the true \(2\pi F\) must be proportional to the same null pair. Taking their determinant with the \(Y_0\) pair gives the fourth affine row. These are necessary equations; no nonzero coordinate of a marked pair is needed. Evaluation at \((\phi,\pi)=(0,0),(1,0),(0,1)\), or at \(\chi_b=0,1\), extracts coefficients of proved affine expressions; these are not assigned stage values.

## Exact all-parameter exclusion

The five choices of \(e\) and five of \(t\) fix the normalized Gaussian triple. The good-place enumeration checks that \(s=e/2\) is Gaussian exactly when \(e=t\).
* If \(e=t\), then \(\gamma=1\), leaving two orders for \(w,b\). The four equations form a \(4\)-by-\(3\) homogeneous matrix on \((\phi,\pi,1)\). All four \(3\)-by-\(3\) minors have degree at most three in \(\chi_b\). For each of these ten assignments the first two attain this degree and are coprime at the fixed place.
* For the 20 unequal donor pairs there are six orders for \(\gamma,w,b\). Here \(\gamma=x\) or \(y\), so \(\pi=\gamma\phi-\gamma^2\). The four equations reduce to two columns on \((\phi,1)\). All six \(2\)-by-\(2\) minors have degree at most two. For each of these 120 assignments the first two have degree two and are coprime at the same place.

All scalar denominators (in particular target differences and \(\Delta_w\)) reduce to units. Since the determinant degree bounds are preserved and the two indicated resultants are nonzero modulo \(10,000,019\), no **characteristic-zero** \(\chi_b\) can solve the original equations. This rules out the fixed resonant chart without an integrality assumption on the last fifth-grade value or an assumption on subsequent donor supports.

Run the shared verifier and 'python3 check.py | diff -u check.expected.txt -' with SymPy and python-flint. This does not exclude the remaining two-cubic-fibre charts at thirteen clocks or change the unrestricted stage interval.
