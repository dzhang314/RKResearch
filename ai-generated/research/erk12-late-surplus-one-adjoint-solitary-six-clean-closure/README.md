# A six-clock prefix which no original stage can escape

**Closure criterion.** In the real solitary-quadratic-defect chart, assume the clean scalar and marked moment identities through grade six used below. Suppose an actual prefix has clean clocks only in \(0,1,2,a,c,b\), where \(a,c=(5\mp\sqrt{15})/4,\ b=5/4\) in normalized units. Before the first \(b\), the nonzero clean labels are \(1,2,a,c\) (either outer order), both initially distinct cubic classes have appeared at 2, and the clean marked data are the aligned values below. At the first \(b\), suppose \(v_b=25/256\). Then **every subsequent clean stage also has clock among those same six**, with the prescribed marked values, except that \(v\) at 2 need not be determined. Every dirty stage has \(H=0\). In particular such a prefix is impossible in the present chart with seven distinct fixed abscissae carrying clean stages.

Use \(P=z^2(z-2)/4,\ B=(z-2)P,\ K=-z^2(6z^2-23z+21)/12,\ J=z^3(3z^2-15z+20)/48,\ D_0=-z^2/4-5z/4+7/2\). We call a clean stage here aligned if \((z-2)v=B(z)\) and \(\chi=K(z)\), where \(\chi=H+4v/3\). On the first two cubic classes at 2 this means \(\chi=1/3\), not equality of the cubic values. At the first \(b\), the clean row identities force
\[
             \chi_b=J(b)+D_0(b)v_b=4825/12288,\qquad
             \Delta_b=(b-2)v_b-B(b)=-75/256 .
\]
Earlier dirty stages have \(v=H=0\): the stage-two comparison in the [dirty-rank proof](../erk12-late-surplus-one-adjoint-thirteen-dirty-rank-exclusion/README.md) gives \(H=H/5\) before any clean cubic mismatch.

## Global identities from five already known rows

Take the [three sixth-grade defects](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md): \(Y_0=L\chi+v,\ Y_1=LZ(Z-2I)v-2v/3\), and \(Y_2\) the clean scalar quintic discrepancy plus \(8v\). Their values coincide on the two observed classes at 2. Thus each belongs on the entire tableau to
\[
                 k_j\mathbf d+(Z-2I)\mathbf v\,Q_j(Z)
                                      +\boldsymbol\chi D_j(Z),
       \qquad  \deg Q_j\le2,\quad\deg D_j\le1.                       \tag{1}
\]
This step does not presume that later stages on clock 2 or any other clean clock are already constant. Two distinct *observed* cubic values there, with equal \(\chi\) and equal \(Y_j\), force the multiplier of \(\mathbf v\) to vanish at 2. The pairs \(Q_j,D_j\) are then uniquely determined by the five observed clean rows \(1,2,a,c,b\). Their common evaluation determinant is \(1903125\sqrt{15}/68719476736\) when \(a<c\).

Set \(M=X(X-1)(X-2)(X-a)(X-c)\) and use the three respective degree-four interpolants \(S_j=K,\ XB-M/4,\ X^5-M\) of the inputs before \(b\). For a trial clean row with values \((z,v,h)\), \(h=\chi\), let \(E_j(z,v,h)\) be the clean moment (7) in the [three-equation proof](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md) applied to \(S_j\), plus the final terms in the definition of \(Y_j\). Formula (1) at the observed five rows is evaluated by \(E_j\) itself because only the first \(b\) occurrence is used there. In particular \(Q_1=2,\ D_1=1\).

## The next physical stage

Proceed by induction on physical stage index. On a clean target \(z\) suppose the earlier clean rows all have the indicated data and earlier dirty \(H\) is zero. The possible discrepancy between an input to \(Y_j\) and \(S_j\) is confined to \(b\). Let
\[
     \beta_j=\frac{g_j(b)-S_j(b)}{\Delta_b},\qquad
        (g_0(b),g_1(b),g_2(b))=(\chi_b,b(b-2)v_b,b^5).
\]
If \(\lambda_b\) is the grouped incoming coefficient at \(b\), the original quartic moment and \(L\mathbf v=(I-Z)\mathbf v\) give
\(\lambda_b\Delta_b=\tfrac45(h-J(z)-D_0(z)v)\). Dirty scalar contributions have already been removed in the clean moment identity; both marked inputs vanish on earlier dirty stages. Therefore the three original equations at the new row are
\[
   (z-2)vQ_j(z)+hD_j(z)
       = E_j(z,v,h)+\tfrac45\beta_j\bigl(h-J(z)-D_0(z)v\bigr),
                   \qquad j=0,1,2.                                   \tag{2}
\]
They are linear in \(v,h\). In the column order consisting of the coefficients of \(v,h\) followed by the right constant, their augmented determinant is
\[
 \frac{z^2(z-2)^2(z-1)(4z-5)^2(8z^2-20z+5)}{5568}.
\]
Its roots are exactly \(0,1,2,a,c,b\). The three minors of the first two columns have monic gcd \(z-2\), so at the other five labels the pair is unique and equals the previously stated pair. At \(z=2\) that first column vanishes, but the coefficient on \(h\) in the second equation is \(-3/20\); the known solution forces \(h=1/3\). The possible freedom in \(v\) there changes none of the inputs: \(z(z-2)v=0,\ \chi=1/3\), and the quintic is scalar. Thus a repeated physical stage cannot introduce an unaccounted input.

At a **dirty** target, compare against the stage-two row: the first three clean polynomial moments vanish, and the fourth equals \(4H/5\). Since the only earlier clean mismatch on \((z-2)v\) is at \(b\), its grouped coefficient obeys \(\lambda_b\Delta_b=4H/5\). Consequently the original \(Y_1\) changes relative to stage two by \(23H/20\), by the [exact dirty-slope calculation](../erk12-late-surplus-one-adjoint-thirteen-dirty-rank-exclusion/README.md). Formula (1) instead changes by \(H\), since \(D_1=1,\ v=0\) and the dirty value of \(d\) is constant. Hence \(H=0\) at this target. This proves the induction for both statuses.

## Consequence for the remaining thirteen-clock profiles

Either some fixed fibre has local dimension greater than one, or cubic values vary on **two distinct nonfixed clean clocks**, not just the resonant clock \(e=2s\). Indeed assume all fixed fibres are one-dimensional and only \(e\) has varying clean cubic values. The dirty fibre is already purely dirty. The clean fixed stages are all truthful; thus \(e\) is not fixed and all fixed cubic values vanish. If \(e\) were Gaussian, the other two Gaussian cubic values would vanish by the three donor moments. Only three nonfixed clean labels could then be active, contradicting the known minimum four. Otherwise the only possible nonzero cubic transfers are on the three Gaussian nodes and \(e\), hence all four are nonzero with their prescribed barycentric ratios.

The original first-four argument still applies even if a fifth-grade feature varies on another clean label or \(e\) has local dimension three. Before the first clean label outside \(0,1,2\), the moment of \(X(X-1)(X-2)\) gives \((z-2)v=B(z)\). At \(1\) and the third new label the cubic cannot change on a repeat by hypothesis; at 2 the factor \(z-2\) removes all cubic ambiguity. Thus the quartic identity determining the fourth label uses only these predecessor cubes. It forces alignment there as well. Throughout this aligned prefix the fifth-grade value equals \(J(z)+D_0(z)v\), so repeated stages cannot spoil the known inputs. In particular \(D_0(2)=0\).

There are only five nonfixed clean numerical sites and none of the first four is fixed. At least two are Gaussian. The sign comparison forces both extremes and \(e=4t/5\), so the first four are \(1,2,a,c\) in normalized units. A truthful fixed stage cannot precede the remaining Gaussian, since its nonzero integral of \(B\) would equal its zero marked moment of \((z-2)v\). That remaining label \(b\) receives \(v_b=25/256\) by the four cubic transfers. This is exactly the impossible six-clock prefix just proved. The consequence rules out e.g. a sole triply-dimensional **nonfixed** exceptional fibre and any spare nonfixed fibre varying only in the fifth-grade value. It does not exclude a nontruthful fixed fibre or the two-cubic-fibre alternative.

Run the shared verifier and 'python3 check.py | diff -u check.expected.txt -' with SymPy. The criterion is a statement about the specified actual prefix and the chart's graded identities, not about arbitrary RK methods. The unrestricted stage interval remains unchanged.
