# A zero-pooled sixth adjoint space must escape its clock localization

**Result.** Let a real ordinary lower triangular order-fourteen Runge–Kutta tableau have a literal first zero row and genuine pure dimensions \(f_6=5,\ f_7=7\), with the direct grade-seven scalar/pure split. For \(M_j=\operatorname{Ann}E_{13-j}\), suppose every \(r\in M_6\) has sum zero at each numerical clock. Then the span of the single-clock restrictions of \(M_6\) is **not** contained in \(M_7\). In fact the pooling premise is only needed for the subspace \(b\odot F_6\subset M_6\).

**Consequence.** In the full-\(E_{12}\) real twenty-stage flag \((e_6,e_7,e_{11})=(12,15,19)\), the true quadratic adjoint line cannot have exactly six actual numerical support labels and all six pools zero. This covers both terminal cases, every physical support arrangement of \(M_7\), and both fifth ranks. No size or coincidence hypotheses about physical fibres are needed. The unrestricted 20–21 stage interval is unchanged.

## 1. The proposed containment gives a pure invariant enlargement

Use \(P_\tau\) for the coordinate projection onto the actual rows with numerical clock \(\tau\). Suppose \(P_\tau M_6\subset M_7\) for each actual \(\tau\). If \(f\in F_6\) then
\[
      r^{\mathsf T}P_\tau f=(P_\tau r)^{\mathsf T}f=0
                       \qquad(r\in M_6)
\]
by \(f\in E_6\). Therefore \(P_\tau f\in E_7\). Also \(b\odot f\in M_6\) by the genuine order-fourteen pairings, so the zero-pool premise gives \(b^{\mathsf T}P_\tau f=0\). All scalar tests \(b^{\mathsf T}C^j P_\tau f\), \(0\le j\le6\), consequently vanish as well; multiplication by the clock on this block just multiplies by \(\tau\).

For \(g=P_\tau f\), decompose \(g=p(c)+h\), \(\deg p\le7,\ h\in F_7\). Those scalar tests and the genuine \(7+6=13\) pairings give
\[
                  \int_0^1 p(x)Q(x)\,dx=0\qquad(\deg Q\le6).
\]
Hence \(p\) is a multiple of the shifted Legendre polynomial \(L_7\). Both \(g\) and \(h\) vanish at the literal first zero row: \(f\) and all pure vectors do, and coordinate localization preserves that entry. Therefore \(p(0)=0\) and \(p=0\) since \(L_7(0)\ne0\). Thus each \(P_\tau f\) is genuinely in \(F_7\).

Let \(K\) be their span over all \(f\in F_6\) and all clocks. It satisfies
\[
                        F_6\subset K\subset F_7,\qquad CK\subset K.
\]
This need not be a coordinate mask or a space of block indicators.

## 2. The three-detector obstruction to that enlargement

Choose earliest chronological echelon pivots on each same-clock subspace of \(K\). This gives a lower triangular, clock-commuting projection \(Q\) onto \(K\): reduce each block basis to unit values at its pivots, taking each basis vector zero strictly before its own pivot, and sum those vectors weighted by the original pivot entries. Let \(\pi\) retain nonpivot coordinates of \((I-Q)\) and \(E\) reinsert zeros at the pivots, so \(E\pi=I-Q\) and \(\pi E=I\). The retained operator \(T=\pi A E\) is lower triangular in the original retained chronology. Put \(\beta=\pi\mathbf1\) and let \(C'\) be the retained clock. The scalar moments of the base \(\beta\) with the functional \(b^{\mathsf T}E\) agree with the original quadrature, since \(K\subset F_7\) is pure and \(b^{\mathsf T}Q=0\).

For every polynomial \(p\) of degree at most six, put \(Jp(x)=\int_0^xp(t)\,dt\). The actual identity is
\[
 T\bigl(\beta\odot p(c')\bigr)-\beta\odot Jp(c')
       =\pi\bigl(Ap(c)-Jp(c)\bigr)-\pi A Qp(c).
\]
The first term lies in \(\pi F_7\) by the true degree-seven primitive discrepancy; the second lies in \(\pi AK\). Since \(AF_6\subset F_7\) and \(F_6\subset K\), the sum of these two ranges has dimension at most
\[
        \dim\pi F_7+\dim(K/F_6)
        = (7-\dim K)+(\dim K-5)=2.
\]
No invariance of \(K\) under \(A\) is used, and the retained operator is not asserted to be a smaller Runge–Kutta method.

By the retained exact scalar moments there are at least three distinct nonzero retained clocks with nonzero scalar base entries: otherwise the square of \(x\) times the hull of their at most two nonzero labels integrates positively but has zero quadrature. Choose the first three such proper debuts \(a,t,u\). For \(p\in x(x-a)(x-t)(x-u)\mathcal P_2\) the actual retained input vanishes through the third debut, also at every earlier base-dead entry and every earlier zero clock. Causality gives zero numerical outputs there. The three primitive evaluations \(Jp(a),Jp(t),Jp(u)\) are independent: a joint kernel primitive has four distinct double roots \(0,a,t,u\) in degree at most seven. Multiplication by the three nonzero base entries preserves that rank. This contradicts the bound two.

## 3. Apply to the six-label quadratic band

Use only the initial rank and adjoint-band argument in [the two escaping directions note, §1](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#1-what-the-actual-ranks-pay), before its later physical support premise. The genuine ranks \((12,15,19,20)\) force \(C(2)\), the literal first zero row, \(f_6=5,\ f_7=7\) and the direct grade-seven scalar split. The four ordinary steps from grade seven to eleven are single. If the quadratic generator \(q\) has exactly six physical support labels, the true clock advances and these ranks give
\[
             M_6=q\mathcal P_4(C),\qquad q\mathcal P_5(C)\subset M_7 .
\]
This also follows immediately from \(M_2=\mathbb Rq\) and the genuine clock advances: six distinct labels give the required independent powers. For the terminal case the generator is any actual nonzero generator of \(M_2\), not a defect claimed nonzero after normalization. Full \(E_{12}\) and the actual spaces through it are unaltered if that normalization is used, and the present proof uses only the original flags.

If all six pools vanish, \(M_6\) is zero-pooled. The single-clock restrictions of \(q\) lie in \(q\mathcal P_5\) by polynomial interpolation on the six distinct labels, independently of the number or ordering of their physical rows. Therefore all localizations of \(M_6\) lie in \(M_7\), contradicted by §§1–2. Together with the original reflected five-label obstruction this raises the all-zero-pool label floor to seven for the whole rank window. Larger support counts are not excluded solely by this proof unless their actual clock localization still lies in \(M_7\).

## Replay

The replay verifies the cited exact endpoint and gives two exact implementations of controls for same-clock echelon projection and three-detector independence. The mathematical obstruction is the actual flag and causal argument above, not a test of example tableaux. No Lean-native certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
