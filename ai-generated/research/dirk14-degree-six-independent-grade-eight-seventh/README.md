# A literal separated seventh row with a forced zero self

Extend the exact [six-row grade-eight reverse head](../dirk14-degree-six-independent-grade-eight-head/README.md), preserving all six scalar and three true marked profiles. For every seventh clock distinct from those six, the actual seventh self coefficient must vanish. The example at $w=5/2$ has two nonzero new heights and pays all 63 scalar and marked reads on the seven original physical rows. This is a local reverse head, without scalar weights or attachment to the old bank. No DIRK tableau, full order, or improved stage bound is claimed.

## Separation forces the seventh self to vanish

Let $X_i$ be the six existing clocks, $\ell_i$ their degree-five cardinals, and $h_i$ the actual $D_2$ heights. Write $U$ for the genuine independent grade-eight direction of the predecessor. Retain its $\mu,T_3,T_4,T_5,R_0,R_1,R_2$; put
\[
 K_5(p)=[X^2]p+T_3[X^3]p+T_4[X^4]p+T_5[X^5]p.
\]
At a seventh clock $w$, its actual second-defect height $h$ and independent height $u$ must give the scalar law
$\mathcal A p=Jp+h K_5(p)+u[X^5]p$ for all $p\in P_5$, where $J$ integrates from zero. There are only six earlier chronological donors and the self. Thus for any actual self $d$ the first six row taps are uniquely
\[
       a_i=J\ell_i(w)+h K_5(\ell_i)(w)+u[X^5]\ell_i-d\,\ell_i(w).
\]
No assumptions on signs or on either output height have been made.

Let $L_j\in P_5$ interpolate the six actual inputs $X_i^j h_i$, $j=0,1,2$. For $j=2$ the original marked target has the additional $\mu u$; the other two targets are just $hR_j(w)$. The three true marked equations become
\[
 (A_j+d w^j)h+B_j u+C_j-d L_j(w)=0,\quad
 A_j=K_5(L_j)(w)-R_j(w),\quad
 B_j=[X^5]L_j-\mu\,\mathbf 1_{j=2},\quad C_j=J L_j(w).
\]
In particular the augmented determinant is zero on every actual solution, whether or not the two coefficient columns have full rank. Its constant and linear terms in $d$ vanish identically. With the displayed column ordering its exact value is
\[
 d^2\,\frac{(\sqrt{241}-11)\,w(w-1)(w-2)(w-3)(w-\frac32)(w-4)}{1000}.
\]
This uses the actual six donors and both calibrated high terms. The factor outside $d^2$ is nonzero precisely when $w$ is distinct from the six original clocks. Therefore every such seventh row has $d=0$, including any singular height-pivot case. Repeated numerical clocks are outside this conclusion.

## One exact seventh row

With $d=0$, use the first two mark equations to solve for $h,u$. Their two-by-two pivot is
\[
 A_0B_1-A_1B_0
   =-\frac{7\sqrt{241}+107}{500}\left(
     w^2+\frac{-449+25\sqrt{241}}{18}w+\frac{158-10\sqrt{241}}3\right).
\]
At $w=5/2$ it is live, and the third original mark is checked directly on the solution. The displayed unique row formula is then literal, with exactly zero self. Both $h$ and $u$ are nonzero in the real embedding of $\mathbb Q(\sqrt{241})$ fixed by the positive square root. The replay reevaluates every scalar and marked input on all seven actual rows, independently of the augmented determinant computation. The earlier $U$ remains independent of $hP_3$ because none of the six actual earlier coordinates has changed.

No later donor was used at this ordinal. A later row can use the seventh donor, and its interpolation discrepancy need not vanish. The forced-zero-self result here does not transfer to a later row with that donor enabled.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The dependency is the published six-row source, which is reconstructed inside this exact replay. Every equality and guard above is checked symbolically in the specified quadratic field.
