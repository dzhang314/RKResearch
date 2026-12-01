# Four actual vertical-first-defect reverse rows, with a live split pair

Keep the [exact vertical repeated ingress](../dirk14-degree-six-vertical-d1-repeat-three-rows/README.md) at $y=-.23$, $x=.505$, then the second physical $y$, on the [same degree-six old root](../dirk14-degree-six-reversible-quadratic-old-root/README.md). This supplies a fourth literal reverse row, with original taps on **both** physical $y$ copies, and a new signed scalar rule paying all three distinct paid heights. All forty original low reads pass. Six actual reverse rows are still unbuilt and no ordinary order-fourteen or width claim is made.

## Use the averaged height only to derive the next original equations

For the first three physical rows, the identity
\[
               h_3-h_1=(x+y)(g_3-g_1)
\]
makes $h^\flat=h-(x+y)g$ flat across the two physical $y$ donors, with value $\bar h_y=y^2(y-3x)/6$. At the actual exterior row $x$, $g=0$ and $h_x=x^2(x-3y)/6$. The **actual** $\mathcal A g=s g+d h$ from the first three rows is retained, and in particular at a new exterior row it fixes the true difference of the taps on those two copies. This is not deletion or merging of the physical pair.

On scalar polynomials, the weighted average of the two earlier $y$ outputs uses only the two labels $y,x$. In the scalar moments on $1,X$ this average has pure outputs $y,y^2/2$ by the true $D_0=0$ and cancellation of the true vertical $D_1$. The actual exterior row $x$ has the same pure first moments evaluated at $x$. Thus in units $y=1$, $\varrho=x/y$, either of these two scalar contacts at $t$ has its pooled tap on $\varrho$ equal to $(t^2/2-t)/(\varrho-1)$ and its remaining tap on $1$. This is just a convenient calibration from two **actual** output equations; the averaged row is not used as an available forward stage. In these units the live pooled $h$ values are
$\bar h_1=(1-3\varrho)/6$ and $h_\varrho=\varrho^2(\varrho-3)/6$. They calibrate the affine cubic surplus ratio $T_3$ and the affine ratio $R^\flat$ of the true $\mathcal A h^\flat$ output after removing the genuine $g$ term. Since $\mathcal A g=s g+d h$, the $h^\flat$ ratio is exactly the true $h$ action ratio minus $(1+\varrho)d$ in the normalized units. No equality of physical $h$ values was assumed at the pair.

Let $C_2=(X-1)(X-\varrho)$ and $L_1$ interpolate these two actual flat heights. At a proposed exterior label $z$ with actual $h_z$ in the same units, the cubic scalar hull $(X-z)C_2$ is zero on all numerical donors, including both physical copies. Therefore its original scalar law requires
\[
                J((X-z)C_2)(z)+h_z\{T_3(z)-1-\varrho-z\}=0.
\]
The true $h^\flat$ input on all physical donors is represented by the quadratic
$L_1+(h_z-L_1(z))C_2/C_2(z)$. Its original marked residual is therefore
\[
   J L_1(z)+(h_z-L_1(z))\frac{J C_2(z)+h_z}{C_2(z)}
                                               -h_z R^\flat(z).
\]
The physical $g$ term subtracted from $h$ is still paid by its actual tap. The exact symbolic replay uses only these true equations. Substitute the height forced by the scalar cubic on its nonpolar branch. The marked residual becomes exactly
\[
 \frac{z^2(z-\varrho)(z-1)
              [(\varrho^2-6\varrho+1)z+2\varrho(\varrho+1)]^2}
 {4(3\varrho^2 z+\varrho^2-14\varrho z+\varrho+3z)^2}.
\]
No general polar or origin branch is excluded here. At our actual $\varrho=-101/46$ the selected regular root is separated, nonzero, and has live cubic coefficient. It gives physical clock and height
\[
    w=25553/401930,\qquad h_w=152998427319818509/19479263120717100000 .
\]

## The actual unsplit fourth row and its four original targets

On the actual four donors $y,x,y,w$, solve the independent input columns $1,X,X^2,g$ with targets $w,w^2/2,w^3/3+h_w,d h_w$. They are independent because the three distinct numerical clock columns are independent and the original unequal $g$ across the pair adds a distinct coordinate. This computes an actual lower-triangular row, not an averaged one. It has nonzero taps to **both** $y$ copies and exact zero self, admissible in an ordinary DIRK. Independently of the pooled derivation, rational arithmetic applies that very row to the actual original $X^3$ and $h$ vectors and verifies their genuine calibrated $D_3$ and $\mathcal A h$ targets exactly.

The actual four-column profile matrix $(g,h,Xh,X^2 h)$ is now invertible: the three distinct numerical flat-height contacts are live, and on the pair the independent vertical direction remains live. Thus the necessary next higher ratios of actual $D_4,D_5,\mathcal A(Xh),\mathcal A(X^2h)$ interpolate their true outputs through degree at most two (or the already allowed higher degree). The remaining lower ratios were fixed and directly checked. All forty original low reads are executed in fraction arithmetic, including these two unsplit nontrivial marks. The newly fixed $T_4$ and $h$-padded action are not yet paid at any fifth row.

## Live signed scalar reattachment

On the five-old hull $B$, the already paid three numerical late sites $y,x,w$, and rational spare sites $-.86,.29$, solve for the four lower coefficients of a monic quartic and the common pooled amplitude $\lambda$. The three signed actual amplitude equations match $\bar h_y,h_x,h_w$ exactly, and the two affine mod-$Q$ equations match the original Cauchy condition with **fourteen distinct total scalar sites** and no added mass parameter. Thus all original top marker and conditional high proofs of the preceding vertical fixture still apply. The four remaining roots are isolated by strict real sign brackets near
$-1.3112258,-.3466588,.6256668,.8800788$; they are all simple. The fourteen actual scalar labels have pairwise spacing above $.099$, $|Q|>.055$, and cardinal mass bounds $1.6\cdot10^{-9}<|w_i|<.32$. At the repeated $y$ use equal halves of its nonzero mass as before; both remain live and the two literal $g$ and $h$ profiles are different. The exact amplitude equations keep all previous normalized reads unchanged even though the physical signed transpose uses new weights.

The current data leave six unbuilt reverse rows. The exact scalar/rank identities and conditional high implication are not a completion, and no rooted order at width twenty is claimed.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

This replays the independent prior actual rows, the exact fourth square, the **unsplit** rational fourth row and all original actual reads, and the real affine quartic scalar attachment guards.
