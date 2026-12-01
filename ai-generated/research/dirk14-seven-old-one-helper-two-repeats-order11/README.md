# A one-helper, two-proper-repeat literal 20-stage DIRK of exact order eleven

This exact real tableau is a new one-helper architecture, not a stage-bound
improvement. The project already has a real 13-stage DIRK11 and a verified
[real 21-stage DIRK14](../dirk14-twenty-one-restored/README.md).
The fixture also pays the full family through order fourteen with
largest root child at most seven. It does not have ordinary order twelve.

## Actual old and new rows, low restores, and scalar precision

Use the unchanged seven [old rows and their actual degree-four decoder](../dirk14-seven-old-two-proper-repeats-p4/README.md).
Put \(X=1-c,\ U=2X-1,\ B(U)=U^2-1\), \(I=\frac12\int_{-1}^1\),
and \(Jq(U)=\frac12\int_U^1q(T)\,dT\). The thirteen new physical
rows have \(U\)-coordinates in the following order:
\[
 \underbrace{3/5}_{\text{zero weight}},
 \quad a,\ z,\quad -a,-z,0,-2/3,2/3,-g,g,\quad z,\ a,\quad -1,
\]
where \(a=1/15,\ z=1/3,\ g=\sqrt{73653/91637}\in(89/100,9/10)\).
Both copies of \(a\) and both copies of \(z\) are individually live.
The new row \(U=-1\) is in addition to the old forward endpoint.

The eleven distinct scalar labels are \(-1,1,0,\pm a,\pm z,
\pm2/3,\pm g\). The old endpoints carry only scalar endpoint mass.
The weights of the thirteen new positions are zero at the helper,
half the cardinal weight at each member of each proper pair,
half at the late endpoint and the full cardinal weight at each
singleton. The other half at \(U=-1\) and the full \(U=1\) mass
are on the old physical copies. All these designated weights are
nonzero (no sign promise). The scalar hull \(\Omega\) is odd;
\(I(\Omega)=I(U^2\Omega)=0\), and \(I(U\Omega)=0\) by the exact
choice of \(g^2\). Hence cardinal weights \(I(\ell_i)\) give degree
13 by polynomial division. No root isolation beyond the explicit
positive square root is needed.

Write \(D\) for the old decoder and \(ED,JD\) for its evaluation
and its integral from the forward origin, respectively. The actual
matrix blocks are \(A_{LL}=N,\ A_{LO}=JD-NED\), with no new taps
in the old rows. The leading helper has raw \(N\) row zero,
so its original old-to-new primitive need not be zero. The three
restores on every live new row are \(N S_j=J S_j\), where
\[
 S_j(c)=c(c-1)\left(c^j-\frac6{(j+2)(j+3)}\right),\qquad j=1,2,3.
\]
Here the right side means integrating the displayed polynomial in
the forward coordinate, equivalently \(J\) after switching to \(U\).
At the first proper clock \(c=7/15\) all three identities with only
helper and self are exact:
\[
         N_{a,{\rm help}}=5488/18225,\qquad N_{aa}=28/225.
\]
The first two restore evaluation equations have determinant
\(448/703125\). Using the helper and first two proper donors gives
a live three-column restore matrix at every later row, with no
division by a zero row weight.

The independent exact census checks the old decoder through size
five and all three size-six discrepancies. The active new and two
old-copy profiles are pure through size seven. From all 85 *original*
trees of size at most seven the coefficient rank is six, giving
\(Z_7=\operatorname{ev}(BP_4)+\mathbb R e_{\rm helper}\), where
\(Z_m\) denotes the span of the true new residuals after subtraction
of the old decoder. Modulo the three restores, the unique residual
representatives zero in the first three new columns are
\[
                 W=\operatorname{ev}(B(U)(U-a)(U-z)P_2),
\]
with the helper entry overridden to zero. These statements concern
actual original stage vectors, not a synthetic output list.

## Weighted raw assignment and pointwise true defects

On the seven later receivers of hull
\(\Lambda=(U+1)(U-z)U(U^2-4/9)(U^2-g^2)\), assign the *weighted*
\(W\)-action \(f_i(q)=I(\ell_i Jq)\), with \(\ell_i\) the actual
cardinal of \(\Lambda\) at the receiver. The later \(z\) copy is used;
the earlier \(z\) copy is not. Give every unlisted row zero \(W\)
output, including the later \(a\) copy. This realizes all seven
moments in \(P_6\). It is causal: the first receiver is \(U=0\),
so it already sees the independent \(W\)-evaluations at \(-a,-z,0\).
The explicit Vandermonde solve uses just these three donors.

Let \(\omega_i\) denote the actual raw new weights and
\(D_j=N^\top(\omega X^j)-\omega X^{j+1}/(j+1)\).
Set the target for \(D_2\) to a vertical on the two \(a\) copies:
\(\delta(e_{a,{\rm late}}-e_{a,{\rm early}})\), with
\(\delta=\omega_{a,{\rm late}} X_a^3/6\).
For each raw column outside the first three, correct the
weighted entries on the last two proper rows \(z,a\)
and new \(X=0\) by ordinary degree-two Vandermonde
inversion, targeting true \(D_0=D_1=0\) and this \(D_2\).
The correction at the unavailable \(z\) receiver for the
\(a\)-late column is exactly zero: self tap \(X_a/2\)
and final weighted tap \(\omega_{a,{\rm late}}X_a/2\) have
the three required moments. The last column has zero
correction. Each correction kills \(W\), because all
three moment residuals kill \(W\) by the already paid scalar
moments and true integration by parts on \(I\). Thus
the provisional \(W\)-assignments survive literally.

Now restore every row in the already-available first positions.
Against each \(S_j\), integration by parts and the scalar
precision pay all \(D_k,\ 0\le k\le6\): \(S_j\) has the endpoint
factor and zero integral, hence \(J S_j\) gives zero at both old
copies. The prescribed targets also kill the restores. The actual
pointwise truth of \(D_0,D_1,D_2\) follows from their differences
being supported on the first three coordinates and killing the
invertible restore matrix. This proves all seven scalar placements
on \(Z_7\), and \(N^\top D_2\perp Z_7\): the two \(a\) reads
are equal (zero) on \(W\) and the primitive restores agree there
by the same clock. Because \(D_2\) is vertical, this also proves
\(D_2\perp Z_8\): shallow profiles still agree at the two copies,
and the size-eight unary case is the paid \(N^\top D_2\) action,
with the old decoder correction equal at both copies.
The true two \(z\) profiles instead differ on some original
size-eight tree: their nonzero difference on \(W\) is replayed;
some actual size-at-most-seven input supplies it by the rank
audit, and the common-clock decoder correction cancels.

## Full ordinary order and replay

The true lift of \(D_j\) to the original twenty-stage block is
\((-(ED)^\top D_j,D_j)\), by integration by parts on every
degree-four old coordinate and the exact scalar quadrature.
The original tree induction then gives order eleven. A shallow
tree uses only pure weighted primitives. A unique child of
size at least seven (two require size at least fifteen) has
otherwise pure siblings. Comparing its actual adjoint to the
integrated polynomial weight reduces to smaller total size or
smaller largest child by adding leaves at that child's own root.
Through order eleven it uses the seven moments on \(Z_7\),
\(D_0,D_1,D_2\) on \(Z_8\), and only the pointwise zero
\(D_0,D_1\) at higher sizes. The same calculation directly pays
all size-seven-child paddings through fourteen.

Independently the replay computes every elementary weight exactly
in the field \(\mathbb Q(g,\sqrt{15})\). The explicit four-component
arithmetic is rational; both \(g^2\) and \(15g^2\) are nonsquares,
so no floating equality is used. All **3,047 original conditions**
through order eleven check, along with all **336** retained
size-seven-child clock paddings. Of the 4,766 size-twelve tests,
1,495 fail. The first one, the root with three leaves and a
size-eight bush, has exact defect
\[
                    b^\top[c^3\odot A(c^7)]-\frac1{96}
                    =\frac{12737}{6735960000}>0 .
\]
Thus the ordinary order is exactly eleven. The only executable
predecessor is the linked seven-old source.

    python3 -B replay.py                   # SymPy and python-flint
    sha256sum -c SHA256SUMS
