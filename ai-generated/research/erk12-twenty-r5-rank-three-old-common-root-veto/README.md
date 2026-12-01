# Common-root completion of the guarded four-rough old-bank exclusion

This closes the noncoprime complement of the
[rank-three regular old-bank packet](../erk12-twenty-r5-rank-three-old-regular-veto).
Keep all of its actual physical forward, reverse, and scalar hypotheses:
a true size-six forward space of dimension at least three with the
stated \(B_6,B_7\) spans, seven distinct live nonendpoint scalar
receivers and the exact degree-eleven rule, plus five distinct physical
old rows with four nonzero quadratic defects and true quadratic
decoder kernel \(\langle d,Cd\rangle\).
This does not claim a restriction on every twenty-stage tableau.
The shared-root analysis includes the only possible zero-four-row
predictor branch in this construction, not only regular perturbations.

From the prior scalar argument the live cubic case and full quartic
rank are excluded. In the remaining dead-cubic rank-three case, use
\(\sigma=YS\), \(S=Y^2-QY-P\), and the exact clock scaling with the
first scalar nonzero clock equal to one. Write
\(S=(Y-\xi)(Y-\eta)\) with \(\xi\) the shared root.
The other root is real, nonzero, and distinct by the previously
paid discriminant. In the dark-first case
\((P,Q)=(-3/10,6/5)\);
in the first-live case \((P,Q)=(-t/2,3(t+1)/4)\) for the distinct
live second clock \(t\ne0,1\). If \(t<0\) the roots have opposite
signs; otherwise their common sign in this normalization is positive
and their ratio or its reciprocal exceeds two, since
\((\xi+\eta)^2/(\xi\eta)>9/2\).
(The dark-first ratio is \(24/5\) for this squared-sum expression.)
Thus \(3\eta-2\xi\ne0\). The target degree-two direction is
\[
       \widehat J=Y(Y-\zeta),\qquad
       \zeta=\xi\eta(\xi+\eta)/(\eta^2-\eta\xi+\xi^2).
\]
The quadratic denominator is nonzero at these real roots.
No sign condition on the actual scalar masses is used.

## The common root is one physical outlier

The exact old profile identity is \(\sigma(v)=L_1(v)d\) with
\(L_1\) affine. Here \(L_1=\gamma^{-1}(Y-\xi)\) for a nonzero
\(\gamma\). On every ordinary clock of this bank,
\[
                         d_x=\gamma x(x-\eta).
\]
If no old clock were \(\xi\), this would make the entire actual
\(d\) a quadratic in the old clocks, contradicting the decoder frame.
There is therefore exactly one old nonzero stage at \(\xi\), and
its \(d\) value must differ from the displayed quadratic; otherwise
the frame again collapses. Nonzero actual defects also prevent any
of the other old clocks from being \(\eta\).

If the outlier is the **last** old row, its four predecessors
\(0,a,b,c\) are all on the displayed quadratic.
With \(m=-\gamma\eta,n=\gamma\), the original condition
\(Ld=F(v)d\) (\(F\) affine) on their three nonzero receivers gives
\[
  (F-m-nE)(x)(x-\eta)=x(x/3-\eta/2)
                         \qquad(x=a,b,c).
\]
Both sides have degree at most two. They must agree identically,
but evaluation at \(\eta\) leaves a nonzero right side
\(-\eta^2/6\). This also settles the vanishing four-row predictor:
if the outlier occurs earlier, the first four rows include it and
two nonzero normal values as well as the origin; no quadratic fits
these four, since the two nonzero normal values and the origin
already fix that quadratic.

## Original row recovery for the first three outlier positions

Use \(D(Y)=\gamma Y(Y-\eta)\) as the normal defect, and
let \(mY+nY^2\), \(m'Y+n'Y^2\) be respectively the actual first-three
interpolants of \(d,Cd\) on \(0,a,b\), retaining the outlier there
if present. Define
\[
 U=Y^2/2+D,qquad V=Y^3/3+E D,qquad
 P_4=F D-mU-nV.
\]
At a normal receiver the first two clock reads are \(U,V\).
The original predecessor clock matrix has nonzero pivots
\(a,b,b-a\); the affine quotients \(E,F\) are measured on the
actual first two rough rows (and divide by their nonzero defects).
Write
\[
 o=d_c-mc-nc^2,\qquad
 \kappa=(c d_c-m'c-n'c^2)/o .
\]
The earlier observation proves \(o\ne0\) in these three positions.

If the outlier is \(a\) or \(b\), put \(x\) for the other early
nonzero clock, which is normal. The true normal row four at \(c\)
requires \(P_4(c)=0\); \(P_4\) is divisible by \(Y(Y-x)\),
and the quotient is affine. Denote its leading coefficient by
\(A_4\). One cannot lose this pivot. Otherwise the actual distinct
receiver forces \(P_4\equiv0\). At \(Y=\eta\) it gives
\(m=-2\eta n/3\), and \(n\ne0\) because \(d_a\ne0\).
Dividing the resulting identity by \(\gamma Y(Y-\eta)\) as a
*polynomial* gives \(F=m+nE+nY/(3\gamma)\).
At the actual first rough row, \(F(a)=0,E(a)=2a/3\)
then force \(d_a=\gamma a(a-\eta)\).
At the actual second rough row, use its exact clock tap
\(u=(d_b+b^2/2)/a\), \(F(b)d_b=u d_a\), and
\(E(b)d_b=u a^2-b^3/3\).
Substitution yields \(d_b=\gamma b(b-\eta)\).
Thus neither early row could have been the required outlier.
This calculation, with no division by \(3a-2\eta\) or
\(3b-2\eta\), is checked separately by the replay.

If the outlier is \(c=\xi\), the original fourth read instead
solves
\[
 (F(c)-m-nE(c))d_c=mc^2/2+nc^3/3 .
\]
Here \(m=-\gamma\eta,n=\gamma\), and the right side is
\(\gamma\xi^2(2\xi-3\eta)/6\ne0\).
Thus the actual divisor is nonzero; no zero-pivot option is lost.
In all three positions the two fourth-row clock equations now
give its two original taps on rows \(a,b\), with the remaining
origin tap determined by its sum.

As in the coprime case, quartic rank three gives the true
\(L(Cd)=G(v)d\), where \(G\) is the quadratic through the first
three actual ratios. Write its leading coefficient as \(G_2\).
The actual normal final row's tap on \(c\) is \(P_4(r)/o\);
therefore it requires
\[
             P_5(r)=0,\qquad
 P_5=m'U+n'V+\kappa P_4-G D .
\]
For outliers at \(a\) or \(b\), divide by \(Y(Y-x)(Y-c)\);
for an outlier at \(c\), divide by \(Y(Y-a)(Y-b)\).
These roots are the actual normal earlier rows, not the outlier
row with a replaced defect. In both cases the quotient has
degree at most one. Its leading coefficient is \(-\gamma G_2\).
For the third-slot outlier, the exact replay gives
\(G_2=\eta/(3\eta-2\xi)\ne0\). For the first two slots, in the
reduced rational expressions formed from the actual guarded
predecessor operations, the numerator of \(G_2\) equals
\(\pm\operatorname{num}(A_4)\), so again the slope is nonzero.
The final row is therefore solved with an original nonzero divisor.

## Direction invariant in each earlier slot

The actual required direction is tested by
\[
       D_* =\sum_{i=1}^4
             \frac{\widehat J(v_i)}
              {d_i\prod_{j\ne i}(v_i-v_j)} .
\]
This is a third divided difference. It must be zero if
\(D_RC^2d\) is in the direction of \(\widehat J\), since
\(\widehat J(v)/d\) would then be quadratic on the nonzero
old sites. It has no divided pivots beyond the actual clock
gaps and nonzero actual defects.

For the third-slot outlier the original final quotient gives
\(r=\xi(2\xi-\eta)/(3\eta)\). A zero root sum
\(\eta+\xi=0\) would give \(r=\eta\), an excluded zero defect.
Otherwise the exact invariant simplifies to
\[
 D_*=
 \frac{9\eta^3}{a(b-\eta)(\eta+\xi)(3\eta-2\xi)
                                (\eta^2-\eta\xi+\xi^2)}\ne0 .
\]
All shown factors were independently guarded above.

For the first-slot outlier write \(k=\gamma\), \(x=b\);
for the second write \(k=d_b\), \(x=a\).
The reduced numerator has the exact identity
\[
        \operatorname{num}(D_*)=-9\operatorname{num}(A_4)^2 L_j ,
\]
where in the two placements respectively
\[
 \begin{aligned}
 L_a&=2k(x-\eta)(\eta-2\xi)+\xi(\eta-3x+\xi),\\
 L_b&=2k(3x-\eta-\xi)+x\xi(2\xi-\eta).
 \end{aligned}
\]
Here the rational function conventions are those of the supplied
exact replay. The circuit divides only by the nonzero physical
clocks, their gaps, the original \(d\) values, the nonzero
\(\gamma\), the real quadratic \(\eta^2-\eta\xi+\xi^2\),
the established fourth predictor and the earned affine leading
coefficients. A reduced denominator divides the product of the
original guarded denominator factors of the defining circuit;
it cannot acquire a new zero on that domain. In particular
\(A_4\ne0\) implies its reduced numerator nonzero.
So \(D_*=0\) would force \(L_j=0\).
Without solving or dividing this last linear factor, the exact
same calculation gives
\[
 \begin{aligned}
 (c-r)A_4
   &=\frac{\eta(2k(x-\eta)+\xi)}
            {18(x-\eta)(x-\xi)^2}L_a,&(a=\xi),\\
 (c-r)A_4
   &=\frac{\eta(2k+x\xi)}
            {36k(x-\eta)(x-\xi)^2}L_b,&(b=\xi).
 \end{aligned}
\]
All denominators here are basic old guards, including
\(x\ne\eta,\xi\) and \(k\ne0\).
Thus both early placements would give the forbidden same
literal clock \(c=r\), without a sign, normalization, or
vanishing-coefficient subcase of the last linear factor.

This completes the common-root placements and, together with
the immediately preceding coprime certificate and the two earlier
Gram scopes, closes the stated **four live rough, distinct old
clock, five-old quadratic-decoder** construction for the guarded
true forward source spans. Old repeated clocks, fewer than four
nonzero quadratic defects, weaker forward source spans, and other
stage constructions remain outside.

## Replay

    sha256sum -c MANIFEST.sha256
    SYMPY_GROUND_TYPES=flint python3 -B symbolic.py

The replay uses exact multivariate rational functions and literal
row formulas. It does not use a numerical search, an interval
exclusion, or an elimination factor at a singular clock.
