# Exact prefix-kernel transfer for the nonsilent real width-19 first-clean-five chart

**Result.** In the original real strict width-nineteen ordinary rooted ERK12
protected two/five three-layer singleton chart with nonzero marker and no
shared fixed marker root, take a nonsilent corrected second \(d\)-mark,
first nonzero clean at physical5, and nonzero original \(c_3\).
Use the normalized \((0,a,b,1,1,r,r,s)\) prefix from the
[actual timing proof](../erk12-nineteen-protected-two-five-three-layer-nonsilent-first5-nonzero-old3-timing/README.md).
There is no such tableau when \(r\ne1/2\) and \(s\notin\{0,1/2\}\).
There is **no assumption** that the fifth scalar primitive \(R_4(5)\)
is nonzero. The genuine original prefix kernel below is also valid
at \(r=1/2\) or \(s=0,1/2\); only the comparison exclusion in §3 needs
to set those labels aside. The separate first-clean6 and unrestricted
width-nineteen problems are not addressed.

The grade is rooted size minus one. Work in normalized units, with \(A,c\)
rescaled by the true first-clean clock \(t\ne0\). Let
\(D\) be the actual quadratic fit of \(d=Ac-c^2/2\)
on the five dirty singletons and \(J\) scalar primitive from zero.
The actual \(F_5\) is \(dP_3(C)\) plus one head line. For the head choose
\[
     \omega=\frac{A(C^2d)}{\Omega},\qquad
     \Omega=[A(C^2d)]_5=-\frac{a^2(r-1)}{24(a(r+1)-r)}\ne0 .
\]
It is genuine pure grade five (not \(R_4/R_4(5)\)).
Its clean reads at actual \(1,5,7\) are respectively
\(0,1,\theta\), where \(\theta=r^3(6r^2-15r+10)\ne0\).
The exact literal replay verifies this by separating the two
actual marked taps and does not divide by \(R_4(5)\).
On all nonterminal clean rows the original
[nonzero-marker relation](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
therefore gives
\[
       X D_5(tX)=\omega(X)\Lambda_t(X),\qquad
       \Lambda_t(X)=D_5(t)+\frac{X-1}{r-1}
                       \left(\frac{rD_5(tr)}{\theta}-D_5(t)\right).
\]
Indeed replacing the chosen grade-five head changes only its scalar
normalization on cleans and a vector in \(dP_3(C)\).
Before division for the displayed normalization, the true marker at 1
is nonzero: if its \(Q(t)=0\), the marker relation would give \(F(t)=0\)
in violation of no sharing. The same identity then gives \(D_5(t)\ne0\).
There is no assumption that the resulting \(\Lambda_t\) is nonconstant.

## 1. Actual projected kernel through physical8

An arbitrary genuine grade-five pair can be written as numerical input
\(P(c)+\lambda\omega+dR(c)\), scalar model \(P\), with
\(P\in P_5,\ R\in P_3\). Here the scalar model of the
bush vector \(c^j\) is \(X^j\). We characterize which \((P,\lambda)\)
can be made numerically zero on all eight literal first rows
by the actual \(R\); no rows are merged.

Put \(H=X(X-1)(X-r)\) and let \(M\in P_2\) interpolate
\((0,0),(1,1),(r,\theta)\).
The actual three clean reads first give \(P+\lambda M=H H_2\)
for a polynomial \(H_2\in P_2\). Define
\[
 D_*=\frac{2X^2r-4X^2+3X-r}{4(r-1)},\qquad
 H_2=\kappa D_*+(X-\tfrac12)L_1,\quad L_1\in P_1 .
\]
This is a direct sum, since \(D_*(1/2)=-1/8\).
The fitted \(D\) is a nonzero scalar multiple of \(D_*\).
The split at the two actual pairs at \(1,r\) prescribes \(R\) there:
\(R-\lambda V\) is divisible by \((X-1)(X-r)\), with \(V\in P_1\)
taking values \((1-\omega_4)/D(1)\) and \((\theta-\omega_6)/D(r)\).
The quotient is affine, so on the other three **actual dirty** rows
at \(a,b,s\) the three numbers
\[
  \frac{X H_2(X)}{D(X)}+\lambda V_j,\qquad
  V_j=\frac{\omega_j-M(X)+D(X)V(X)}{D(X)(X-1)(X-r)}
\]
must be the values of an affine polynomial (with the minus sign
absorbed into that unknown quotient).
There is no denominator \(X\) in this formula.

From the exact \(b\)-relation,
\[
             \mu=\frac{a(a-1/2)}{D(a)}
                         =\frac{b(b-1/2)}{D(b)}\ne0 .
\]
The polynomial \(\Phi=X(X-1/2)-\mu D\) vanishes at \(a,b\),
has nonzero constant, and has degree at most two. Its value at
the distinct actual dirty \(s\) is nonzero.
Thus the difference from the affine interpolation through \(a,b\)
in these three equations is
\[
   \{\Phi(s)/D(s)\} L_1(s)
                          +\lambda\{V_8-\operatorname{aff}_{a,b}(V)(s)\}.
\]
The exact literal replay gives
\[
 \Gamma(r,s)=\frac{V_8-\operatorname{aff}_{a,b}(V)(s)}{\Phi(s)/D(s)}
  =\frac{2(12r^3s+6r^3-36r^2s+3r^2+23rs+r-10s+1)}{r-1}.
\]
Consequently the projected kernel is exactly the three-dimensional
space
\[
  P+\lambda M=H\bigl(\kappa D_*+(X-\tfrac12)L_1\bigr),\qquad
  L_1(s)+\lambda\Gamma(r,s)=0.                                      \tag{1}
\]
The divisions above use only actual nonzero \(a,b,a-b,\Omega\), the
already validated row-eight pivot from the timing theorem,
\(D\) at dirties, \(r(r-1)\), and the differences of the
five original distinct dirty clocks. In particular (1) applies also
when \(r=1/2\) or \(s=0,1/2\) if the original dirty clocks are distinct.
The original compensating \(R\) is unique, since evaluation on its
five distinct dirties is injective on \(P_3\).

An immediate **original-row** use is to take the three (model, head)
basis pairs
\[
    (HD_*,0),\quad
    (H(X-\tfrac12)(X-s),0),\quad
    (-M-\Gamma H(X-\tfrac12),1).
\]
For each pair define \(\mathcal J_P(X,W)=JP(X)-W\,\mathcal A_P(X)\),
where \(\mathcal A_P\) is affine interpolating
\(\mathcal A_P(1)=JP(1)\) and \(\mathcal A_P(r)=JP(r)/\theta\).
The numerical input with its own compensating \(R\) vanishes on
physical1--8, so its genuine advance at 5 and 7 is zero.
Since \(AF_5\subset F_6\) and the true pair advance has scalar model \(JP\),
its discrepancy from that model has clean read in \(\omega P_1\),
and the two nonzero anchor reads determine it.
At each actual physical clean \(i\ge9\) with clock \(y\), this proves
\[
  \mathcal J_P(y,\omega_i)=
     \sum_{9\le j<i} A_{ij}\{P(c_j)+\lambda\omega_j\}.                \tag{2}
\]
All the later donors in (2) really are clean. This statement requires no
comparison tableau and no grade promotion.

## 2. Equal kernel for the guarded comparison

Now assume \(r\ne1/2,\ s\notin\{0,1/2\}\). Use the eight numerical
rows of the [old-zero first-five inlet](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-general-inlet/README.md)
at the same \(r,s\), with formal bank
\((0,1/2,0,1,1,r,r,s)\), \(D_*\) on its dirty rows, and
\(\widetilde\omega=120\widetilde R_4\).
These are exact strict incoming rows from that proof's formulas, not
an assumption that a second full ordinary tableau exists.
Their five dirty clocks are distinct by the stated guards.
Also \(r\ne3/4\) by the original timing, so the required comparison
nonsilence follows from the old-zero inlet's exact calibrated mark.

In this bank the analogous \(P+\lambda M=H H_2\) still holds.
The paired dirty read at old zero, in addition to 1 and \(r\),
now determines a quadratic \(\widetilde V\) with
\(\widetilde R-\lambda\widetilde V\in\mathbb R H\).
On the two unpaired dirty rows at \(u=1/2,s\)
the actual necessary and sufficient conditions are that
\[
 H_2(u)/D_*(u)+\lambda\,
 \frac{\widetilde\omega(u)-M(u)+D_*(u)\widetilde V(u)}
                         {D_*(u)u(u-1)(u-r)}
\]
have equal values. The difference of the \(H_2/D_*\) terms is
\((s-1/2)L_1(s)/D_*(s)\). The literal replay verifies that the other
difference divided by this same coefficient gives exactly
\(\Gamma(r,s)\). Thus (1) holds on the original and comparison banks with
the *same* scalar model \(P\) and normalized head coefficient \(\lambda\),
but possibly different compensating \(R\).
In both banks the numerical prefix-read map from the eleven parameters
\((P,\lambda,R)\) has rank eight, by this exact three-dimensional
kernel and uniqueness of \(R\).

## 3. Which actual continuation equations transfer

For each original clean receiver \(i=9,10,11\), keep all its actual
taps \(A_{ij}\) to previous clean donors \(j\ge9\), at their original
clocks and original normalized heads. On the comparison bank take,
for an arbitrary formal input \((P,\lambda,\widetilde R)\), the
affine function \(\widetilde\ell\) determined at physical 5 and 7
by the comparison rows' two reads of \(\widetilde A\widetilde v-JP\),
dividing there by the normalized heads \(1,\theta\).
Prescribe at \(i\) the numerical read
\[
  JP(y)+\omega_i\widetilde\ell(y)
              -\sum_{9\le j<i} A_{ij}\{P(c_j)+\lambda\omega_j\}
\]
on the first eight comparison coordinates.
It is a linear functional of the eleven parameters.
When the eight prefix reads are zero,
\(\widetilde\ell=-\mathcal A_P\) and (2) says this functional is zero.
It therefore factors through the eight physical prefix coordinates.
Rank eight gives one unique literal comparison incoming row to
those coordinates. This is a strict row, using only actual earlier
indices in the comparison list.

By construction all comparison clean-row equations used in the
[repeat9 proof](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-clean9-repeat/README.md)
now hold: the scalar primitives through \(R_5\), the separate
\(Ad,A(Cd),A(C^2d),A(C^3d)\) reads, and \(A\widetilde\omega\), with their
actual affine coefficients calibrated at comparison 5 and 7.
For instance, for \(P=1,X,X^2,X^3\) the comparison anchor
discrepancies are zero, so these give the true causal row sums and the
lower scalar clean moments. For \(P=X^4\) the comparison discrepancy at
the anchors is \(\widetilde\omega/120\), giving exactly
\(120\widetilde R_4(i)=\omega_i\). The pure
\(A(C^2d)-5R_4/2\) has zero comparison anchor read, so its clean
read vanishes too. All tests with inputs \(dP_3\) and the head
are made with that same formal input, not from equality of individual
raw rows. The original normalized marker above is retained at each
comparison clean. This supplies the
[singular repeat](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-singular-repeat-exit/README.md),
[singular tenth](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-singular-clean10/README.md),
[regular projection](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-regular-projection/README.md),
and [small regular fibres](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-regular-small-factors/README.md)
algebra exactly as paid there. In particular any additional pivot at
clean10, including whether a clean clock equals \(1/2\), is tested in
those original equations. The synthetic row needs no quadrature weights.

The remaining [grade-seven gate](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-H228-clean11/README.md)
also transfers, from a **true original** pure input.
Set \(P_*=H(X-1/2)\). In the original take
\(R_*=-\mu(X-1)(X-r)\) and \(\lambda=0\); on physical
1--8 the genuine pair \((P_*(c)+dR_*(c),P_*)\) is zero
except at raw8, with read \(\kappa_8=(s-1)(s-r)\Phi(s)\ne0\).
In the comparison take \(\widetilde R_*=0\), whose raw8 read is
\(\widetilde\kappa_8=s(s-1)(s-r)(s-1/2)\ne0\), and zero
on all earlier coordinates. The later clean donor reads of both
inputs are \(P_*\) and the advances at the two anchors are zero by
literal strictness. Both have the same scalar model \(P_*\).
The compensated advances thus give exactly
\[
   \kappa_8(Ae_8)_i=\widetilde\kappa_8
                                  (\widetilde A e_8)_i
              \quad(i=5,7,9,10,11).
\]
On the original, \(e_8\in U\subset F_6\) by interpolation on the five
distinct dirty singletons. Its actual advance lies in
\(F_7=U+\omega P_2(C)+\mathbb R(JF)(c)\) by the
[real rank-seven theorem](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four).
Therefore the true five-observer determinant in the grade-seven gate
is zero, and equality of the displayed reads transfers this one
determinant, with a common nonzero column scale. No grade-seven space
for the synthetic matrix was assumed.

The cited exact proof exhausts the resulting two singular branches
and every regular projection factor. Therefore the guarded original
chart is impossible. This does not endow the comparison rows with
ordinary or weighted order, nor does it assume numerical collapse at
any dirty/clean pair. The \(r=1/2,s=0,1/2\) comparisons remain outside.

Run `python -B replay.py` using SymPy. It checks both literal prefix
kernels and the two anchor reads with a nonzero \(\Omega\) and
without a divisor \(R_4(5)\). The final obstruction reuses the cited
exact control scripts, as specified in their source packets.
There is no native Lean or global lower-bound claim.
