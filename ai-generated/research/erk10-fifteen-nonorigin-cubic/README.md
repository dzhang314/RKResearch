# One cubic controls the nonlinear non-origin spectrum

This concerns the ordinary-single-pair fixed-horizon split-host raw chart
\((0,a,b,c,c,d,e,f,g,h,R)\), with external origin \(Y=1\), in the
**non-origin** branch \(A(1)\ne0\) of the affine grade-two numerator.
It neither assumes nor concludes any general rational stage minimum.

The actual late moments in the [late-node chart](../erk10-fifteen-split-host-late-chart/README.md)
give \(h,f\) as rational functions of the independent \(c,g,R\).
For instance
\[
 (c,g,R,h,f)=(1/2,2/3,1/4,19/20,22/39)
\]
is an explicitly rational split outer spectrum. The separate
origin-root outer condition is **not** imposed here.

## A necessary cubic without a head-pivot assumption

Use \(I(P)=\int_0^1P(Y)\,dY\) as a rational polynomial functional.
Write
\[
\begin{gathered}
 B(Y)=Y(Y-1)(Y-c),\quad T(Y)=(Y-f)(Y-g)(Y-h),\\
 P_\tau=Y(Y-c)+\tau(1+\omega Y),\quad
 Q_4=(Y^2-sY+p)P_\tau,\quad D_7=Q_4 T,\\
 \omega=(D(c)-1)/c,\qquad D(c)=210c^4-336c^3+168c^2-28c+1 .
\end{gathered}
\]
Here \(s=a+b\), \(p=ab\), \(\tau=de\ne0\).
Let \(V=V_c\) be the actual terminal cubic, put
\(\beta=V(0)/T(0)\), and let \(V_2=(V-\beta T)/Y\).
For the four head ratios use the exact scaling
\[
 \widehat A=(N(0)/p)A=\tau A_0,\qquad
 A_0(Y)=k+\ell Y,\qquad N_0(Y)=p-(c-s+2p/c)Y.
\]
Thus \(A N=\widehat A N_0\), as in
[the common head solve](../erk10-fifteen-split-fixed-q-spectrum/HEAD-SYMMETRY.md).
The two actual head equations are affine in \(s,p\) with entries
affine in \(\tau\); the second is \(I(B Q_4 V_2)=0\).

At \(z=f,g,h\) the scalar cardinal numerator is
\(\mu_z=I_Z(B(Z)Q_4(Z)T(Z)/(Z-z))\). If
\(T(Y)=Y^3+t_2Y^2+t_1Y+t_0\), its quadratic interpolant is
\[
 M_T(Y)=I(BQ_4)(Y^2+t_2Y+t_1)
              +I(Y BQ_4)(Y+t_2)+I(Y^2BQ_4).
\]
Consequently \(\Theta=\operatorname{rem}_T(M_T V_2)\) is the polynomial
whose values are \(\mu_z V(z)/z\) at those three sites. Its quadratic
coefficient equals \(I(BQ_4 V_2)\): take the leading divided difference
on the three distinct tail sites and substitute their cardinal integrals.

In the non-origin case the true nonlinear quotient is
\(Q_2(Y)=\sigma(Y-R)(1-Y)\), with \(\sigma\ne0\).
The [exact ordinary cardinal equation](../erk10-fifteen-split-host-late-chart/README.md#one-explicit-ordinary-cardinal-equation-including-a10)
therefore requires \(\Theta\) proportional to \(A_0\), not just affine.
This uses no division by an individual score. In particular
\[
 k[Y]\Theta-\ell[1]\Theta=0.
\]
This functional is linear in the coefficients of \(Q_4\), so substituting
\(Q_4=(Y^2-sY+p)P_\tau\) makes a third row affine in \(s,p\)
with entries of degree at most one in \(\tau\).
The determinant \(C(c,g,R;\tau)\) of these three rows has degree at most
three in \(\tau\), and it must vanish even when the ordinary two-row
Cramer pivot is zero.

At the displayed center, the primitive cubic is
\[
   107600091571325\tau^3-32692496039640\tau^2
   -4342746664868\tau+362024293632 .
\]
It has no projective root modulo \(13\). This proves generic
irreducibility over \(\mathbb Q(c,g,R)\): clear the paid outer
denominators in the localized polynomial UFD, apply Gauss's lemma,
and specialize at the center where the cubic retains degree three.
A factorization into positive degrees would retain both degrees there.
Thus a rational-function section \(\tau(c,g,R)\) on the entire regular
open mesh cannot exist. Special rational anchor subfamilies are not
excluded by this fact.

## Why the true reciprocal moments are automatic

Assume the literal cardinal and head-contact guards. In particular
the ordinary singleton \(z\in D_7^{-1}(0)\) has \(\mu_z\ne0\), and each
of the four head contact sites has \(A(z)N_0(z)\ne0\).
These are paid by the [non-origin score argument](../erk10-fifteen-split-fixed-q-spectrum/RECIPROCAL.md)
on actual rational solutions; they are kept as guards in the
construction. Let \(\Theta=\xi\widehat A\) where \(\xi\ne0\).
For a polynomial \(F\) set
\[
 \nu_F(Y)=I_Z\!\left[B(Z)F(Z)\frac{Q_4(Z)-Q_4(Y)}{Z-Y}\right].
\]
The full \(\mu\) is the same divided difference of \(D_7\) against \(B\).
One has \(\mu\equiv\nu_T\bmod Q_4\). Also
\[
 \mu V-T\nu_V\equiv \xi Y\widehat A \pmod{Q_4}.
\]
Indeed the left side is congruent to
\[
 I_Z\!\left[B(Z)Q_4(Z)
       \frac{T(Z)V(Y)-V(Z)T(Y)}{Z-Y}\right].
\]
This polynomial has degree at most two in \(Y\), has zero constant
by \(I(B Q_4 V_2)=0\), and at the three tail roots it takes the values
\(\mu_z V(z)\). Thus it is the displayed polynomial
\(\xi Y\widehat A\).

The terminal moments have the exact values
\[
 I(BV)=\frac{D(c)+1}{840},\quad
 I(Y^j B V)=\frac{c^j}{840}\quad (j=1,2,3).
\]
In fact these four moments alone give
\[
 \operatorname{rem}_{Q_4}\!\left(Y(Y-c)\nu_V\right)
       =\chi N_0,\qquad \chi=\frac{c\tau D(c)}{840}.
\]
For instance, write \(Q_4(Y)=\sum_{i=0}^4q_iY^i\), \(q_4=1\).
The divided-difference shift identity gives
\(\operatorname{rem}_{Q_4}(Y\nu_F)=\nu_{ZF}-I(BFQ_4)\).
Apply it twice to \(Y(Y-c)\nu_V\).
The quadratic and cubic coefficients vanish by the terminal moments.
The scaled constant coefficient is \(cD(c)q_0\) and the scaled
linear coefficient is \(-Q_4(c)-D(c)q_0\).
Now \(q_0=p\tau\) and \(Q_4(c)=\tau D(c)(c^2-cs+p)\).
Multiplying by \(Y-R\) preserves the ordinary remainder without
another reduction because the result has degree at most two.

At the four head roots, the actual head ratios are
\(Y(Y-c)(Y-R)\mu+\widehat A N_0=0\). With the preceding
identities and the tail direction, the full singleton remainder
is therefore the explicit polynomial
\[
 Z(Y)=\operatorname{rem}_{D_7}\frac{Y\widehat A^2}{\mu}
   =\frac{\widehat A V+\chi T(Y)(Y-R)}{\xi},\qquad \deg Z\le4.
\]
At the three tail roots this holds directly by \(\Theta=\xi\widehat A\);
at the four other roots use the head ratio and the \(Q_4\) remainder.
This replaces the evaluated 7-by-6 reciprocal rank test by an identity.

The *remaining* true moment, with the host \(R\) retained, is also
automatic. Put \(n_R=(1-R)V(R)\), \(C_A=N(0)/p\), so
\(\widehat A=C_A A\), and choose \(\sigma=-\xi C_A/n_R\).
At a singleton \(z\in D_7^{-1}(0)\), the cardinal relation gives
\[
 (z-c)\eta_z u_z=\frac{\xi}{n_R C_A}
           \frac{Z(z)}{(z-R)D_7'(z)}.
\]
For \(j=0,1,2\), partial fractions on \(D_7\) for
\(Y^jZ(Y)/D_7(Y)\) show that summing this expression times \(z^j\)
gives \(-\xi R^j Z(R)/(n_R C_A D_7(R))\).
Since \(\xi Z(R)=\widehat A(R)V(R)\), this is exactly the negative
of \((R-c)R^j u_R\) with \(\eta_R=1\).
Both physical \(c\)-rows vanish in these three moments. This proves
all three off-pair nonlinear pairings, not just the two old
host-killing tests. The standard pair solve still needs its
nonzero guards to pay \(\sum \eta_z u_z=0\).
The six \(\boldsymbol w\boldsymbol\eta\)-moments then follow from
\(w_z\eta_z=Q_2(z)u_z\) and the nine-site cofactor degree budget.
No new literal chronology or nonsingularity claim is inferred
where a reconstruction guard fails.

## Exact cuts and replay

For \(c,g,R=(1/3,2/5,3/5)\), the compact cubic is also projectively
rootless, modulo \(37\). Its unscaled reduction is
\(22+18\tau+27\tau^2+19\tau^3\), and all requisite reconstruction
denominators and the non-origin cofactor are units in this residue
class. Thus the entire paid rational class
\((c,g,R)\equiv(25,30,8)\bmod37\) is excluded, without requiring
\(\tau\) integral at \(37\) or assuming a head-pivot unit.

The bounded exact anchor sieve uses homogeneous \(\tau\) residues
and the actual necessary inner and head discriminants.
If the two-row determinant is zero, both Cramer numerators of
any actual solution are zero and its homogeneous head test still
allows that branch. Guard failures modulo a prime and every
origin reduction are retained, not rejected. Among the 16,002,756
distinct ordered \(c,g,R\) triples of reduced numerator size and
positive denominator at most 14, the sieve leaves 472.
All remaining triples fail a literal \(h,f\) pivot or outer
distinctness over \(\mathbb Q\). The anchor range is bounded;
no restriction on \(\tau\) height was used.

    S=../erk10-fifteen-split-fixed-q-spectrum
    python3 -B moment-remainder.py "$S" | diff -u remainder-exact.txt -
    python3 -B compact.py "$S" | diff -u slice-comparison.txt -
    g++ -O3 -std=c++17 modular-search.cpp -o /tmp/rk-tau-modular
    /tmp/rk-tau-modular 14 >/tmp/rk-tau-survivors.txt 2>/tmp/rk-tau-modular.txt
    cmp bounded-survivors.txt /tmp/rk-tau-survivors.txt
    diff -u bounded-modular.txt /tmp/rk-tau-modular.txt
    python3 -B actual.py "$S" /tmp/rk-tau-survivors.txt /tmp/rk-tau-rational.json | diff -u bounded-exact.txt -

The portable Lean scalar module checks the four terminal moments
and the three projective cubic receipts on all four target releases.
The polynomial remainder, split and stage arguments above are
mathematical and exact-replay claims, not a native full chart theorem.
