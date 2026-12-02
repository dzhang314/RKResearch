# Rank-one cubic ingress and singular third receiver in the separated F8 chart

This addresses a case left out of the
[rank-two plain-fifth veto](../erk12-f8-separated-endpoint-cubic-origin-plain-fifth-veto).
Retain the same separated F8 topology with one genuine old Euler
coordinate, a live separate reverse origin placed **after both**
initial nonzero scalar receivers, and pairwise distinct physical
scalar labels. Assume all scalar quadratic defects vanish, the two
actual cubic profiles are proportional at the first two nonzero
scalars, and the genuine degree cutoffs hold: affine cofactor
through cubic and at most quadratic through quartic. Then the
actual quartic cofactor span has dimension exactly three.

Suppose also that all length-five cofactors are in plain \(P_3\),
without the extra three-contact direction. The **simultaneous
zero** case of the true third receiver's quartic gate is impossible
by the fourth nonzero scalar. This includes signed scalar masses
and exterior labels, but not the regular third gate or a nonplain
fifth. No global ERK12 stage bound is asserted.

## Earned source frame

Let \(\mathcal L\) be the actual strict reverse operator; \(Y\)
is its clock in local units in which old Euler has clock one.
Define the following original word combinations:
\[
 d=\mathcal L Y-Y^2/2,\qquad e=\mathcal L Y^2-Y^3/3,\qquad
 f=\mathcal L d,\qquad g_4=\mathcal L Y^3-Y^4/4.
\]
Here the subscripts on physical values indicate rows, not formal
polynomial substitutions. Old Euler has \(d=-1/2\) and \(f=0\);
old origin has all these values zero. At the first two nonzero
scalars \(s,t\), the old Euler taps are \(s^2/2\) and \(b\).
The \(s\)-tap of \(t\) is \((t^2/2-b)/s\). Proportionality of
the two actual cubic columns there gives
\[
 b=\frac{t^2(3s-2t)}{2s},\qquad
 e=\frac{4s-6}{3}f+\frac23d
\]
on the genuine old and all scalar sites: the scalar cofactor
lines agreeing at \(s,t\) agree everywhere, and the actual old
Euler discrepancy is exactly the displayed \(d\)-correction.

Let \(\gamma\) be the nonzero bare scalar ratios, normalized at
\(s\), with \(\Gamma=\gamma_t/\gamma_s\). The value of the
affine cofactor \(\gamma f\) at the active zero is
\[
 \frac{t\{\Gamma t(3s-2t)-s^2\}}{4(t-s)}.
\]
It cannot be zero: the \(Y,Y^2,d\) donor matrix on old Euler
and \(s,t\) is invertible, and if \(f_0=0\) the zero row's
three right-hand sides are all zero, so its taps are zero.
In the original ungauged frame, the coefficient of old
origin is then zero by the actual row sum \(Y_0=0\).
Cancelling taps on two identical old-origin profiles would
not make a genuine incoming profile; that redundancy is
not the active-origin hypothesis used here.

The columns \(\gamma f,Y\gamma f\) are independent, tested
already at \(0,s\). For quartic rank at most two, both
\(\gamma\mathcal L f\) and \(\gamma g_4\) must lie in that
span. If \(t=3s/2\), the true \(f_t=0\) but
\((\mathcal L f)_t=-9s^3/32\), which contradicts rank two.
Otherwise the intercept inferred from the true \(s,t\)
values of \(\mathcal L f/f\) is \(-s^2/(3s-2t)\). At the
actual zero the ratio is \(-(s+t)/3\): on its donors
\(f=-tY/2+(2t-s)Y^2/(4s)\) with the exact old \(d\)
correction, so the ratio follows by applying the actual
zero row to that identity. Intercept equality forces
\(t=s/2\). The difference for the second ratio, \(g_4/f\),
between its actual value at zero and the \(s,t\) intercept
is \(-st(5s-4t)/(3(3s-2t))\), or \(-s^2/4\) at
\(t=s/2\). This is nonzero. Thus the quartic cofactor rank
is three. In particular the pure-corrected \(R,YR,Y^2R\),
where \(R=1/\gamma\) on the scalars, are actual grade-at-most-four
inputs. Their old values can be zeroed by the genuine \(d\)
correction (all these words vanish at old origin).

## Original singular third gate

Scale the scalar polynomial arithmetic so that \(s=1\);
the old Euler correction is still made at its real local
clock. Denote the third and fourth nonzero scalar labels
by \(w,x\), and their ratios by \(h=\gamma_w,\gamma_x\).
The pure primitive part of the actual third \(g_4\) gate is
\[
 G(Z)=(1+t)Z^3/3-tZ^2/2-Z^4/4 .
\]
Indeed \(Y^3=(1+t)Y^2-tY\) on the earlier scalars \(1,t,0\),
with a possible old \(d\)-correction. Subtracting those paid
lower terms gives the necessary equation
\(hG(w)=I_2[\gamma G](w)\), where \(I_2\) is interpolation
on \(0,1,t\). We do **not** divide \(G(w)\). This packet covers
\(G(w)=I_2[\gamma G](w)=0\), which forces
\[
 t=\frac{w(3w-4)}{2(2w-3)},\qquad
 \Gamma=-\frac{4(w-1)(2w-3)}{w(w-2)(3w-4)^2}.
\]
The value \(2w=3\) cannot solve the undivided first equation;
\(w=0,1,2,4/3\) gives a zero or collision among \(0,1,t,w\).
All these guards precede any division. The unrelated true
ratio \(h\) is still free and nonzero at this third gate.

## Three original fourth receiver reads and elimination

Let \(p_2,q_2\) interpolate \(R,YR\) at \(1,t,w\). The actual
inputs \(YR,Y^2R\) on all donors of the fourth read are
\(Yp_2(Y),Yq_2(Y)\) with the corresponding true Euler
\(d\)-correction. All vanish at the genuine active zero.
Write \(P=\int_0^Z Y p_2(Y)dY\), \(L=\int_0^Z Y q_2(Y)dY\),
and define the third pure probe by
\[
 K(Z)=(1+t+w)Z^4/4-(t+w+tw)Z^3/3+twZ^2/2-Z^5/5 .
\]
This last comes from \(Y^4=(1+t+w)Y^3-(t+w+tw)Y^2+twY\)
on those scalar donors, again using the true correction
at old Euler. For \(Q=P,L,K\), plain \(P_3\) therefore requires
\[
                   \gamma_x Q(x)=I_3[\gamma Q](x),
\]
with \(I_3\) on the four chronological predecessors
\(1,t,0,w\). Corrections use already paid lower-degree
cofactors, and the same source identities hold on all
the previous rows' smaller donor sets. This tests all
three pairwise crosses, including the case \(P=I_3[\gamma P]=0\)
where a two-cross projection alone loses the last equation.

Divide each cross only by the live collision factor
\(x^3(x-1)(x-t)(x-w)\). The reduced numerators for the
\((P,L),(P,K),(L,K)\) crosses have degrees \(1,2,2\) in \(x\);
the first is \(Ax+B\) and the last is
\(C_2x^2+C_1x+C_0\). The exact first resultant in \(x\)
is, up to the documented signed numerical constant,
the product of live factors and \(L_1 V_3\). Here
\[
\begin{split}
 L_1={}&h(6w^4-33w^3+58w^2-32w)+3w^2-12w+10,\\
 V_3={}&Q\{w^3(w-2)^2(3w-4)h^3
     +2w^3(w-2)(2w-3)h^2+w(4w^2-9w+4)h\}\\
     &\quad+6(w-2)(w-1)^2,\qquad Q=6w^2-21w+16 .
\end{split}
\]
The coefficient-zero boundary \(A=B=0\) leaves only
\(Z=3w^2-6w+2=0\) by its exact resultant in \(h\), after the
same original live factors. If \(A\ne0\), the \(L_1\) factor
forces \(x=w\), since \(Aw+B\) is exactly divisible by \(L_1\).
For \(V_3\), take the exact \(h\)-resultant with
\(C_2B^2-C_1AB+C_0A^2\). After the original live factors,
only \(QZ^2\) remains. At \(Q=0\), \(V_3\) is the live
\(6(w-2)(w-1)^2\), not zero.

Finally at either root of \(Z\), the \(A,B\) gcd, and
separately the \(V_3,C_2B^2-C_1AB+C_0A^2\) gcd, both
have monic form \(h-1\). With \(h=1\), the original
\((P,K)\) divided numerator has monic form \(x-w\).
This is a forbidden collision and closes **both** possible
leading-coefficient strata. These algebraic specializations
in one quadratic number field apply to both real embeddings.
The replay uses numerator identities over the rationals and
does not classify any roots by a floating point cutoff.

## Replay

Requires Python 3, SymPy, and python-flint.

    SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
