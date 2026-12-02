# Rank-two cubic after-three origin: nonplain fifth is also necessary

Retain the genuine one-old separated F8 chronology, a
separate active reverse origin **after three** nonzero
scalar receivers, zero scalar quadratic defects, all
scalar labels distinct, and all bare ratios live. Suppose
the two actual cubic columns at the first two nonzero
scalars have rank **two**. Then the actual through-four
cutoff is incompatible with plain \(P_3\) fifth by the
fourth nonzero receiver, even with signed real ratios or
exterior labels.

This extends the preceding
[rank-one dirty](../erk12-f8-separated-endpoint-cubic-dirty-after-three-veto)
and [rank-one honest](../erk12-f8-separated-endpoint-quartic-origin-moving-veto)
vetoes, not the full-\(\chi\) branch or all 20-stage
tableaux. Here rank two at the first two scalars is an
actual chronological rank, not an assumed nominal source.

## Two independent original observations at the true zero

The two real scalar cubic lines are independent.
They give actual \(R=1/\gamma\) and \(YR\), with
their true old \(d\)-correction through grade three.
By clock prefixing \(Y^2R\) is genuine through grade
four. Thus the fourth-nonzero true fifth equations
on \(P,V,K\) from the
[previous residue proof](../erk12-f8-separated-endpoint-cubic-dirty-after-three-veto)
apply with no reference to a rank-one cubic profile:
the old \(d\)-corrections are true, and the three
primitive expressions on \(0,1,t,w\) are the same.

At the earlier **actual receiving zero**, the three
nonzero donors \(1,t,w\) are all readable, but the
active zero itself is not a donor. Let \(p\) still
interpolate their actual \(R\), and put
\(E_3=(X-1)(X-t)(X-w)\), \(E=XE_3\).
The true \(R\) input on those donors and the old
origin is represented, up to the actual old Euler
\(d\)-correction, by
\[
               U'(X)=p(X)+\frac{p(0)}{tw}E_3(X).
\]
The constant term vanishes, as required at the genuine
old origin; there is no assertion that the later
separate active zero itself has \(R=0\).
For \(YR\) the pure input is \(Xp(X)\) as before.
Write \(U(0)=0\), \(P=\int_0^X Yp(Y)\,dY\).

Thus the actual quartic cutoff at the first four
chronological recipients \(1,t,w,0\) requires both
\(\widehat U=I_3[\gamma U]\) and
\(\widehat P=I_3[\gamma P]\) to be quadratic.
Subtractions are already paid \(Y,Y^2,Y^3,d\) reads,
of degree at most two. This uses the actual \(LR\)
and \(L(YR)\), not the single linear combination
available in the rank-one branch. For a genuine
quadratic reciprocal with \(p(0)\ne0\), the two exact
requirements are \(\det(\operatorname{rem}_p U,\operatorname{rem}_p E)=0\)
and \(\det(\operatorname{rem}_p P,\operatorname{rem}_p E)=0\),
since \(E\) is invertible modulo \(p\) and their degrees
before residue division are at most four.

## Complete dispatch

* For nonconstant affine \(p\) or an origin root of \(p\),
  the original fourth receiver's \(P,V,K\) obstruction in
  the previous residue proof never uses rank one or its
  particular origin reading, and applies unchanged.
* For constant \(p=1\), the cubic coefficient of the
  true interpolant \(\widehat U\) is
  \(-(1+t+w)/(12tw)\). This follows by reducing the
  pure quartic \(U\) modulo \(E\), since the actual
  predecessor ratios are one on the nonzero donors
  and the pure primitive vanishes at the true zero.
  Hence \(1+t+w=0\). The true \(P,K\) fourth reads
  then force \(x=(1+t+w)/4=0\), forbidden.
* If \(p=a(X-\mu)^2\) with \(\mu\ne0\), the true
  \(P,V,K\) equations already require \(x=\mu\) and
  \(E'(\mu)=0\), by the previous derivative calculation
  (not depending on \(F(0)\)). At such a pole \(\widehat U\)
  quadratic would force \(U'(\mu)=0\). But the original
  \(U'\) there is \(p(0)E_3(\mu)/(tw)\ne0\), using only
  the literal predecessor guards.
* For two distinct nonzero roots, put \(p=aX^2+bX+c\).
  The previous exact fourth gate forces the same
  \(S=Ttw+B(t+w)+D=0\), where
  \(T=a(b^2+bc-3ac)\), \(B=ac(3c+b)\),
  \(D=c^2(3a+2b)\). This derives from \(P,V,K\) alone
  and does not use either origin gate.
  The earlier complete argument excludes simultaneous
  \(Tt+B=Bt+D=0\) by the true \(p(1),p(t)\) guards.
  Otherwise insert \(w=-(Bt+D)/(Tt+B)\) into the
  two actual origin determinants. For \(P\) the
  numerator is \(-cS\), already paid.
  For \(U\), homogeneous elimination gives exactly
  \(6ab\,p(t)^2c^4\) in the replay normalization.
  Thus \(b=0\); the earlier genuine fourth \(x\)-formula
  has numerator proportional to \(S\) at \(b=0\),
  forcing \(x=0\). All denominators in this evaluation
  use the original guarded nodes, leading coefficient,
  or the separately earned nonzero slope \(Tt+B\).

The exact fourth obstruction is complete in this
chronology. Together the rank branches require a live
nonplain fifth direction whenever these physical
one-old/after-three assumptions hold.

## Replay

Requires Python 3, SymPy, and python-flint.

    SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
