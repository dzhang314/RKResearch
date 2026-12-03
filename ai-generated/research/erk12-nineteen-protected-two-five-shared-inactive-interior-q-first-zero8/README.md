# The inactive interior-root q-first chart cannot have its fourth dirty clock at zero

**Result.** Retain the real strict nineteen-stage ordinary rooted
ERK12 protected flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
Take the two-layer lower core and an original affine marker
\(Q\) with a shared **nonzero** fixed root \(\kappa\) of
\(F=XD_5\), inactive in the sense \(w^\kappa\in U^\kappa\).
In q-first, the actual physical-eight fourth \(Ad\)-dirty
clock cannot be zero. The case is independent of whether
a later original clean observer has clock \(\kappa\).
Active shared roots and other width-nineteen flags are
not excluded.

The actual \(K=0\) local feature carrier and inactivity
give the same singleton ingress as in the
[three-layer fixed-root census](../erk12-nineteen-protected-two-five-shared-inactive-fixed-three-layer/README.md#1-replace-the-singleton-ingress-not-the-marker-equation):
each dirty indicator is a literal singleton, the
thirteen nonterminal clean clocks are distinct, and
the terminal is separate at numerical unit.
Here the indicators are the actual two-layer
\(d,Ad\)-blocks. Their required six effective labels
hold in the neutral census (\(7\)) and in the
nonneutral census (\(13-g\ge8\) by \(\deg TQ\le5\)).
Thus the genuine two-layer first-six calibration
holds, and the actual third-clean cut plus this
singleton count put all five dirty axes by physical8.
In q-first the first two nonzero cleans at 5 and 7
have normalized clocks \(2,z\), with \(t=c_3\ne0\)
and \(z\notin\{0,1,2\}\).

## 1. Transfer the two original primitive equations before the marker

Assume the physical-eight dirty clock is zero.
The original
[shared-origin zero8 proof, §2](../erk12-nineteen-protected-two-five-shared-inactive-origin-q-first-zero8/README.md#2-two-genuine-clean-roots-if-physical8-has-clock-zero)
is actually marker-independent up to its last paragraph.
For explicitness let
\[
   H=X(X-1)(X-2)(X-z),\quad B=JH,\quad B_1=J[XH],
   \quad P=3z^2-15z+20.
\]
The true \(H(\widehat C)\mathbf1\) corrected by the
physical-two \(d\)-axis is grade four and zero through
8, since the clock at 8 is zero. Its primitive
commutator is grade-six pure and vanishes through 9;
the two early genuine \(W,XW\) reads at distinct
\(2,z\) are independent. Thus the commutator is in
the actual early \(U\) and vanishes globally.
At physical10 this gives the compensated zero tap
against the corrected \(H\)-input at physical9.
It follows that both the \(H\) and \(XH\) actual
advances vanish at both clean9 and clean10.
A numerical collision with old clock 1 is allowed.

The original scalar \(S_5\) is calibrated at 5 and 7,
before the raw zero. Consequently \(W_X=5B(X)\) at the
four distinct nonzero actual clean clocks \(2,z,a,b\)
of physical \(5,7,9,10\). At \(a,b\) the true fifth
scalar comparison also gives \(B_1+(5S_5+3+z)B=0\).
By the displayed identity in the zero8 proof,
\(a,b\) are two roots of the same \(\mathcal Q\);
its quadratic leader is nonzero, since they are
distinct and \(\mathcal Q(2),\mathcal Q(z)\ne0\).
No equation thus far has used no sharing or an
inverse of the original affine marker.

## 2. Use the genuine nonzero shared-root condition

At the first two literal nonzero cleans, the
actual \(W_2,W_z\) are nonzero, so neither is at
the inactive site. In particular both \(Q(2t)\)
and \(D_5(2t)\) are nonzero.
With \(S_0=z^2P(z-2)\), the genuine affine
normalization is \(L(X)=S_0\Lambda(X)=L_0+L_1 X\),
where
\[
 L_1=8D_5(zt)-z^2P D_5(2t),\qquad
 L_0=S_0D_5(2t)-2L_1.
\]
The original slope \(L_1\ne0\). Its root
\(-L_0/L_1=\kappa/t\) is nonzero; sharing with
\(F\) forces \(D_5(-t L_0/L_1)=0\).
Use its homogeneous polynomial
\[
       G(z,t)=\sum_{j=0}^5
                   d_j(-tL_0)^j L_1^{\,5-j},
       \quad D_5(X)=\sum_{j=0}^5 d_j X^j .
\]

The actual marker on the four receipts \(W_X=5B(X)\)
implies that
\[
            S(X)=2S_0 D_5(tX)+15[B(X)/X]L(X)
\]
vanishes at \(2,z,a,b\). The displayed \(B(X)/X\)
is a polynomial. The factor \(X\) in the original
homogeneous marker is removed only at those distinct
**nonzero** actual clocks. If \(a\) or \(b\) equals
\(\kappa/t\), the marker still gives this genuine
zero without any inversion of \(L\) there.
The monic division by \((X-2)(X-z)\) is an identity
in \(z,t\), by the original two calibrated probes.
The degree-at-most-three quotient must be divisible
by \(\mathcal Q\), since \(a,b\) are its two distinct
roots. Its two pseudo-remainder coefficients
\(R_0,R_1\) necessarily vanish. Here the
pseudo-division only uses the earned nonzero
\(\mathcal Q\)-leader.

Keep both original \(R_0,R_1\) with all parameter
factors except nonzero rational content.
The exact padded \(t\)-resultants
\[
       \operatorname{Res}_t(R_0,R_1),\qquad
       \operatorname{Res}_t(R_0,G)
\]
have respective degrees \(95,450\) in \(z\).
Their gcd is, up to a rational unit,
\(z^{15}(z-2)^{10}(3z^2-15z+20)^{10}\).
None of these three factors can vanish at the
original nonzero \(z\ne2\) over the reals.
An actual common scalar \(t\) would force
both resultants zero, even if a specialized
degree dropped. This is impossible.

Run `python -B replay.py` with SymPy/python-flint.
It verifies the exact monic division, all exact
padded projections and the complete forbidden gcd,
without modular root assumptions or native Lean.
