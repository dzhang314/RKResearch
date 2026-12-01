# Deficient \(E_4\) is impossible at the original active-five eight-donor cut

**Scope and result.** Exclude physical \(i=9\), \(p\ne\xi\),
original physical **5** \(s\)-active, and **deficient** first-eight \(E_4\)
in the protected real width-nineteen
[affine nonzero-origin regular quartic](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-quartic-donor-cut/README.md).
The two true stage conditions and actual raw/clock guards are in the
[finite-clock ingress](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-finite-eight-donor/README.md).
No full-\(E_4\) exclusion, \(i\ge10\) exclusion, or improvement of the
general width bound is claimed.

Use the ingress's \(t=p/2,\ P\) monic, \(Q\) the signed moment
cofactor quadratic (including leading drop), and
\(U_0=tQ(t),\ B_4=P-P(t)XQ/U_0=(X-t)C_3\).
Write \(C_3=X^3+c_2^*X^2+c_1^*X+c_0^*\), with starred coefficients
not physical clocks. The distinct chronological roots \(x,y,z\) of
\(C_3\) are the actual \(c_6,c_7,c_8\), nonzero and different from \(t,p\).
At each such root, \(g(s)=P(s)/P(t)=sQ(s)/U_0\ne0\).
The \(g(p)\ne0,\ U_0\ne0\) guards are independently earned;
\(p\) is not a root of \(B_4\).
The true \(\widehat m/g\) fit is the cubic \(\mathcal M\) with
\(\mathcal M(p)=-4t^2(1+P(t)/P(p))/3\), the reading of actual
physical 5. The signed pooled donor equations and original raw-4
correction apply unchanged when \(T(p)=0\) and physical 5 is active raw.

## 1. Fraction-free formulas from the first genuine residual

Set \(H^\#(X)=(X-p)Q(X)\). For every scalar donor label
\(s\in\{t,p,x,y\}\),
\((s-p)g(s)/s=H^\#(s)/U_0\):
the hull identity proves this for \(t,x,y\), and both sides vanish
at \(p\). Hence the original compensated \(\widehat m\) formula can
use the remainder of \(H^\#/U_0\) on the appropriate scalar donor
hull. This removes pooled-tap denominators, not any physical stage.

For the two labels \(t,p\) the remainder is \((X-p)/t\).
After division by \(g(s)=sQ(s)/U_0\), this two-label interpolation gives
\[
 K(s)=\frac{8t^2}{3}-2ts+\frac{sU_0(s-3t)}{3tQ(s)}.
\]
The first interpolation datum is \(\mathcal M(x)=K(x)\).
Adding the donor \(x\) adds to the remainder exactly
\((X-t)(X-p)(Q_2(x+t)+Q_1)/U_0\), where \(Q_j=[X^j]Q\).
Since the actual scalar combination is
\[
 S_3(s)-3tS_2(s)+2t^2S_1(s)
   =(s-p)\bigl(s^2(s-p)+g(s)t^3\bigr)/4 ,
\]
the next true value is
\[
 \mathcal M(y)=K(y)+(y-t)(y-p)
       \frac{(Q_2(x+t)+Q_1)\Psi(y)}{4U_0 Q(y)},\qquad
 \Psi(X)=\frac{XU_0(X-p)+t^3Q(X)}{X-t}.
\]
The quotient for \(\Psi\) is exact by its numerator's value at \(t\).

Write \(P_t=P(t),P_p=P(p)\), and
\(M_0(X)=-4t(1+P_t/P_p)(X-t)/3\), the line through the true data at \(t,p\).
Define
\[
\begin{aligned}
 N(X)&=P_p[(8t^3-6t^2X)Q(X)+XU_0(X-3t)]
                 +4t^2(P_p+P_t)(X-t)Q(X),\\
 W(X)&=N(X)/(X-t),\qquad W_1(X)=(W(X)-W(p))/(X-p),\\
 V(s)&=W_1(s)+2t^2U_0[p^2+p(c_2^*+s)+c_1^*+c_2^*s+s^2].
\end{aligned}
\]
Direct substitution gives \(N(t)=0\) and \(W(p)=-2tU_0 B_4(p)\).
For a root \(s\) of \(C_3\),
\(B_4(p)/(s-p)=-t\prod_{r\ne s}(p-r)\) over its other two roots.
These observations applied to \(K-M_0\) give
\[
 \frac{K(s)-M_0(s)}{(s-t)(s-p)}=\frac{V(s)}{3tP_p Q(s)}.
\]
The real fit and its scaled cubic coefficient therefore satisfy
\[
\begin{aligned}
 \mathcal M(X)&=M_0(X)+(X-t)(X-p)
         [V(x)/(3tP_p Q(x))+\mathcal M_3(X-x)],\\
 D_m&=3tP_p U_0Q(x)Q(y)(y-x),\\
 D_m\mathcal M_3&=U_0(V(y)Q(x)-V(x)Q(y))
              +3tP_p Q(x)(Q_2(x+t)+Q_1)\Psi(y)/4 .
\end{aligned}
\tag{1}
\]
In particular \(D_m\) is nonzero for every actual ordering of the roots.

At \(x\), the compensated fourth scalar moment uses the remainder
\(7t^2X-6t^3\) of \(X^3\) on \((X-t)(X-p)\). Thus substitution of
\(7t^2S_2(x)-6t^3S_1(x)\) and the true \(\mu_4=-t^3/5\) gives
\[
 q_4(x)=2t^4(3t-x)/5-x^2(x-p)^2(x+4t)/(5g(x)).
\]
The already paid \(q_4(t),q_4(p)\) then give
\[
 q_4(X)=(3X-4t)t^4/5
        -(X-t)(X-p)W_4(x)/(5Q(x)),\qquad
 W_4(X)=\frac{5t^4Q(X)+U_0X(X-p)(X+4t)}{X-t}.
\]
The last is again a polynomial quotient by its numerator's value at \(t\).

At \(z\) there are four scalar donor labels so \(H^\#/U_0\) is already
a polynomial of the right degree, without reduction.
Write \(H^\#_j=[X^j]H^\#\). The genuine row-eight residual of the ingress
is exactly
\[
 \frac{F_1}{g(z)}=
 p(t-z)+\frac{\sum_{j=0}^3 H^\#_j z^{j+1}/(j+2)}{Q(z)}
 +\frac{\sum_{j=0}^3 H^\#_j q_{j+1}(z)}{U_0}
 +\left(-\frac{t^3Q_2}{5U_0}-1\right)\mathcal M(z).
\tag{2}
\]
The script expands \(N_1=D_m U_0 Q(z)F_1/g(z)\), using (1) and (2),
with the potentially fractional \(Q(x),Q(y),Q(z),y-x,P_p\)
denominators canceled explicitly before taking a norm.

## 2. Exact polynomial norms and two independent residue checks

The ingress earns another actual row condition
\[
 F_2=-\frac{2t J[XP](\xi)}{3P_p}
     +\frac{\mathcal M_3}{U_0}
        \left(J[X^3(X-p)Q](\xi)-Q_2 J[X(X-p)P](\xi)\right).
\]
The script expands \(N_2=D_m U_0 F_2\) including the actual
raw-4 adjustment already paid in this formula.

Use \(D=(2X-1)D_4\), with \(D_4=66X^4-132X^3+84X^2-18X+1\).
The exact coefficient fields are \(\mathbb Q\) for \(\xi=1/2\)
and \(\mathbb Q[\xi]/(D_4)\) for the other four embeddings.
The latter is a field: after \(Z=2X-1\) its primitive polynomial is
\(33Z^4-30Z^2+5\), Eisenstein at 5.
For each field \(K\), the script uses the free rank-six basis
\(1,x,x^2,y,xy,x^2y\) over \(K[p,1/U_0]\), with \(C_3(x)=0\) and
\(y^2+(x+c_2^*)y+x^2+c_2^*x+c_1^*=0\), and \(z=-c_2^*-x-y\).
For \(a(x)+yb(x)\) the first norm is
\(a^2-(x+c_2^*)ab+(x^2+c_2^*x+c_1^*)b^2\);
the second is the literal three-by-three multiplication determinant
in \(1,x,x^2\). At a legal actual \(p\) the algebra specializes to
the six ordered real roots. Thus the actual \(F_1=F_2=0\)
forces both norms to vanish, without an assertion about sufficiency
of these scalar tests.

The exact Python program computes these norms represented as
\(n_1/U_0^{51}\) and \(n_2/U_0^{27}\), in **both** characteristic-zero
fields. The two numerator degrees are 391 and 239.
Let \(Q_t^\flat\) be the monic polynomial in \(p\) obtained from \(Q(t)\).
Exact multiplication-checked divisions give
\[
 N_1^*=n_1/[p^{51}(Q_t^\flat)^{36}],\qquad
 N_2^*=n_2/[p^{31}(Q_t^\flat)^{24}].
\]
Only \(p\ne0,\ U_0=tQ(t)\ne0\) are used to remove these factors
from the zero conditions. No claim about the reduced rational norm
denominator or valuations of unrelated factors is required.
The exact characteristic-zero degrees are 196 and 112 in both fields.

The replay checks that **every coefficient** reduces at 479 in
the rational power basis, then reduces at \(\xi=240\) for the midpoint
and at \(\xi=163\) for the quartic. Both complete leading degrees
are preserved, with leading residues \(467,87\) and \(8,161\),
respectively. Each pair has an independently checked Bézout identity
equal to 1. Thus both characteristic-zero Sylvester determinants
are nonzero. In the quartic case one good residue place proves the
nonzero determinant in the irreducible field and hence in every
real embedding. A simultaneous real root of \(N_1^*,N_2^*\)
is therefore impossible.

### Replay

Run the following with python-flint installed (checked with version 0.9):

    python replay.py mid
    python replay.py quartic
    python emit_lean.py > Active5DeficientEightGates.lean

The portable stock Init module checks the two residue places,
all four nonzero leading coefficients, and all 308 coefficients of each
finite Bézout identity, with the declared length bounds covering degrees
above 307. It does not formalize the characteristic-zero polynomial
expansion or the original RK deduction.
