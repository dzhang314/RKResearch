# Original real DIRK14 M6 (2,2): exact degree-six clock gates between the literal ends

**Exact scope.** Original ordinary real order-14 DIRK on 19 physical rows, full \(E_{11}\), the actual \(M_6\) double gain \(E_7\to E_8\), invariant-core dimensions \((k,z)=(2,2)\), live numerical pools of \(q,bw\), \(f_5=4\), \(F_4=U_f\), and **thirteen** actual head labels. The actual \(d,e\) share the second nonzero forward core clock \(\theta\), with four distinct \(d\)-support profiles, nonconstant local \(u\), and \(h=0\) on this block. Literal raw16 and raw15 are **both exterior to \(\theta\)**. Under these premises we give a degree-at-most-six nonzero polynomial for the actual raw6 clock, obtained from the true reads at both ends, and an exact-degree-six condition on the raw5 clock if raw6 actually returns to \(\theta\). These are necessary loci, not an exclusion of the chart or a width update.

## 1. The literal input parameters and their guards

The [first-five theorem](../dirk14-m6-two-two-live-bw-common-clock-silent-four-first-five/README.md) gives the literal clocks \((0,\sigma,\theta,\xi,\zeta)\), \(\xi=2\theta\), \(\theta\ne0,1\), and \(\zeta\notin\{0,\theta,\xi\}\). The one actual \(h\)-mask is raw2, even if \(\sigma=\xi\) or \(\sigma=\zeta\). The normalized genuine grade-five vector
\[
         L=Au/u_3
\]
has \(L_4=a_\xi=2\xi/3\) and \(L_5=a_\zeta=\zeta^3(4\theta-\zeta)/(12\theta^2(\zeta-\theta))\). The other true grade-five vector \(B_4=Ac^4-c^5/5\) has values \(B_\theta^{\circ}(\xi),B_\theta^{\circ}(\zeta)\), where
\[
  B_\theta^{\circ}(X)=X^3(3X^2-15\theta X+20\theta^2)/60.
\]
This includes \(B_\theta^{\circ}(\xi)=\xi^5/120\). The \(u_3\) denominator is nonzero by the actual raw3 calibration.

At the inverse end put \(v=1-c_{17}\), \(z_1=1-c_{16}\), \(t=1-c_{15}\). By the [literal three-exterior theorem](../dirk14-m6-two-two-live-bw-common-clock-silent-four-three-exterior-tail/README.md), \(v,z_1,t\) are distinct nonzero true heads, none equal \(1-\theta\), and the actual zero diagonal at the third is already accounted for. Precisely
\[
 t=-\frac{vz_1(v+z_1)}{v^2+z_1^2-4vz_1},\qquad
 \phi(Y)=\int_0^Y y(y-v)(y-z_1)\,dy.
\]
The bracket in the denominator and all three values of \(\phi\) are nonzero. The unique degree-at-most-two polynomial \(\widehat P\) with
\[
       \widehat P(1-Y)=D(1-Y)/\phi(Y) \quad(Y=v,z_1,t)
\]
is a nonzero scalar multiple of the *actual* grade-six origin polynomial \(P\). This includes a genuinely headed numeric \(c=0\) in the inverse bank if present, with the actual value already paid there. We write \(W(X)=-D(X)/P(X)\). Replacing \(P\) by \(\widehat P\) scales the ensuing numerator gates by one common nonzero scalar; in particular no \(\sigma\) or head normalization is an additional parameter. Here \(D=L_7'/56\) is the fixed degree-six shifted-Legendre derivative, with six distinct proper roots.

The [sharp actual profile](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md) gives \(\gcd(D,P)=1\) and \(D\ne0\) on all actual heads. At any nonzero unmasked **preterminal** physical row with numeric clock \(x\), the actual terminal equality implies \(D(x)+w_iP(x)=0\). In this chart such a row must be headed: otherwise \(D(x)=0\), hence the label has no head at all and its local unit is independent of the radical, as seen on this unmasked raw. That would be a proper formal-clean label in the thirteen-head case, impossible; at numeric \(x=1\) the assertion follows directly from \(D(1)=1\). Thus the physical value is \(w_i=W(x)\) and both denominators are nonzero. On the \(\theta\) block the actual head is \(W(\theta)+\beta u_i\), with \(D(\theta)P(\theta)\ne0\) by the same first-five theorem. In particular the four distinct \(d\)-support raws are the *entire* \(\theta\) block: its local actual \(V=\operatorname{Ann}U_r\) has trace spanned by \(1,u\) of dimension two, and both reverse axes are supported there. No additional raw with that clock may be counted as an exterior donor.

Use the genuine \(F_5=U_f+w\mathcal P_1\). Let \(\ell,m\) be the affine head factors of \(L,B_4\), so their four values are exactly
\[
 \ell(\xi)=a_\xi/W(\xi),\qquad \ell(\zeta)=a_\zeta/W(\zeta),\qquad
 m(\xi)=B_\theta^{\circ}(\xi)/W(\xi),\qquad
 m(\zeta)=B_\theta^{\circ}(\zeta)/W(\zeta).
\]
No division by \(a_\zeta\) is needed (its possible zero at \(4\theta\) remains). The two basis profiles are independent; for example the determinant in the measured \(a,B_\theta^\circ\) columns is \(\theta\zeta^3(\zeta-2\theta)^3/[15(\zeta-\theta)]\), by substituting the paid first two values. We do not require an affine factor to have nonzero slope.

## 2. A single exact polynomial for either actual sixth-row type

No exterior raw6 can have numeric clock \(0\). Its literal raw2 tap is zero from \(Ah=0\), and its lower scalar moments \(Ac^j=c^{j+1}/(j+1)\) for \(j=1,2,3\) are exact there because the true lower defects are supported in \(U_f\). The three nonzero earlier donor labels \(\theta,\xi,\zeta\) are distinct, so at clock zero these moments kill all three actual donor coefficients. Its actual \(L,B_4\) therefore vanish, and \(w_6=0\) because the two affine factors span \(\mathcal P_1\). The local numerical \(V\) is the full raw space at zero, so this raw cannot have the identical \((1,h,u,w)\) profile of the literal origin. At a proposed repeat of \(\xi\) or \(\zeta\), the same three scalar moments instead determine their three aggregate taps by the same three distinct labels. The true raw2 tap is still zero, and the unique prior \(\theta\) donor is raw3. Thus \(L,B_4\) and hence \(w\) agree at the two repeated raws, as do their other local coordinates. This violates the exterior full local trace at that clock. These arguments allow the independent zero tap to raw2 even if the numeric \(\sigma\) coincides.

For a variable \(X\), use the actual prefix quartic \(p_X(x)=x(x-\xi)(x-\zeta)(x-X)\) and define
\[
 \psi(X)=p_X(\theta)=\theta(\theta-\xi)(\theta-\zeta)(\theta-X),\qquad
 T(X)=\int_0^X p_X(x)\,dx
     =-X^3[3X^2-5(\xi+\zeta)X+10\xi\zeta]/60 .
\]
At any of literal raw4, raw5, or an exterior raw6, set \(X\) to its actual clock. The quartic input is supported only on raw3 on the visible causal prefix after cutting the raw2 tap. This remains exact if \(\sigma\) numerically equals a retained clock, and if the quartic takes value zero at raw3. The only visible nonzero \(u\) input is \(u_3\), so \(L_i=A_{i3}\). The true scalar moments through degree three turn \(A p_X-I p_X\) into the actual error \(B_4\) at that raw, giving the literal read
\[
                  B_4(i)=L_i\psi(X)-T(X).
\]
Consequently the following polynomial is zero at all these actual exterior reads:
\[
             G(X)=D(X)\,[\,m(X)-\psi(X)\ell(X)\,]-P(X)T(X).
\]
If raw6 **returns to \(\theta\)** instead, use the true first-return fourth-power contact from the first-five theorem, \(W(\theta)m(\theta)=\theta^4(15\zeta-7\theta)/60\); it was proved by actual moment differences across the two distinct physical amplitudes, not by extrapolating scalar stage order to the returning row. Since \(\psi(\theta)=0\) and \(T(\theta)=-\theta^4(15\zeta-7\theta)/60\), this is exactly \(G(\theta)=0\).

The first two exterior equalities give literal polynomial factors \(X-\xi,X-\zeta\). We obtain the **nonzero** polynomial
\[
                    G(X)/[(X-\xi)(X-\zeta)]
\]
of degree at most six. Indeed \(\deg D=6\), \(\deg(m-\psi\ell)\le2\), \(\deg(PT)\le7\); at any fixed root \(\alpha\) of \(D\) its numerator is \(-P(\alpha)T(\alpha)\). All six roots of \(D\) are nonzero, none is a root of \(P\), and at most two can be roots of \(T\). Thus no slope/degree drop can make the polynomial identically zero. The leading degree need not be six in this part; the equation is for a finite physical clock, not a projective enumeration of parameters. Its raw6 candidates exclude \(0,\xi,\zeta\); if exterior, they also exclude the three distinct inverse exterior head clocks with \(c\ne0\). In fact at any common nonzero exterior clock the two proposed unmasked preterminal rows would equal \(W(c)\), and the full local trace would again have two identical profiles. Neither \(P\) nor \(D\) can vanish at an allowed raw6 candidate.

For an exterior candidate \(\chi\), there is an additional literal reconstruction. The raw2 tap is zero and \(A_{63}=W(\chi)\ell(\chi)\). The coefficients at \(\xi,\zeta,\chi\) are uniquely fixed by the three true scalar moments after this known \(\theta\) tap. In particular the original diagonal is
\[
  A_{66}=
  \frac{I[x(x-\xi)(x-\zeta)](\chi)-W(\chi)\ell(\chi)\theta(\theta-\xi)(\theta-\zeta)}
       {\chi(\chi-\xi)(\chi-\zeta)} .
\]
The remaining origin entry comes from the row sum. This does not choose a zero diagonal or a nonzero tap at a slope root. If raw6 is shared \(\theta\), this exterior reconstruction is not used.

## 3. If raw6 returns, the raw5 clock satisfies an exact-degree-six gate

Keep only \(\theta,v,z_1\) fixed and let \(X\) stand for the physical raw5 \(\zeta\). The tail has already fixed the projective \(P\); use \(R=P/D\) only at nonzero denominators. Put
\[
   H_\theta(X)=\theta^4(15X-7\theta)/60,
\]
and define the polynomial without division at the moving clock
\[
 \begin{split}
 N(X)={}&(X-\theta)B_\theta^{\circ}(\xi)R(\xi)D(X)
          -\theta B_\theta^{\circ}(X)P(X)\\
        &\ - (X-\xi)H_\theta(X)R(\theta)D(X).
 \end{split}
\]
The actual \(m\) is affine, with its two calibrated values \(-B_\theta^{\circ}(\xi)R(\xi),-B_\theta^{\circ}(\zeta)R(\zeta)\). Inserting these into the actual theta-return contact makes \(N(\zeta)=0\); equivalently evaluate the \(G\) of §2 at \(\theta\) and clear the earned \((\zeta-\xi)D(\zeta)/D(\theta)\). Both \(N(\theta)\) and \(N(\xi)\) vanish identically by substitution, using \(H_\theta(\theta)=B_\theta^{\circ}(\theta)\). These two numerical clocks are forbidden values of \(\zeta\). Hence
\[
                     N(X)/[(X-\theta)(X-\xi)]
\]
is the actual guard sextic in the immediate shared-return fork. Its exact leading coefficient is \(-429\,\theta^4 R(\theta)/4\ne0\), because the first two terms of \(N\) have degree at most seven and the last has degree eight. This is independent of whether \(P\) drops to degree one or zero and rules out a lost infinity fibre of this polynomial. None of the six fixed proper roots can satisfy even \(N=0\): \(N(\alpha)=-\theta B_\theta^\circ(\alpha) P(\alpha)\ne0\), since the quadratic in \(B_\theta^\circ\) has real discriminant \(-15\theta^2<0\). All moving-factor cancellations are thus at the two forbidden clocks, or are expressly retained as candidate sextic roots. This yields at most six real raw5 choices for each \((\theta,v,z_1)\) in the immediate return, not a finite census of those three remaining parameters.

## 4. Exact checks and limits

The standalone replay uses Python standard-library rational arithmetic. Both modes pin the original mathematical inputs. They compare literal small physical moment solves and raw quartic/diagonal evaluations with specialized closed formulas, reconstruct \(P\) independently from its three exact inverse readings, and check both polynomial divisions, the exact sextic leading coefficient and signed chronology controls. No numeric extrapolation, determinant at an unknown tableau modulo a prime, or native Lean check is asserted. A shared return at raw16 or raw15, a smaller head count, and other common-clock ranks are outside this theorem.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
