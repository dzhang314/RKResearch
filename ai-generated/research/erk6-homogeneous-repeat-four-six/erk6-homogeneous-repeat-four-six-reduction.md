# A nonadjacent terminal repeat: copies at stages four and six

Consider a six-stage explicit Runge–Kutta tableau of scalar time-dependent homogeneous order at least six over a characteristic-zero field. In the chronology \((0,a,b,x,z,x)\), assume the five displayed distinct clocks really are distinct. This note gives a two-clock reduction of that chronology and excludes two cases: the singular clock-geometry locus and the slice \(x=1/2\). It does not decide the remaining regular two-clock locus.

The signed-pair residual puts \(r_5=0\) at the singleton \(z\). Therefore \(m_z(1-z)=b_6 A_{65}\ne0\) by the tall path. Also \(x\ne1\), since \(r_6=-b_6(1-x)\) is nonzero. No restriction on whether \(a\) or \(b\) is \(1\) is necessary.

## Reduce the clock geometry first

Let \(S=a+b,\ V=ab\), \(F(t)=t(t-x)(t^2-St+V)\), and \(I_j=\int_0^1 t^jF(t)\,dt\). The other distinct node \(z\) has nonzero mass, so quadrature gives \(I_0=m_zF(z)\ne0\) and \(I_1=z I_0\). The stage-five singleton pole with terminal clock \(x\) uses the complement \((1-xt)^2(1-St+Vt^2)\). If its quartic is \(Q\), the shared tail identity is
\[
 H\!\left(\frac{x-z}{1-z}\right)=I_0-I_1,\qquad
 H(u)=\frac{Q(u)-Q(0)}{u}.
 \tag{1}
\]
Indeed the tail at stage five is \(m_z+b_6 A_{65}u/(z-x)\), with zero at \((x-z)/(1-z)\). Its constant and linear coefficients give exactly the shared identity, and \(z\ne1\) is already paid. Thus \(60(I_1-z I_0)=0\) and \(720(1-z)^3[H((x-z)/(1-z))-I_0+I_1]=0\) form a linear system in \(S,V\).

Away from its determinant zero, \(x,z\) determine \(S,V\) and hence the ordered early clocks up to interchanging the two roots of \(t^2-St+V\). For determinant zero, both Cramer numerators must vanish. The gcd of their two resultants against the determinant in \(z\) is, up to constant,
\[
 x^4(x-1)^{15}(20x^3+40x^2-63x+18)(50x^3-45x^2+5x+3). \tag{2}
\]
Here \(x\ne0,1\). In the first and second cubic fields, respectively, the unique compatible fifth clock \(z\) is \(19/12-13x/9-5x^2/9\) or \(1+2x/3-5x^2/3\). In either field the remaining clock equation determines \(V\) linearly in \(S\).

## Reuse the same singleton pairs, but replace the adjacent tail by a bridge

The four singleton clocks are \(0,a,b,z\). In the pair formula, stage two fixes \(\mu+a\nu\), and stage three fixes \(\nu\) except at \(p=x+z-a=0\), exactly as for the adjacent terminal double. These are the same equations because the first repeated stage is later than both. If \(p=0\), the compatibility numerator \(H_0\) must vanish; the shared polynomial circuit uses \(H_0=7200p\nu\).

The rate proportional to \(t-x\) annihilates both repeated stages. The centered cube is exactly the same singleton-path test as before, even though stage five can now also receive a tap from stage four: that tap occurs only on paths killed by centering. More explicitly, its stage-three path contribution can be written with \(m_b A_{32}=W_{ab}\) after multiplying by \(m_b\). Multiplying by the pair pivot and clock denominators gives the same integral centered numerator. Thus it is necessary **without assuming any of the singleton masses is a unit or even nonzero**. The previously removed universal factors consist of actual nonzero clock differences and nonzero clocks, so its minimized numerator is also necessary here.

The double pole at \(x\) has a different transfer. A path contributing to that pole passes through both copies; between them it can go directly from stage four to six or through the single intervening stage five. Let \(Q_x\) be the quartic using the complement \((1-xt)(1-at)(1-bt)(1-zt)\), and let \(\Pi(t)=t(t-a)(t-b)(t-z)(t-x)\). Factoring the incoming stage-four response by \(1+u\), as consistency permits, gives a quadratic \(H_4\) with constant one. The pole identity reads
\[
 \frac{Q_x(u)}u
 =\Pi'(x)H_4(u)\left(
 W_{xx}+\frac{(1-z)[W_{xz}-m_z(1-z)]}{x-z}u
 \right). \tag{3}
\]
Here \(W_{xx}=b_6A_{64}\) is the unordered repeated pair, not its double. For the linear term use \(b_6A_{65}=m_z(1-z)\) and \(W_{xz}=m_z A_{54}+b_6 A_{65}\). The transfer slope is nonzero by the tall path; its constant term need not be nonzero. In particular (3) gives \(Q_x'(0)=\Pi'(x)W_{xx}\).

The bridge root supplies a small polynomial test without interpolating the pair diagonal at \(x\). Let \(q_i=[u^i]720Q_x(u)\), \(J_c=\int_0^1\Pi(t)/(t-c)\,dt\), \(j_c=60J_c\), and \(\widehat W_{xz}=p\{7200[\mu+\nu(x+z)]-[(j_x-j_z)/(x-z)]^2\}\), the polynomial pair numerator from the shared circuit. In that formula the singleton diagonal value at \(z\) is \(-J_z^2\), and the repeated diagonal value at \(x\) is \(-J_x^2+2\Pi'(x)Q_x'(0)\), since the pair matrix diagonal is \(2W_{xx}\). Multiplying the bridge coefficients in (3) by the common denominator for this evaluation yields
\[
 \begin{aligned}
 B_0&=10p\,\Pi'(z)(x-z)q_1,\\
 B_1&=(1-z)\bigl((x-z)^2\widehat W_{xz}
                +10p\,\Pi'(x)q_1-120p\,\Pi'(x)j_z(1-z)\bigr),\\
 0&=\sum_{i=0}^3 q_{i+1}(-B_0)^i B_1^{3-i}.
 \end{aligned} \tag{4}
\]
There is no division by a singleton mass in (4). At an actual \(p=0\) point its compatibility forces the multiplied coefficients to vanish as well; that pivot case is eliminated separately by the norm gcd in the scoped checks below.

## Exact checks and the remaining chart

* In either cubic field in (2), substitute its unique \(z\) and use \(V\) affine in \(S\). The quadratic norms of \(p,H_0\) have gcd \(1\); the minimized centered and bridge numerators have norm degrees \(4,17\) in \(S\) and gcd \(1\). Thus there is no singular clock-geometry candidate, including either ordering of \(a,b\).
* At \(x=1/2\) the clock determinant is \(-15(z-1)^3\), which is nonzero on this chart. Substitute the two rational clock formulas. The two pivot compatibility norms and the two necessary residual norms are coprime after removing powers of the forbidden factor \(z-1\). The minimized centered and bridge norm numerators have degrees \(16,99\). Thus this slice contains no candidate, without a nonzero early weight premise.

For generic fixed-clock reconstruction, assume the pair pivot and \(m_b,m_x\) are nonzero; \(m_z\ne0\) was automatic. The first three rows and the singleton-to-singleton taps into stage five follow from the pair weights. Recover \(A_{54}=W_{xz}/m_z-(1-z)\). The tall product then fixes \(A_{43}\), since \(A_{21},A_{32},A_{54},b_6A_{65}\) are already known and nonzero. In the five-coordinate collapse the signed-pair identity gives \(b_6\ell=\mathbf m^\mathsf T(I-C_0-A_0)\) and \(\ell\mathbf c=0\). Quadrature makes \(\mathbf m^\mathsf T A_0\mathbf c=1/6\), fixing \(A_{42}\) with its nonzero coefficient \(m_x a\); the row sum fixes \(A_{41}\). Choosing nonzero \(b_6\) then recovers the last row via \(\ell\), with \(b_4=m_x-b_6\). This is reconstruction up to the equal-clock similarity, not certification that these candidates satisfy all scalar jets.

The adjacent terminal case is the only other repeat ending at stage six whose first copy is after both stages that determine the same pair pivot. With the first copy at stage two or three, the same terminal pole survives, but one or both early pair equations must include an unknown tap from the repeated clock. When the later copy is at stage four or five, the final singleton clock is \(1\) and the transverse column after the repeat is nonzero. The zero-column terminal collapse used here cannot be applied there. No new result on those cases or on the regular two-clock locus is claimed.

Replay `erk6-homogeneous-repeat-four-six-reduction-check.py` (SHA-256 `38ad30f44d2e1df3d16f9d2c275691f63dc78a9f17574e50ff65c15218bdb1f2`) after the same pinned collision setup prefix as the earlier pivot extension. It reuses just the common pair/center circuit and the quadratic arithmetic, not the adjacent leading equation or any seven-checker projection loop.
