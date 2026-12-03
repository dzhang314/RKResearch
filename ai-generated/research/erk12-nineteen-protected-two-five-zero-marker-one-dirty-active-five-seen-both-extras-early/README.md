# All-five seen with both extra raw rows early cannot have first score at 14

**Result.** In the normalized real strict nineteen-stage ordinary
rooted ERK12 protected aligned full-spread two/five, zero-marker,
two-layer, rank-two \(L_3\) chart with six clean effective heads,
one dirty head, and active \(AU\) on scores, suppose all five
positive clean raw mates precede the first positive score.
Then the raw origin mate and the later dirty peer cannot
both precede that score. The prohibited first score is
literal physical 14. First scores 12 or 13 (both or one
extra later) remain separate and open here.

Use genuine rooted grade equal to size minus one, reflected
scalar \(Y\), primitive \(J\) from zero, and original rows \(b,s\).
Write \(\mathcal X\) for the five fixed reflected positive
interiors and \(T(Y)=\prod_{y\in\mathcal X}(Y-y)\).
The actual ordinary scores at these labels all have
\(b_y>0\), \(s_y\ne0\); their unweighted clean raw mates
also have nonzero \(s\).
The two additional raw rows are origin and later dirty,
with distinct reflected clocks outside \(\mathcal X\).
They have \(b=0,s\ne0\). The literal terminal has \(Y=0,s=0\).
The numerical dirty clock may be reflected zero; it is
not assumed distinct from the terminal.
The [physical q/u ingress](../erk12-nineteen-protected-two-five-zero-marker-one-dirty-active-q-u-earliest/README.md)
fixes \(q,u\) at 7 and 8 in either order.
All five first dirty representatives are therefore already
present by 8, and none of physical 11,12,13 can be a first
dirty representative.
If both extras are early, the thirteen predecessors of
the first score are exactly origin, five first dirty
representatives, five positive raw mates, and these two
extra raws. Hence 11,12,13 are all raw types with
nonzero \(s\), and first score 14 is literal.

## 1. Original interpolation and its weighted support cuts

Put \(V_y=-s_y/b_y\ne0\) at the five actual scored interiors,
and define on scalar polynomials
\[
        \ell(f)=\sum_{y\in\mathcal X}\frac{f(y)}{V_y T'(y)},
     \qquad
        \ell_\alpha(f)=
              \sum_{y\in\mathcal X}
                 \frac{f(y)}{(y-\alpha)V_y T'(y)}
                 \quad(\alpha\notin\mathcal X).
\]
For a density \(\rho\in YP_3\), the genuine original row
\(b\rho+sP\) is supported through stage 13 precisely when
\(P\in P_3\) interpolates \(\rho(y)/V_y\) at the five scores.
Indeed these are all omitted nonterminal rows, and terminal
is zero from \(\rho(0)=0,s_{19}=0\).
The interpolation condition is exactly \(\ell(\rho)=0\).
For it, the interpolating correction \(P\) is unique.
If an extra raw at \(\alpha\notin\mathcal X\) must also be
omitted, then \(P(\alpha)=0\) is equivalent to
\(\ell_\alpha(\rho)=0\) by fixed Lagrange interpolation:
\(P(\alpha)=-T(\alpha)\ell_\alpha(\rho)\).

All supported rows have the original true grade-seven weights.
Their actual advances are \(bJ\rho+sQ\), \(Q\in P_4\) by
the [weighted Fubini rule](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-weighted-cuts/README.md).
They are zero from the last retained physical row onward
by strictness. The correction \(Q\) therefore has a root
at every omitted raw read and at a last included raw
with nonzero \(s\), separately from its known \(b=0\).
In particular a last raw positive mate at \(\delta\)
earns \(J\rho(\delta)=0\) by comparing its omitted scored
partner. If an advance has a forced extra root \(\alpha\),
then \(\ell_\alpha(J\rho)=0\), since the remaining quotient
interpolates in degree at most three at five sites.
If it has roots \(\alpha,\beta\) outside \(\mathcal X\),
the additional condition is
\(\sum J\rho(y)/[(y-\alpha)(y-\beta)V_y T'(y)]=0\).
This ledger uses absolute original physical supports.

## 2. The last raw, physical 13, is a positive mate

Write its reflected clock \(\delta\in\mathcal X\).
The supported density space through 13 is
\(\ker\ell\) in \(YP_3\); by the true last-raw cut it
is contained in \(\ker J_\delta\), where \(J_\delta(\rho)=J\rho(\delta)\).
This latter functional has rank one on \(YP_3\), since
\(JY(\delta)=\delta^2/2\ne0\).
Thus \(\ell\) is a nonzero multiple of \(J_\delta\) on
that four-dimensional space.

Use the two genuine primitives
\(B_0=Y^2(Y-\delta)^2,\ B_1=YB_0\).
Their densities \(B_i'\) are in the just-proved kernel and
have \(\rho(\delta)=0\), so their initial corrections
vanish at \(\delta\). The rows are already supported
through actual physical 12. If row 12 is another positive
raw mate, its actual advance root would force \(B_0\)
to vanish at its distinct nonzero positive clock, impossible.
The remaining possibility is an extra raw at some
\(\gamma_0\notin\mathcal X\). The advance then has
correction \((Y-\delta)(Y-\gamma_0)M_i\), \(M_i\in P_2\).
At the four scores \(y\ne\delta\), the exact reads give
\(M_1(y)=yM_0(y)\), so \(M_0\) is affine.
It follows that
\[
     \ell(B_0)=\sum_{y\ne\delta}
       \frac{(y-\gamma_0)M_0(y)}
                       {(T/(Y-\delta))'(y)}=0 ,
\]
since the numerator is degree at most two on those
four sites. But \(B_0\in YP_3\) and the genuine
\(\ell\propto J_\delta\) gives a nonzero value
proportional to \(JB_0(\delta)=\delta^5/30\).
This is a contradiction.

## 3. The last raw is an extra \(\theta\), penultimate a positive mate

Let the actual last raw at physical 13 have reflected extra
clock \(\theta\notin\mathcal X\), and the previous raw
at 12 have positive mate clock \(\delta\in\mathcal X\).
On \(YP_3\), the cutoff through 13 gives
\(\ell_\theta\circ J=\gamma\ell\) for a real \(\gamma\):
the left functional vanishes on \(\ker\ell\).
This includes \(\ell=0\), in which case it is zero and
one can choose \(\gamma=0\).
The cutoff through 12 imposes \(\ell=\ell_\theta=0\),
because the extra at 13 must now be omitted.
The genuine last raw \(\delta\) root gives
\[
                             J_\delta\in\operatorname{span}(\ell,\ell_\theta)
                                        \quad\text{on }YP_3.
\]
Put \(m_j=\ell(Y^j),\ n_j=\ell_\theta(Y^j)\).
For \(j=1,2,3,4\) the first paid cut and the defining
rational weights give
\[
              n_{j+1}=(j+1)\gamma m_j,\qquad
                                  n_{j+1}=m_j+\theta n_j.       \tag{1}
\]
The second cut means \(\delta^{j+1}/(j+1)\) is a fixed
linear combination of \(m_j,n_j\) for all these \(j\).
Here \(\delta>0\), so this vector has no zero component.

If \(\theta=0\), (1) forces at most one nonzero \(m_j\)
among \(j=1,2,3,4\). The vector \(n_j=m_{j-1}\) has
support in at most two slots (including possible \(m_0\));
their union cannot cover the four nonzero components
of \(J_\delta\).
If \(\theta\ne0\), (1) gives
\(n_j=((j+1)\gamma-1)m_j/\theta\), so all four \(m_j\)
must be nonzero. For \(j=2,3,4\),
\[
                          ((j+1)\gamma-1)m_j
                                      =j\gamma\theta m_{j-1}.  \tag{2}
\]
In particular \(\gamma=0\) is impossible.
The representation of \(J_\delta\) thus reads
\(\delta^{j+1}/(j+1)=(A+Bj)m_j\) for some \(A,B\).
Canceling consecutive moments in (2) gives
\[
     \delta((j+1)\gamma-1)(A+B(j-1))
                             =(j+1)\gamma\theta(A+Bj)
                         \quad(j=2,3,4).
\]
It is a polynomial identity in \(j\) of degree at most two.
Its leading and then linear coefficients give \(B=A=0\)
because \(\gamma\ne0\) and \(\delta\ne\theta\);
contrary to the nonzero \(J_\delta\) components.
This also accounts for any zero or singular ratio
\((j+1)\gamma-1\); (2) and the earlier nonzero moment
deduction made it nonzero before canceling.

## 4. Both extras are literally physical 12 and 13

Let \(\tau,\theta\) be the two extra clocks at
physical 12,13, respectively.
Physical 11 is then the last positive raw mate at
some \(\delta\in\mathcal X\): the actual q/u ingress
places all first dirty representatives before it.
In particular \(\delta>0\) and \(\delta\notin\{\theta,\tau\}\).
Both extras are outside \(\mathcal X\) and \(\theta\ne\tau\).

The cutoff through 13 gives (1) as before.
Through physical 12, the genuine supported row is
subject to \(\ell=\ell_\theta=0\), and its advanced
correction acquires both roots \(\theta,\tau\).
Since
\[
 \frac1{Y-\theta}-\frac1{Y-\tau}
                    =\frac{\theta-\tau}{(Y-\theta)(Y-\tau)},
\]
the third condition of Section 1 then shows
\(\ell_\tau\circ J\in\operatorname{span}(\ell,\ell_\theta)\).
Writing \(n'_j=\ell_\tau(Y^j)\), there are real \(A,B\)
with
\[
                    n'_{j+1}=(j+1)(A m_j+B n_j),
                       \qquad n'_{j+1}=m_j+\tau n'_j .         \tag{3}
\]
Finally through physical 11, both extra raw roots are
required for the true initial correction.
The common support condition is
\(\ell=\ell_\theta=\ell_\tau=0\); its strict last raw
positive mate then gives
\[
                     J_\delta\in
                          \operatorname{span}(\ell,\ell_\theta,\ell_\tau).
                                                                  \tag{4}
\]
These span conclusions hold even for dependent rows,
by the annihilator of their common kernel.

If \(\theta=0\), the same sparse support conclusion as in
Section 3 holds for \(m,n\): their union among the four
components has at most three slots. Since \(\tau\ne0\),
(3) implies the support of \(n'\) is also inside that
union. This contradicts (4).

Let \(\theta\ne0,\tau=0\).
Then \(n_j=((j+1)\gamma-1)m_j/\theta\), and
\(n'_j=m_{j-1}\).
If \(\gamma=0\), equations (2) make \(m_j=0\)
for \(j=2,3,4\); the resulting \(m,n,n'\) cannot
span the nonzero third/fourth entries of \(J_\delta\).
This includes \(\ell=0\).
If \(\gamma\ne0\), after the first nonzero \(m_j\)
every later \(m_j\) is nonzero by (2).
That first nonzero index must be at most two:
otherwise \(m_2,n_2,n'_2=0\), contrary to (4).
Writing \(A m_j+B n_j=(a+bj)m_j\), the equality
\(n'_{j+1}=m_j\) in (3) now gives
\(1=(j+1)(a+bj)\) at at least three distinct \(j\)'s.
The degree-two identity is impossible at \(j=-1\).

Finally suppose both \(\theta,\tau\ne0\). Again
\(n_j=((j+1)\gamma-1)m_j/\theta\), and
(3) writes \(n'_{j+1}=(j+1)(a+bj)m_j\).
By its second relation \(n'_j\) is also componentwise a
multiple of \(m_j\). Hence (4) forces all \(m_j\ne0\).
Equation (2) yields \(\gamma\ne0\) and its nonzero
recursion factors. Comparing the two formulas for
\(n'_j\), and using (2) between \(m_j,m_{j-1}\),
gives
\[
     \theta[(j+1)(a+bj)-1]
                     =\tau(j+1-1/\gamma)[a+b(j-1)]
                           \quad(j=2,3,4).
\]
The quadratic identity forces \(b=0\), then \(a=0\)
by the leading coefficients since \(\theta\ne\tau\).
The constant term then forces \(\theta=0\), a contradiction.

The three sections exhaust the actual final two raw types.
All real nonzero factors used here are earned from the
literal positive \(\delta\) or from the stated separate
zero/exceptional cases. This is a purely written proof
using original weighted supports, not a new arithmetic
or Lean gate. It removes first score 14 only and
does not change the real interval 19–20.
