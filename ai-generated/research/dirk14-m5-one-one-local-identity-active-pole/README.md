# Real DIRK14 width 19, \(M_5\), one reverse and one forward axis: no local terminal identity at an active affine pole

**Scope.** Real ordinary width-19 order-14 \(C(2)\), literal
terminal-one and full-\(E_{11}\) \(M_5\) double-gain chart
\((e_7,\ldots,e_{11})=(14,15,17,18,19)\), with the true common
forward/adjoint strips. Take \(k=z_{\rm core}=1\), actual nonzero
local cubic \(h=\mu H\), affine \(v=wL(c)\), \(L=x-\theta\),
and a genuine active head at \(\theta\). The **polynomial terminal
identity** \(\Delta=L^2G+SP=0,\ v^2=wP(c)\), is impossible.
This includes physical overlap \(Hw\ne0\) and a genuine
\(bw\)-mismatch; it is not an unrestricted width bound.

## 1. Simple proper fixed pole and ordinary mismatch alternatives

Use the real rank and identity reductions in the
[no-active-pole packet](../dirk14-m5-one-one-local-identity-no-active-pole/README.md),
§§1–2, and the independently paid [local fourth lemma](../dirk14-m5-one-forward-local-fourth-reduction/README.md).
Here \(bH\in U_r\), \(q(H)=0\), and \(\deg P=5,\deg S=4\)
from the terminal top degree. Activity forces \(P(\theta)=0\).
If \(L^2\mid P\), then \(P/L\) is \(L\) times a cubic divisor
of \(G=xD\). The genuine grade-four contrast
\((P/L)(c)-v-(P/L)(\tau)H\) is clean-only even at the pole,
since \(v=0\) and \(P/L=0\) there. It has at most five clean
support labels and the cheap clean-class gate excludes it.
So \(P=LQ,\ \deg Q=4,\ Q(\theta)\ne0\).

The polynomial identity gives \(S(\theta)=0,\ S=L S_0\)
and \(G+S_0Q=0\), hence \(Q\mid G\).
If actual overlap occurs, the local fourth lemma forces
the pole to be the mask clock \(\tau=\theta\); if every
outside-mask head at that clock were absent, the genuine
\(Q(c)-v-Q(\tau)H\) would be a clean-only grade-four
contrast with at most four support labels and contradict
the same cheap gate. In the disjoint case every actual
pole head is outside the mask already. Thus an actual
nonterminal outside pole head always exists. Its literal
terminal equation, \(S(\theta)=0\), gives \(G(\theta)=0\).
Since \(Q(\theta)\ne0\) and \(G\) is squarefree, \(P\mid G\).
The actual grade-five
\(\Theta=P(c)-L(c)v-P(\tau)H\) is literal clean-only and
zero on the **whole** pole block. The fixed quintic divisor
test applies exactly as in the no-active-pole packet:
\(P(0)\ne0\), so \(\theta\) is proper fixed, and after
monic scaling \(P=D/[429(x-a)]\) with \(a\ne\theta\).
The literal first proper clean stage \(i_a\) has
\(A_{i_ai_a}=T(a)/(aP(a))\ne0,\ T=J[xP]\).
At \(0,a,1\) the clean ordinary masses are the positive
fixed Lobatto ones \(\beta^0\) and their clean signed
masses are zero, by the same \(\Theta c^j\), \(j=0,1,2\),
Vandermonde argument. This does not assume fixed b pools
on all other labels.

From the actual \(bw\in M_6=U_r+q\mathcal P_3\) and
\(bv\in M_4\subset U_r+q\mathcal P_1\), compare the
ordinary multipliers. If \(bw=u+qB(c)\), the polynomial
\(L B\) must equal a degree-at-most-one polynomial on all
at least six raw \(q\)-supported labels: its difference
has degree at most four and is zero by blockwise
orthogonality to \(U_r\). Hence \(B=\lambda\) is constant.
In particular \(bv\) has \(q\) multiplier \(\lambda L\).
We distinguish \(\lambda=0\) from \(\lambda\ne0\).

## 2. Actual pole trace and compensated signed weights

Let \(K_0\) be the hull of the \(m_0\) distinct off-pole
heads. They have one nonzero \(w=Q/L\) at each label.
The actual invariant space \(B_\infty=\operatorname{Ann}U_r\)
has dimension 18 and local trace \((1,H,w)\);
the mask and numerical coincident classes are not collapsed.

**Invariant ordinary head, \(\lambda=0\).** From \(bw,bH\in U_r\)
the only nonzero numerical b pools are on the eight fixed
Lobatto knots, all positive. At each fixed clock the unit
is independent of \(H,w\) by the local ordinary read;
elsewhere it is in their span by the literal terminal equation.
The H direction adds one, w adds one per active head clock,
including the pole, so \(18=8+1+(m_0+1)\), \(m_0=8\).
The \(qw\) budgets through degree seven are exactly sharp
on all nine head labels. Their pools are
\(\eta/(L K_0)'(r)\), \(\eta\ne0\): otherwise the localized
terminal equation would confine all nonzero q pools to
seven \(G\)-roots, contradicting the twelve-label moment
lower bound. The exact Cauchy numerator \(-\eta S/(G L K_0)\)
is proved just as in the short chart, now with denominator
degree 16 and true q moments through ten, so the numerator
has degree at most four. At each of the nine heads its
value is \(-\eta S\), using simple-pole cancellation at a
shared G-root and the fact its \(qw\)-pool is nonzero.
The identity simplifies the transform to
\(\eta/(Q K_0)\), hence \(q_{\rm pool}(\theta)=0\),
\(\Xi=(qw)_{\rm pool}(\theta)=\eta/K_0(\theta)\ne0\).
At each of the four \(Q\)-roots the positive literal clean
class has signed mass \(\eta/[Q'(r)K_0(r)]\).

**Genuine ordinary mismatch, \(\lambda\ne0\).** Every
off-pole nonhead class is \(q\)-silent: pairing
\(bw=u+\lambda q\) on its separate local indicator gives
zero. The mask is also signed silent. Thus all off-pole
q pools equal the actual head class sums. Moreover
\(q_{\rm pool}(\theta)=0\), because \(q(Q(c))=q(v)=0\)
by true grades, the off-pole head \(v\) values are
exactly \(Q\), and \(Q(\theta)\ne0\), \(v(\theta)=0\).
It follows the full \(q\) transform is \(D_*(x)/K_0(x)\)
with \(\deg D_*\le m_0-12\), by the true numerical
moments through ten. Necessarily \(m_0\ge12\).

At an off-pole head its ordinary mass is
\(\lambda L(r)q_{\rm pool}(r)/Q(r)\).
Compare the full ordinary numerical deviation from
Lobatto with the residues of
\[
                       \frac{\lambda L D_*}{Q K_0}.
\]
They agree at off-pole heads, including a head sharing
\(0,a,1\) since the competing true clean class mass there
is already \(\beta_r^0\). Off grid there is no ordinary
nonhead pool: the terminal forces every nonterminal
clock with \(w=H=0\) to lie on the grid, and any mask
ordinarily cancels. These rational residues have zero
moments through 13 since the denominator degree is
\(m_0+4\) and the numerator degree at most \(m_0-11\).
Their difference from the actual deviation is confined to
the four \(Q\)-roots and \(\theta\); ordinary order and
Vandermonde force equality. In particular the actual
ordinary pool at the pole equals the strictly positive
fixed value \(\beta_\theta^0\), as the rational function
is regular there. This argument does not assume it beforehand.

The local ordinary pairing at the pole sees \(1\) with
this positive value and annihilates \(H,w\): the latter
uses \((bw)_{\rm pool}=\lambda q_{\rm pool}=0\) at that clock.
So the unit there contributes one rank beyond the head
and mask. There are also actual scalar unit directions
at \(0,a,1\) from literal cleans. Together with one
mask (\(H,w\) independent whenever both are present)
and \(m_0+1\) head directions, dimension 18 forces
\(m_0\le12\). Thus \(m_0=12,\ D_*=\kappa\ne0\);
every off-pole head is signed live, and no actual
literal clean class at any \(Q\)-root fits this count.
The ordinary deviation there is therefore
\[
             -\beta_r^0=\lambda\kappa L(r)/
                                [Q'(r)K_0(r)]\quad(Q(r)=0).
\]
Finally \(q(w)=0\), and the polynomial quotient in
\(Q=L R+Q(\theta)\) has degree three and zero q read.
Consequently
\[
        \Xi=(qw)_{\rm pool}(\theta)
                =Q(\theta)\,\frac{\kappa}{K_0(\theta)}\ne0 .
\]
The extra factor \(Q(\theta)\) here, compared to the
invariant case, will be paid by the reverse compensator.

## 3. Actual two/three pole pivots and chronological early trace

At this point both branches have ordinary pole pool
\(\beta_\theta^0>0\), \(q_{\rm pool}(\theta)=0\), and
\(\Xi\ne0\). If the mask does not overlap, use the
two first distinct unmasked physical amplitudes at
the pole (and any literal separate mask).
If \(Hw\ne0\), \(w\) varies on the mask by its local
orthogonality. Outside it \(w\) must also vary:
if constant nonzero there, the zero \(bw\)-pool at
the pole and the separate zero \(bH w\)-read would
force the outside ordinary unit sum zero, contrary
to \(\beta_\theta^0\); all-zero outside has already
been excluded. Then the pole trace \((1,H,w)\) has
the same three actual chronological pivots as in
the [overlap trace](../dirk14-m5-overlap-eight-head-causal-trace/README.md),
§§2–3. The relevant two/three pivot projection depends
only on these local rank and moment statements, not on
the old total width or on \(\lambda=0\).
Off pole use ordinary first-forward class reps.
Every deleted trace column attaches only to same-or-later
pivots in reverse. Thus \(\pi N E\) is genuinely causal,
\(\ker\pi=U_r\), and a same-clock lower triangular
coordinate change preserves \(I-E\pi\).

We now establish which side of \(i_a\) the physical pivots
must occupy. Some unmasked pole row precedes \(i_a\):
otherwise \(C R_0\), \(R_0=Q(c)-v-Q(\tau)H\in E_4\),
has strict prefix zero and its nonzero \(aQ(a)\) would
force a zero literal diagonal from its pure \(F_7\)
commutator at \(i_a\). On earlier unmasked pole rows the
true \(A(C\Theta)\in E_7\) is zero and reads
\(T(\theta)+wU_4(\theta)\). Since \(T(\theta)\ne0\)
by the fixed guards, all earlier unmasked pole amplitudes
equal one nonzero \(w_e\). If overlap occurs, two distinct
earlier mask amplitudes would likewise force
\(U_4(\theta)=0\) (their mask term is constant); impossible.
Hence the first varying pivot \(\ell\), on either physical
side if overlapping, occurs strictly after \(i_a\).
The normalization places the ordinary pole coordinate
at \(\ell\), with real mass \(\beta_\theta^0\) and
actual signed value \(-\Xi/w_e\) by the two local moments.
Any separate mask is silent and the pole head is signed
live and ordinary silent. No raw amplitudes were moved.

## 4. Same two-cut quartic for either ordinary-multiplier branch

Split \(K_0=\Omega\Lambda\) at the first clean \(i_a\)
according to the physical first off-pole head reps, and
let \(j=\deg\Omega\). Let \(S_{\rm int}=J_1[(1-x)P]\).
The genuine \(F_7,F_8\) errors of \(A(C\Theta)\) and
its normalized pure commutator yield
\[
 L T+Q U_4=\Omega A_*,\qquad
 L H_8+Q U_5=\Omega C_*,\quad
              \deg A_*\le8-j,\quad \deg C_*\le9-j.
\]
The normalization is paid by their actual earlier prefix
zeros and the nonzero diagonal-square scalar leak at \(i_a\).
At the first earlier **outside** pole row \(e\), actual
unmultiplied values give \(U_4(\theta)=-T(\theta)/w_e\)
and \(U_5(\theta)=-H_8(\theta)/w_e\).
Hence at all five \(P\)-roots
\(C_*(r)T(r)=A_*(r)H_8(r)\), without division by \(L\)
there. The \(Q\)-root values of \(L T\) are nonzero,
so \(j\le8\).

The true grade-six input \(b(1-c)\Theta\), as in the
no-active-pole proof, pays the projected reflected
primitive with error \(W R_4\), \(\deg R_4\le4\).
The insertion correction lies in \(M_6\), and the
true terminal zero comes from \(Ae_s=0\).
Only the actual \(a\)-column survives after the
origin column (the literal first forward row) is removed;
the pole input is zero. Thus the left side vanishes on
all late heads, any present \(Q\)-root clean, and the
later **ordinary pole** coordinate at \(\ell\).
There
\[
                  R_4(\theta)=\beta_\theta^0
                                  S_{\rm int}(\theta)w_e/\Xi .
\]

For \(\lambda=0\), \(m_0=8\), use \(R_*=R_4\) and
\(\zeta=\eta\). Each late head is ordinary silent, so
\(R_*=\Lambda B_*,\ \deg B_*\le j-4\).
At four literal \(Q\)-root cleans, later than \(i_a\),
their true reverse zeros and actual q values give
\(R_*(r)=-\beta_r^0 S_{\rm int}(r)Q'(r)K_0(r)/\zeta\).
At the pole \(R_*(\theta)=\beta_\theta^0
S_{\rm int}(\theta)w_e K_0(\theta)/\zeta\).

For \(\lambda\ne0\), \(m_0=12\), use instead
\[
                   R_*=\lambda L S_{\rm int}+Q R_4,\qquad
                   \zeta=\kappa .
\]
Its degree is at most eight; it vanishes on all late
heads by their true ordinary-to-signed ratio \(\lambda L/Q\).
Hence again \(R_*=\Lambda B_*,\ \deg B_*\le j-4\).
The ordinary deviation identity at the **missing**
\(Q\)-root cleans gives exactly the same four samples
\(-\beta_r^0 S_{\rm int}(r)Q'(r)K_0(r)/\zeta\).
At the pole the term \(\lambda L\) vanishes, so
\(R_*(\theta)=Q(\theta)R_4(\theta)\);
the actual \(\Xi=\kappa Q(\theta)/K_0(\theta)\)
gives exactly the same late-pole value as above.
No value at an absent raw clean was inferred by causality.

Thus \(j\ge4\) from the nonzero fixed samples, and
multiplying by the corresponding earlier forward samples
gives identically
\[
          \zeta A_* B_*=F_a,\qquad
          F_a(r)=-\beta_r^0 P'(r)S_{\rm int}(r)T(r)
                             \quad(P(r)=0).
\]
At the pole this uses \(P'(\theta)=Q(\theta)\)
and the exact cancellation of \(w_e\) between forward
and reverse sides. The product degree is at most four.

The fixed five-point rank with \(\deg A_*\le1\),
\(\deg C_*\le2\) excludes \(j=7,8\). For \(j=6\) the
same degree-\((2,2,3)\) fixed quadratic-factor obstruction
applies. For \(j=4,5\), the extra actual test of the
[active-pole fixed proof](../dirk14-m5-disjoint-simple-active-identity/README.md),
§3, is fully paid here: for any \(R\in\mathcal P_5\),
\(R(0)=R(\theta)=0\), and affine \(J_0\) with
\(R(\xi)=J_0(\xi)Q(\xi)\) on earlier off-pole heads,
the actual \(R(c)-J_0(c)v-R(\tau)H\) is zero in the
whole strict prefix of \(i_a\), including all masked and
outside pole rows. The actual diagonal and pure \(F_7\)
then force \(R(a)=JR(a)=J[xR](a)=0\).
These are the exact physical hypotheses of its real
Gram and fixed linear quotient obstruction, with the
same \(F_a\); both close. Thus every remaining active
terminal identity is excluded.

~~~sh
bash replay.sh
lean -j1 OneOneActive.lean
sha256sum -c SHA256SUMS
~~~

The replay independently reruns the fixed ordered-pole
arithmetic, whose operands are unchanged by the
different reflective degree and head counts. The
module checks the cleared late-pole compensation
and both degree-budget equalities. Actual rooted
grade and chronology are mathematical.

