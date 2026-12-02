# Real DIRK14 M6 (1,2): invariant fourth, constant fifth, three cancellations and at most one shared head

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
\((k,z)=(1,2)\), and all numerical \(bw\) pools zero. Assume the
invariant \(F_4=U_f\) and the true **constant-head fifth**:
\(f_5=3,\ H=w+u_H\in F_5\), with \(u_H\in U_f\).
No such \(H\in F_4\) is assumed. Let \(G=xD\) and \(S\) be the
original terminal scalar and head coefficient, \(K\) the actual
simple eight-head hull. This packet excludes
\[
                \deg J_*=3,\qquad e\le1,\qquad
                J_*=\gcd(G,S),\quad e=\deg\gcd(G,K).
\]
It does not claim this maximum cancellation is necessary.
The affine-head fifth, lower \(\deg J_*\), and \(e=2,3\)
at maximum cancellation are not excluded here. Neither
the whole M6 gain nor an unrestricted width bound follows.

## 1. A single paid square moment suffices only at this small overlap

The [escaping-fourth join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
pays \(f_5=3\), nonzero numerical \(q\) pools, and nonlocal
actual \(d\). The [original Gram and signed fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
gives the fixed eight-node ordinary Lobatto pools \(\beta\),
the eight-head hull \(K\), and actual terminal
\(e_s=G(c)+S(c)H+u,\ u\in U_f\), with \(\deg S\le3\).
It also gives \(bF_5=0\) **pointwise**, so both \(bU_f=0\)
and \(bH=0\) on the original raws. The true pure bands are
\[
 F_5=U_f+\mathbb RH,\quad F_6=U_f+HP_2(c),\quad
 F_7=U_f+HP_3(c).
\]
In particular \(H C^2\) is genuinely in \(F_6\) by its
actual band, although the elementary grade upper bound
would be seven; \(HC\) need not be in \(F_5\).
Write \(U_r=\mathbb R\ell\) on its sole raw clock \(\theta\).
The true signed bands are
\[
 M_4=dP_1,\quad M_5=dP_2,\quad M_6=U_r+dP_3,\quad
 M_7^0=U_r+dP_4 .
\]

At three cancellations \(S/J_*\) is a nonzero constant,
and after one head scaling \(W=-(G/J_*)/(S/J_*)\) is
monic quartic and nonzero at every actual head.
The signed barycentric formulas give
\[
 \mu_d(t)=M/(WK)'(t)\quad(W(t)K(t)=0),\qquad
 \mu_{dH}=W\mu_d ,
\]
with \(M\ne0\). The first formula is on the simple
hull \(WK\); it does not say \(d\) vanishes raw
on every omitted or canceled block. Here \(d=c_0q+
u_r\) and \(d\) kills localized true \(U_f\),
so \(\mu_{dH}\) has the same moments and nonzero
head support as \(\mu_{dw}\) after scaling.
At a common root of \(G,K\), the terminal relation
forces \(S=0\), so each of the \(e\) shared labels
is canceled.

The discrepancy
\[
       \xi(t)=W(t)\mu_{dH}(t)-\mu_{dH^2}(t)
\]
is supported only at these \(e\) labels. Indeed at
\(J_*(t)\ne0\), the actual localized terminal identity
gives \(W-H\) equal locally to an actual \(U_f\) vector
plus possibly the literal terminal term. Pair this
with \(dH\); the localized core product costs
\(5+4=9\) and the terminal contribution is zero.
At an unheaded label \(H\) restricts to a genuine
localized member of \(U_f=F_4\), so the same pairing
gives \(\mu_{dH^2}(t)=0\), including when \(J_*(t)=0\).
Finally \(\sum_t\xi(t)=0\): the \(H^2\) moment costs
exactly ten, while \(W\mu_{dH}\) uses only its
degree-four scalar moments (paid through six).
Support with at most one element now forces
\[
                         \mu_{dH^2}=W^2\mu_d .
\]
In particular **no** \(d(cH^2)\) or \(d(c^2H^2)\)
annihilation has been asserted on grade grounds.
With two or three shared heads one cannot make the
same single-moment inference.

## 2. Proper nonclass ingress with the degrees in this chart

We verify the payment for applying the reverse
[proper-headed ingress](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-proper-headed-ingress/README.md),
§§1–3. Its needed ordinary raw identities hold above
by \(bF_5=0\), stronger than only zero pooled \(bw\).
The local \(V=\operatorname{Ann}\ell\) trace is
\(1,H,U_f\). At an exterior canceled label with
actual clean selector \(\chi\), the true local
\(1-\chi=g+\delta H\) (or \(1-\chi=g\) if unheaded)
is tested against \(dH\) at cost at most \(5+4=9\);
the just-paid square fit gives \(\delta=1/W\) if headed.
Then \(d\chi=0\) by the two true linear moments.
This also works for a local coordinate-class
selector at \(\theta\) when one is available.
If headed and no such selector, the raw covector
\(d(H-W)\) on that block lies in \(\mathbb R\ell\):
it kills \(1,H,U_f\) by the same actual budget.
No pointwise \(dU_f=0\) is used at \(\theta\).

With these facts the ingress's original degree-six
reverse \(p_5\) test is unchanged. Its error is
in the true terminal-zero \(M_7^0\) above, with
nonzero fixed primitive at the marked weighted
debut. It can shift off-grid or opposite class
weights by a scalar multiple of \(\ell\) **in that
test only**, since \(N\ell\in M_7^0\); no physical
row is removed. Among the first five distinct
nonzero inverse ordinary weighted labels there
must be a canceled one (three of seven are canceled).
At a canceled clean row outside \(\theta\) its
actual error would be zero, impossible by the
primitive; thus \(\theta\) is the protected canceled
label. A single class clean selector is excluded by
the same primitive. A doubled clean class has full
\(d,\ell\) reads zero, cannot wholly appear before
the sixth, and if it straddles the sixth the
\(N\ell\) read at the clean sixth row makes its one
earlier tap zero, again the forbidden primitive.
If the remaining nonclass \(\theta\) were unheaded,
the actual \(d|_\theta\propto\ell\) and \(p_5\) force
its entire earlier ordinary input proportional to
\(\ell\) on that literal prefix. The same \(N\ell\)
calculation erases its complete tap to the clean
sixth row and contradicts the marked primitive.
These are precisely the original ingress
contradictions; their grades here use \(H\in F_5\)
only in the local product just paid, not a genuine
grade-four head.

Thus \(\theta\) is proper, headed and genuinely
nonclass, \(\theta\) has its unique actual ordinary
clean raw \(i_0\) strictly later forward than the
literal first proper ordinary row \(\rho\), and
\(J_*\) has the three roots \(0,\rho,\theta\).
In the nonclass block there cannot be two ordinary
live raws because both are clean (raw \(bF_5=0\));
the difference of their evaluations would be a
class annihilator in the one-dimensional line
\(\mathbb R\ell\). The true reverse \(p_5\) makes
\(\ell_{i_0}\ne0\) and gives at least one actual
later-forward \(d,\ell\)-live ordinary-zero ghost,
as in the ingress. The proper headed conclusion
already contradicts \(e=0\); we retain \(e=1\).

## 3. One exact two-cut and all exterior counts

At a block outside \(\theta\), \(V\) is full raw.
Here \(d\,U_f=0\) pointwise, because each actual
localized core multiplied by any local generator
\(1,H,U_f\) costs at most nine. Also each raw
\(d\)-live head value is \(W\), by the just-paid
local \(d(H-W)=0\). The same local dimension as
in the [former two-cut proof, §§1–2](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-shared-high-core-complete/README.md)
gives one literal \(d\)-live ordinary-zero exterior
head at each of seven exterior head labels, the
separate actual ordinary clean singleton at a
fixed label if present, and genuine local \(U_f\)
masks on any other raws. This works at a repeated
numeric endpoint as well. Both core axes are
genuine \(F_4\), so none incurs a high-mask debit.

At \(\theta\) the actual \(p_5\) discrepancy from
the rear gives the same exact earlier detector
\(J_{\rm e}\), spanning the annihilator of the
earlier restriction of \(U_f\), with reads
\(\lambda=J_{\rm e}(1),\,\nu=J_{\rm e}(H)\ne0\),
\(\Delta=\lambda W(\theta)-\nu\ne0\) and
\(\kappa=-\Delta/\nu\ne0\). Its proof only uses
the actual later \(d,\ell\)-live ghost and clean
row, and the three covectors \(d_\theta,\ell,e_{i_0}^*\)
spanning \(\operatorname{Ann}(U_f|_\theta)\), with
the same true pairings checked in §§1–2 above.

Put \(P=(x-\theta)W\). The input
\(R_6=C(C-\theta)(W(c)-H)+g\) is genuine grade six:
its scalar is \(xP\) and its pure part is in the
**actual** \(F_6=U_f+HP_2\). Compensate by local
\(U_f\) to retain only the true clean \(\rho\) and
literal terminal, using the terminal identity
outside \(J_*\), the two polynomial zeros at
\(0,\theta\), and the paid selector calculation
at \(\rho\). In particular \(AR_6\) is zero on
the actual earlier prefix, with scalar \(T=I[xP]\),
true \(F_7\) error, and
\(\delta_\rho=T(\rho)/(\rho P(\rho))\ne0\).
The same actual reverse terminal correction
to \(bR_6\) leaves only the original \(\rho\)
coordinate and pays the \(M_7^0\) error with
scalar \(bS_1\), as in the cited two-cut proof.
Hence its actual forward and reverse cuts give
\[
 T+WU_3=\Omega A_*,\qquad V_4=\Xi B_*,
 \qquad A_*B_*=\text{nonzero constant}\cdot\mathcal F_\rho
\]
on the earlier/later exterior hulls \(\Omega,\Xi\)
(degree sum seven). The four \(W\) samples and the
actual \(\theta\) read after \(\kappa\) cancellation
are unchanged. Thus \(3\le j=\deg\Omega\le7\) with
cofactor degrees \(7-j,j-3\).

* When \(j=4,5\), the grade-six \(p_0-HQ+g\)
  (quadratic \(Q\)) is still genuinely in \(E_6\)
  by its actual band. The local prefix detector
  and ordinary \(0,\rho\) anchors pay the five
  sample values \(p_0(t)=T(t)/A_*(t)\) and
  \(A_*(t) I p_0(t)/T(t)\) at the roots of \(P\)
  for the same quotient of degree \(7-j\).
  Thus the exact grade-six cubic and double
  quadratic norm gates of the cited two-cut
  proof §3 apply verbatim to these scalar fits,
  not by assuming \(H\in F_4\).

* When \(j=6,7\), the independent local covectors
  \(d_\theta,\ell,e_{i_0}^*\) again give actual
  \(X\in E_8=\operatorname{Ann}(dP_2)\) supported
  on \(\theta\) with \(bX=0,\ell(X)\ne0\).
  It complements \(B_8=P_7+U_f+HP_4\).
  The true \(K_A(R_6)\in F_8\) is zero before
  \(\rho\) and nonzero at clean \(\rho\).
  Its pure scalar component in that actual
  \(E_8\) decomposition is a nonzero multiple
  of \(H_8=L_6+L_7\) by literal origin anchor,
  raw \(bH=bU_f=bX=0\), and degree-five
  ordinary orthogonality. Thus the four
  earlier quotient reads of \(A_*(t)H_8(t)/T(t)\)
  at \(W(t)=0\), with cap \(8-j\), are exactly
  the [fixed high gates](../dirk14-m6-one-two-zero-bw-h3-saturated-complete/README.md)
  §3. There is no \(F_8\) equality or high
  square-moment assumption in this transfer.

* When \(j=3\), take the exact scalar notation
  of the [fixed high-mask determinant](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-distinct-high-core-pivot/README.md)
  §3: \(O\) is the cubic interpolating
  \(T(t)/\mathcal F_\rho(t)\) at the four
  \(W\)-roots, hence a nonzero multiple of
  \(\Omega\); \(Q(0)=q_0 L(0)\) and
  \(Q(\theta)=q_\theta L(\theta)\) encode the
  true anchor and earlier detector for \(Z=OL\).
  In this invariant fourth we **do not** use
  affine \(Q\) in a grade-five test. Choose
  \(L=q_\theta\theta+(q_0-q_\theta)x\), so
  \(q_0 L(0)=q_\theta L(\theta)\) and the
  needed \(Q\) is genuinely constant. Then
  \(p_0=OL+WQ\) has degree at most four and
  \(p_0(c)-H Q+g\) is actual \(E_5\),
  \(g\in U_f=F_4\). This compensation meets the
  complete earlier raw prefix. Its clean
  scalar value at \(\rho\) is
  \(q_0D_1+q_\theta(\theta D_0-D_1)=B\ne0\),
  where \(D_i=p_0(\rho)\) for calibrated
  \(L=x^i\) in the parent's scalar profiles.
  The parent verifies the nonzero \(B\)
  at all thirty ordered fixed assignments
  in characteristic zero. Now the actual
  commutator \(K_A=CA-AC-A^2\) is pure in
  \(F_7\) and zero at clean \(\rho\), but at this
  first support its literal value is
  \(-\delta_\rho^2 B\ne0\). Contradiction.

This completes the stipulated constant-head fifth,
three-cancellation, low-overlap invariant scope.
In particular neither the earlier true-\(F_4\)-head
packet nor the saturation theorem is invoked as a
proof of an invariant case without the new square
and true head-band payments above.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The two modes verify the six canonical pins, then
replay the fixed cubic/slope, grade-six cofactor,
and high arithmetic through the pinned parents
(python-flint required for their older arithmetic).
No Lean run, modular reduction of an unknown real
tableau, or physical array simplification is used.
