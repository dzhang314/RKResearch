# Real DIRK14 M6 (1,2): two proper cancellations, one shared head, distinct guarded reverse clock

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), actual M6 gain \(E_7\to E_8\),
\((k,z)=(1,2)\), zero numerical \(bw\) pools and \(F_4=U_f\).
Assume \(h=\deg J_*=2\) with both canceled roots proper, and
\(e=\deg\gcd(G,K)=1\); \(J_*=\gcd(G,S)\) and \(a\) is the sole
shared head. Let \(\theta\ne a\) be the actual reverse-core clock.
**If \(\theta\) is nongrid and headed, assume its individual ordinary
raws are all zero.** Then this chart is impossible.
Numeric one can have signed nonterminal ordinary splits
and is included. The nongrid headed case with a genuinely
split \(b|_\theta\ne0\) is not claimed here; zero numerical
\(bw\) pools alone do not earn the displayed raw guard.
Origin-canceled cases, higher overlap and other ranks are separate.

## 1. Genuine anomaly and the two physical cuts

Use [the shared-reverse proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-shared-reverse/README.md)
§1 for the original bands and signed formulas
\[
 f=G/J_*=xR_4,\quad u=S/J_*,\quad
 \mu_{dw}=\eta/K'\text{ on }K,\quad
 \mu_d=-\eta u/(fK)'\text{ on }fK,\quad \eta\ne0.
\]
Scale \(f,u\) together so \(f\) is monic.
Here \(J_*\) has proper roots \(a,\rho\),
\(\rho\) unheaded, and \(R_4\) is monic
on the other four proper roots.
At any head **outside \(a\)**, \(u\ne0\):
if it vanished, the original terminal gives
the localized nonterminal unit in \(U_f=F_4\),
whose product with \(w\in F_6\) kills its
nonzero \(d(w)\) read at grade ten.
At \(a\), \(u(a)=0\) is retained.
Write \(bU_f=0\) raw (actual \(bF_5=0\))
and \(bw\in U_r=\mathbb R\ell\) at \(\theta\).
Outside \(\theta\) all ordinary raws are clean
fixed-grid singletons, and at all ordinary
clocks other than \(\theta\) the genuine \(dU_f=0\)
raw follows from the full trace and grade
\(4+6\) pairings. The same raw \(dU_f=0\)
holds on every head block outside \(\theta\).

To use the original marked \(p_5\), make the
following change **only** in the degree-six
scalar reverse tests if needed. Every such
change is by a multiple of \(\ell\) at its
one clock, so its discrepancy change is a
combination of \(\ell,N\ell\in M_7^0\).
No physical row or rooted condition changes.

* If \(\theta=0\), there are two actual
  zero raws with identical \(1,U_f,w\)
  profiles: \(U_f|_0=0\) by the original
  two-core clock theorem, and \(w|_0=0\)
  since \(a\) is the only shared head.
  The actual \(\ell\) is their difference.
  Put the tested ordinary mass on the
  **literal first** forward row, so
  zero debuts last in reverse. It is
  not assumed canceled or \(d\)-silent here.
* If \(\theta=1\), the ordinary nonterminal
  block is a multiple of \(\ell\) by multiplying
  the literal terminal relation by \(b\):
  outside the literal terminal there
  \(b+S(1)bw=0\).
  Remove only that multiple in the
  scalar tests; the actual ordinary terminal
  coefficient is unchanged.
* If \(\theta=\rho\), make the genuine
  canceled-unheaded pivot choice from the
  [class](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-class/README.md)
  or
  [nonclass](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-nonclass/README.md)
  proof. In the class trace concentrate the
  tested clean mass at the **earliest forward**
  clean member; if it were among the first five
  inverse debuts, the whole class has zero
  \(p_5\)-discrepancy read on \(d,\ell\), forcing
  the forbidden marked primitive. In the nonclass
  trace the true \(d=0\) raw there. An originally
  early inverse \(\theta\)-debut implies by \(p_5\)
  that neither of its two \(\ell\)-live ghosts
  is before the original sixth inverse debut.
  Thus both are before the clean row forward;
  removing its tested ordinary weight by a
  multiple of \(\ell\) moves their weighted
  \(\theta\)-debut strictly later than the
  original sixth. If the ordinary debut was
  already late, the same shift when both
  ghosts precede the clean row only postpones it.
  When at most one ghost precedes the clean
  row no shift is needed, and its original
  \(\theta\)-debut was not among the first five.
* Otherwise no shift is needed in this guard:
  \(\theta\) either has no nongrid ordinary
  support by hypothesis, or is unheaded and
  \(bw=0\) there, so the original terminal
  identity places \(b\) solely on the fixed
  grid. At any unheaded fixed \(\theta\)
  actual signed repeats remain part of the
  tested raw prefix.

In all cases the tested origin is last inverse.
An unheaded canceled \(\rho\) away from \(\theta\)
cannot be among the first five proper debuts:
its \(d,\ell\) are literally zero and its marked
primitive is nonzero. When \(\theta=\rho\),
the just-proved test choice also removes it
from the first five. Thus \(a\) must be among
the first five, and \(\rho\) precisely sixth
for these scalar test weights. Denote that
actual pivot raw by \(i\).
The ordinary raw of \(a\) is fixed and clean,
outside \(\theta\). Its earlier inverse
\(p_5\) equation forces \(d_{\rm clean}\ne0\)
at that raw. The distinct ordinary-zero,
\(d\)-live head of \(a\) (exactly one by full
local dimension) cannot also occur before
the sixth inverse pivot. Thus the \(a\)-head
is literally before \(i\) forward and its
clean row literally after \(i\).
For its actual amplitude \(w_a\ne0\),
\[
 \sigma_a=u(a)+f(a)/w_a
       =-f(a)d_{\rm clean}/\mu_{dw}(a)\ne0 .
\]
Indeed \(d_{\rm clean}=\mu_d(a)-\mu_{dw}(a)/w_a\)
and \(f\mu_d+u\mu_{dw}=0\).
This comparison does **not** divide by \(u(a)\).

Set \(P=(x-a)f/x\), monic on the five proper
fixed labels other than \(\rho\).
The genuine grade-six
\(R_6=(C-a)(f(c)+w u(c))+g,\quad g\in U_f\)
is zero on the entire strict forward prefix
before \(i\), as follows. The factor \(C-a\)
erases \(a\), the origin has \(f=w=0\),
and every noncanceled nonterminal block
is removed by the literal terminal identity,
without division by \(u\).
At \(\rho\) the remaining model is
\(\rho P(\rho)1\) modulo local \(U_f\).
Retain the literal clean singleton or full
clean class if available; at a chosen
second-ghost pivot erase the earlier ghost
with its true grade-four core line.
Just as in the
[disjoint weighted cut §2](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-disjoint-origin-low-cuts/README.md),
there is a genuine own-clock scalar detector
through \(i\) killing \(F_7\): the clean
functional, or the nonzero two-ghost
functional killing its localized core.
Hence the actual forward diagonal is
\(\delta_i=T(\rho)/[\rho P(\rho)]\ne0\),
\(T=I[xP]\).
The reverse cut uses **\(v'(xP)(c)\)**,
not \(v' R_6\): after the literal terminal
correction it is supported at or before \(i\)
forward on the chosen clean or ghost rows.
Its true reverse output is zero strictly
after \(i\), with comparison
\(b S_1+\gamma\ell+dV_4\) as in the
shared proof. Perturbing \(b\) to \(b'\) in
that scalar comparison changes only the
\(\ell\) coefficient. This protects the
signed nonterminal numeric-one case too.

## 2. Exact origin factor and all lower counts

The exterior heads outside \(a\) have \(u\ne0\)
and actual fitted amplitude \(-f/u\) on
their genuine \(d\)-live singleton whenever
outside \(\theta\).
At a headed \(\theta\) all nonterminal test
weights used for the reverse cut are zero
(by the stated nongrid guard or permitted
numeric-one adjustment).
Its nonterminal local \(U_f\) annihilator
is the span of \(d_\theta,\ell\), with
nonzero \(d\) pool and \(1+(u/f)w\in U_f\)
there by the terminal relation.
Thus the original
[adaptive headed cut](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-headed/README.md)
§2 applies: if later \(d\) is not
proportional modulo later \(\ell\), use
its later \(V_4=0\) read; otherwise
use the exact earlier detector \(d-c\ell\)
with ratio \(w/1=-f/u\) in its read.
This also pays every earlier core match
at that head. Literal terminal is separate.

At a proper fixed unheaded \(\theta\)
root of \(R_4\), the
[fixed clean class/nonclass proof §2](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-fixed/README.md)
pays its later reverse sample and earlier
match, using the nonzero actual \(d\) pool
and \(T(\theta)\). At the other unheaded
occurrences: numeric zero is anchored,
\(\rho\)'s earlier masks are already
accounted for, and nongrid or terminal
nonterminal unit is genuine \(U_f\).
These are all actual trace cases.

Let \(U_3\) be the genuine head error of
\(A R_6\). We have the exact factorizations
\[
     (uT-fU_3)/x=\Omega A_*,\quad V_4=\Xi B_*,
        \quad K=(x-a)\Omega\Xi .
\]
The division by \(x\) is an exact polynomial
division (both \(T(0)\) and \(f(0)\) are zero).
The physical cuts at \(i\) pay every earlier
or later exterior root; as before
\(\deg\Omega+\deg\Xi=7\).
At the four \(R_4\)-roots their genuine later
clean reverse samples and \(fK=xP\Omega\Xi\)
are exactly the ones in the shared proof.
At \(a\) the actual earlier \(w_a\) gives
\((uT-fU_3)(a)=\sigma_a T(a)\),
and the later raw \(d_{\rm clean}\) gives
\(V_4(a)=-\beta_a S_1(a)/d_{\rm clean}\).
Their product after canceling the exterior
hull and \(x\) is
\(\beta_a P'(a)T(a)S_1(a)/\eta\),
since \(\sigma_a=-f(a)d_{\rm clean}/\mu_{dw}(a)\),
\(f(a)=aP'(a)\) and
\(\mu_{dw}(a)=\eta/(\Omega(a)\Xi(a))\).
Thus \(A_*B_*\propto\mathcal F_\rho\)
is the **same fixed quartic** as before,
and \(3\le j=\deg\Omega\le7\).

At \(j=3\) use the real genuine scalar
\(p=x(x-a)\Omega\) at grade five plus
\(U_f\) corrections. It erases all
earlier exterior heads, the \(a\) block
and zero. At the actual pivot detector
\(p(\rho)\ne0\) since \(\rho\) is
unheaded, contradicting the true
commutator of grade seven there.

At \(j=4,5,6\) use the five fixed
\(T/A_*\) samples and anchors \(0,\rho\)
to form the degree-six \(p_0\), and set
\(Q=(u p_0-x\Omega)/f\).
This is an exact polynomial of degree at
most two as in the shared proof, and
does not divide by \(u\).
At the earlier actual \(a\)-head the read
\(p_0(a)+w_a Q(a)\) vanishes because
its numerator relative to \(w_a/f(a)\)
is \(\sigma_a p_0(a)-a\Omega(a)=0\)
by the true \(a\) sample.
Thus the whole earlier prefix is matched
and the true \(E_7\) advance gives the
degree-\((7-j)\) quotient with five
samples \(A_* I p_0/T\), including \(a\)
by the same true raw contact.
The pinned degree-six proved norms exclude
these counts, with no high-grade or raw
ordinary refund.

## 3. Count seven at genuine theta placements

Now \(A_*\ne0\) is constant.
For the pure \(K_8=K_A R_6\) and genuine
E8 extra vector \(X\), write its actual
scalar/head parts \(p,wQ_4\).
At any paid exterior higher read the
weighted polynomial is \(u p-fQ_4\).
If \(p(0)=0\) this has its exact factor \(x\),
so the quotient by \(\Omega\) after
division by \(x\) is affine (unless
a head factor is deliberately omitted).
Its values on all proper \(P\)-roots
where the scalar \(p\) is uncorrected
are proportional to \(p(t)/T(t)\).
At \(a\) this uses the **actual earlier**
ordinary-zero head, because \(X\) is
supported elsewhere or on its distinct
later clean raw: \(p(a)+w_a Q_4(a)=0\)
and \(u p-fQ_4=\sigma_a p\) there.
This is the needed fifth high sample
in the present **distinct** chart.

* **Headed \(\theta\), nongrid with \(b|_\theta=0\)
  or numeric one.** Take local
  \(X\in\ker d,\ell(X)=1\) on nonterminal
  raws; the nonzero \(d\) pool makes it
  possible, and single-clock support
  makes it true E8.
  In the nongrid guarded branch its
  ordinary read is zero. At numeric
  one a nonzero ordinary read is
  corrected by the fixed ordinary
  \(\chi_1\) cardinal, as in the fixed
  compensation proof. This correction
  preserves the origin and pivot, and
  is zero at all five proper \(P\) sites.
  Thus the sampled scalar is proportional
  to genuine anchored \(H_8=L_6+L_7\)
  with nonzero coefficient; \(p(0)=0\).
  Omit the potentially contaminated
  \(\theta\) factor of \(\Omega\).
  The five samples \((t-\theta)H_8(t)/T(t)\)
  then have degree at most two, excluded
  by the exact headed high determinant.
  No raw individual-zero conclusion
  is inferred at numeric one or from
  nongrid pooled zero.

* **Uncanceled proper fixed unheaded \(\theta\).**
  Take local true E8 \(X\in\ker d,\ell(X)=1\)
  (nonzero \(d\) pool), allowing
  \(b(X)\ne0\).
  The fixed correction \(\chi_\theta\)
  gives anchored \(H_8\) with
  nonzero coefficient (pivot and origin
  unaffected). All heads are outside
  \(\theta\), so the full affine cap
  holds; omit the sample at the
  correction site, leaving four
  fixed samples including \(a\).
  The fixed omission gate excludes them.

* **Other unheaded \(\theta\), nongrid or
  numeric one.** Its nonterminal unit
  lies in \(U_f\) and \(b=0\) there;
  \(d|_\theta=\alpha\ell\) may be nonzero.
  Choose \(X_0\) at \(\theta\) with
  \(\ell(X_0)=1\) and compensate it by
  three actual later clean \(P\)-root
  rows as in the
  [three-cardinal proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-offgrid/README.md).
  Every such row has
  \(d_{i_t} T(t)=-\eta A_*/P'(t)\ne0\):
  for the four \(R_4\)-roots this is
  the true signed formula with the
  factor \(t\) canceled, and at \(a\)
  it follows from
  \(d_{\rm clean}=-\sigma_a\mu_{dw}(a)/f(a)\)
  and \(\Omega(a)A_*=\sigma_a T(a)/a\).
  Thus \(X=X_0-\sum_{t\in E}\alpha L_t^E(\theta)e_{i_t}/d_{i_t}\)
  is genuinely in \(E_8=\operatorname{Ann}(dP_2)\);
  no constituent \(d\)-live coordinate
  is claimed to be individually E8.
  The ordinary correction is at those
  proper \(t\)'s, preserving the anchor
  and nonzero pivot. Divide the weighted
  polynomial by its actual \(x\) factor
  and the whole \(\Omega\).
  The affine quotient's five samples
  are in the span of \(H_8/T\) and the
  three-cardinal vector with top
  coefficients \(1,P_4+\theta,P_3+P_4\theta+\theta^2\).
  The same exact high determinant
  excludes the fit.

* **Unheaded numeric-zero \(\theta\).**
  Now zero is **uncanceled**, its \(d\)
  pool is nonzero since \(u(0)\ne0\)
  by coprimality, and the two actual
  zero raws remain. Take local E8
  \(X\) in the kernel of \(d\) with
  \(\ell(X)=1\).
  Correct the ordinary scalar by
  \(\gamma b(X)\chi_0/\beta_0\); it
  lies in \(\operatorname{span}(L_6,L_7)\),
  with nonzero coefficient pair by
  the actual clean \(\rho\) read.
  No origin anchor is imposed on
  \(p\), and do **not** divide the
  higher weighted polynomial by \(x\).
  The full \(\Omega\) still divides
  \(u p-fQ_4\), cap degree two,
  and its samples now are proportional
  to \(t\,p(t)/T(t)\) at the five
  proper \(P\)-roots.
  On them \(p\) equals its corrected
  scalar. Let \(V_i\) interpolate
  \(L_i/T\) on these five roots.
  Interpolating \(tL_i/T\) gives
  \(xV_i-[x^4]V_i\, P\).
  Its forbidden degree-four and
  degree-three determinant for
  \(i=6,7\) equals the
  [reverse-origin three-by-three determinant](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-origin/README.md):
  subtract \(P_4,P_3\) times row one
  from rows two and three and expand
  along the third column \((1,0,0)\).
  Its exact nonzero value excludes this
  unanchored two-direction fit.

* **Canceled proper \(\theta=\rho\).**
  Use the established actual
  class/ghost pivot and its later
  \(P\)-root carriers with the same
  nonzero \(d_{i_t}T(t)=-\eta A_*/P'(t)\)
  (including \(a\)'s separate actual
  clean row). The three-cardinal
  compensation and true ordinary
  \(\rho\) cardinal yield anchored
  scalar \(\lambda H_8\).
  If \(\lambda\ne0\) the exact
  compensated affine fit is impossible.
  If \(\lambda=0\), the top coefficient
  of the compensation polynomial forces
  \(\gamma\alpha=0\).
  \(\gamma=0\) would make \(K_8(i)=0\)
  since there is no scalar and the
  genuine pivot detector kills the
  lower profiles (for a dirty ghost,
  its earlier zero makes the detector
  nonzero on the actual first-support
  \(K_8(i)\)); thus \(\alpha=0\).
  The clean singleton with \(X_0\)
  on a different \(b=0\) row would
  have the same contradiction.
  This leaves the doubled clean class
  or the nonclass second ghost.
  Then \(K_9=A K_8\in F_9\) uses
  the same local E8/E9 extra axis;
  its true ordinary \(P_4\) pairing
  after the single \(\rho\) correction
  gives anchored \(L_5+L_6,L_6+L_7\).
  In both higher grades \(p(0)=0\),
  so divide \(u p-fQ\) by the exact
  \(x\) factor: the actual grade-nine
  quotient by \(\Omega\) has degree
  at most two, with five normalized
  samples of those two fixed columns
  (the a sample is separate from \(X_0\)).
  The pinned grade-nine determinant
  forces corrected scalar zero.
  As in the
  [disjoint high support theorem §4](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-disjoint-complete/README.md),
  the zero quotient from five zero samples
  gives \(u p=fQ\) and hence polynomially
  \(p=fr,Q=ur\), since \(f,u\) are coprime.
  At uncanceled blocks the original
  terminal gives only actual core
  plus literal terminal (where \(p=0\)).
  At shared \(a\), \(p(a)=0\) and
  \(f(a)\ne0\) imply \(r(a)=0\),
  even if \(u(a)=0\).
  At canceled \(\rho\) retain the
  true clean pair modulo core, or
  the local ghost line in the nonclass
  case. By seven earlier head labels
  the two active core debuts are before
  the pivot; their actual zeros eliminate
  the other core directions exactly as
  in the cited support theorem.
  Thus \(A K_8\) preserves the
  literal clean-pair contrast or the
  literal zero-weight ghost axis.
  The already proved triangular
  order-14 pooling or deletion gives
  width eighteen, contrary to the
  unconditional width-19 floor.

All cited high cases only use original
raw measurements or genuine polynomial
corrections to scalar pairings.
The excluded nongrid-headed case with
nonzero \(b|_\theta\) would need an additional
ordinary correction not present in this proof.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify nine direct source pins and
the native floor bytes, and recompute the exact
marked, fixed cofactor, four-omission, reverse-origin,
three-cardinal and grade-nine gates transitively.
The new weighted transfer is written above;
no compiler or unknown-parameter reduction is used.
