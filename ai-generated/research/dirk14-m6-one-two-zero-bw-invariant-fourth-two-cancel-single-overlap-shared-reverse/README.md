# Real DIRK14 M6 (1,2): two proper cancellations and the sole shared head at the actual reverse-core clock

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), original M6 gain \(E_7\to E_8\),
actual \((k,z)=(1,2)\), zero numerical \(bw\) pools, \(F_4=U_f\).
Assume \(h=\deg J_*=2\) with \(J_*=\gcd(G,S)\) having **two
proper roots**, and \(e=\deg\gcd(G,K)=1\) with its sole
shared head \(a\) equal to the actual reverse-core clock
\(\theta=a\). Both constant and affine choices of \(u=S/J_*\)
and of the true fifth multiplier are allowed. This includes
the genuinely active **\(u(a)=0\)** pole at the shared head,
and every original signed ordinary split there.
The origin-canceled case and cases with \(\theta\ne a\),
other overlaps, or different original ranks do not follow.

## 1. The actual signed hull and the paid original cut

Use the [zero ordinary-head join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
and [original Gram fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md).
The original \(q\) has a nonzero numerical pool,
the actual \(d\) is nonlocal, \(f_5=3\), and
\[
  U_r=\mathbb R\ell\text{ at }a,\quad
  M_5=dP_2,\quad M_6=U_r+dP_3,\quad M_7^0=U_r+dP_4,
  \quad F_6=U_f+wP_2,\quad F_7=U_f+wP_3 .
\]
Although \(bU_f=0\) raw by the true \(F_5\) pairing,
\(bw\) need only belong to \(U_r\) and have zero
numerical pools. We do not assert raw \(bw=0\) at \(a\).

Write the other canceled proper root as \(\rho\),
and \(f=G/J_*,u=S/J_*\), with common scaling
making \(f\) monic. Then \(f=x R_4\) with \(R_4\)
monic on the four **other** proper fixed roots,
\(\deg u\le1\), \(u\ne0\).
The actual simple signed hull is \(fK\):
after first canceling the common factor
\(\gcd(G,K)=x-a\), the only further cancellation
is at the unheaded \(\rho\).
More explicitly at roots of \(fK\) the signed
weights are
\[
  \mu_{dw}(t)=\eta/K'(t)\quad(K(t)=0),\qquad
  \mu_d(t)=-\eta\,u(t)/(fK)'(t),\quad \eta\ne0 .
\]
This follows from the Gram barycentric formulas
since \(GK/\gcd(G,K)\propto(x-\rho)fK\) and
\(S/\gcd(G,K)\propto(x-\rho)u\) with the same scale.
In particular \(f(a)\ne0,\ \mu_{dw}(a)\ne0\);
the actual identity
\(f(a)\mu_d(a)+u(a)\mu_{dw}(a)=0\)
holds even when \(u(a)=0\) and \(\mu_d(a)=0\).
At the separate canceled unheaded \(\rho\)
the numerical pool is zero, and its entire
actual \(d,\ell\) support is zero by the
full \(1,U_f\) local trace (since \(\theta=a\)).
The actual ordinary raw there is a single
clean row.

An exterior head \(t\ne a\) cannot satisfy
\(u(t)=0\). It is not a root of \(G\) by
single overlap, and otherwise \(S(t)=0\)
would put its nonterminal unit in genuine
\(U_f\) by the literal terminal identity.
Multiplying this localized unit by \(w\)
costs \(4+6=10\), contrary to the actual
nonzero local \(d(w)\) pairing. This also
handles numeric one by subtracting the
literal terminal, where \(w=0\).
Thus only the shared \(a\) can be an active
pole. At each exterior head outside \(a\)
the amplitude on its sole ordinary-zero
\(d\)-live raw is \(-f(t)/u(t)\): the
numerical trace is full, and localized
\(dU_f=0\) **raw** follows by testing its
core against \(1,w,U_f\) at true grade at
most ten. The terminal relation then
gives the stated actual head value.
At the four proper \(R_4\)-roots the
actual clean ordinary singleton is also
the only \(d\)-live raw, with nonzero pool
since \(u\) is coprime to \(f\).

The literal origin lies outside \(a\)
and is the last nonzero scalar weighted
inverse debut. Among the first five
of the six proper inverse weighted
labels at least one canceled label
occurs, and it cannot be \(\rho\):
its literal clean row has \(d=\ell=0\)
and the true marked degree-six \(p_5\)
would have a nonzero primitive there.
Thus \(a\) is among those first five,
and the literal sixth is \(\rho\).
This uses unchanged original \(b\);
its arbitrary signed raws at fixed
\(a\) introduce no other scalar label.

The protected cut proof in
[the shared reverse-pole theorem, §§1–2](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-shared/README.md)
applies up to the actual local
\(1,w\) reads, without a signed square.
For clarity, if the raw \(b\) restriction
on the \(a\) raws strictly before this
sixth inverse pivot were proportional
to the \(\ell\) restriction, its whole
actual tap to \(\rho\) would be zero by
\(N\ell\in M_7^0\) and \(d_\rho=\ell_\rho=0\).
Replacing the marked \(a\) root of
\(p_5\) by \(\rho\) then gives zero
literal advance and zero discrepancy
at \(\rho\) against a nonzero fixed
primitive, impossible.
Thus on the later-forward \(a\) subset
the actual \(p_5\) discrepancy is
\(b_L=-c\ell_L-sd_L\) with \(s\ne0\)
and \(d_L\) independent modulo \(\ell_L\).
The earlier supported covector
\(J_{\rm e}=b_a+c\ell+s d_a\)
kills localized \(U_f\) and has reads
\[
 \lambda=J_{\rm e}(1)=\beta_a+s\mu_d(a),
 \qquad \nu=J_{\rm e}(w)=s\mu_{dw}(a)\ne0 .
\]
These are all needed earlier reads:
the local annihilator of \(U_f\)
is the span of \(b_a,d_a,\ell\)
(their independent reads on \(1,w\)
and the one true codimension).
An earlier functional extended by
zero must be a multiple of \(J_{\rm e}\)
modulo a possible earlier-supported
\(\ell\), which kills \(1,w\).
At this true weighted cut the useful
identity is
\[
                f(a)\lambda+u(a)\nu=\beta_a f(a)\ne0 .
\]
In particular we do not divide by
\(u(a)\) or by the \(d\) pool at \(a\).

## 2. An exact origin factor pays the same fixed quartic even at u(a)=0

Put \(P=(x-a)f/x=(x-a)R_4\), the monic
quintic on all fixed proper labels other
than \(\rho\), and use
\[
       R_6=(C-a)\bigl(f(c)+w u(c)\bigr)+g,\quad g\in U_f .
\]
This has genuine grade six: its scalar
is \(xP\) and the pure coefficient
\((x-a)u\) has degree at most two in the
actual \(wP_2\) band. This does not
assume \(wu\in F_5\).
The factor \(C-a\) erases every pole
raw, and the actual origin has \(f=w=0\).
Every other noncanceled nonterminal
block is removed by the localized
terminal identity (no division by \(u\)
required). At the unheaded \(\rho\)
retain its literal clean selector and
remove genuine \(U_f\) masks, giving
physical support only on clean \(\rho\)
and the literal terminal.
Since \(bw\) has support only at \(a\)
and \(bU_f=0\), the actual raw \(bR_6\)
equals \(b xP(c)\) even with split
ordinary weights at the pole.

The actual forward advance is zero
before \(\rho\), has scalar \(T=I[xP]\)
and pure error \(U_f+wU_3\),
\(\deg U_3\le3\), and pays
\(\delta_\rho=T(\rho)/[\rho P(\rho)]\ne0\).
The exact reverse terminal subtraction
gives a source supported only at the
original \(\rho\) and the true later-zero
comparison \(b S_1+\gamma\ell+dV_4\)
as in the pinned
[proper-pole cofactor theorem §3](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-headed/README.md),
\(S_1(x)=\rho/(1-\rho)\int_x^1(1-t)P(t)\,dt\).
On the actual later \(a\) raws
\(b_L=-c\ell_L-sd_L\) and the independent
signed direction give \(V_4(a)=sS_1(a)\).
On the actual earlier \(a\) raws
\(J_{\rm e}\) gives \(\lambda T(a)+\nu U_3(a)=0\).
Taken together, the weighted **forward**
sample at the pole is
\[
          (uT-fU_3)(a)=\frac{\beta_a f(a)}{\nu}\,T(a),
\]
valid also if \(u(a)=0\).
This is the actual weighted polynomial,
not a rational head fit at the pole.

The earlier/later hulls \(\Omega,\Xi\)
of the seven exterior heads give
\[
         (uT-fU_3)/x=\Omega A_*,\qquad V_4=\Xi B_* .
\]
The first quotient by \(x\) is **exact
polynomial division** because \(f(0)=T(0)=0\).
It has degree at most seven.
Every exterior head is nonzero and is not
a root of \(u\); the true earlier and later
raw reads therefore earn the factorizations.
Here \(K=(x-a)\Omega\Xi\) and \(fK=xP\Omega\Xi\).

At the four proper \(R_4\)-roots \(t\),
the actual clean \(T(t)\ne0\) puts the
singleton after \(\rho\), giving the
real reverse sample \(-\beta_t S_1(t)/d_t\).
With the signed value
\(d_t=-\eta u(t)/(t P'(t)\Omega(t)\Xi(t))\),
the product sample for \(A_*B_*\) is
\(\beta_t P'(t)T(t)S_1(t)/\eta\).
At \(a\), use the two actual cut samples
above, \(\nu=s\mu_{dw}(a)\),
\(\mu_{dw}(a)=\eta/(\Omega(a)\Xi(a))\)
and \(f(a)=a P'(a)\).
The product sample is **the same**
\(\beta_a P'(a)T(a)S_1(a)/\eta\).
This earns all five samples of exactly
the same fixed quartic \(\mathcal F_\rho\)
up to common nonzero scale; in particular
the extra factor \(x\) in the signed
hull has canceled by the actual origin
factor in the forward polynomial.
Thus \(3\le j=\deg\Omega\le7\) and the true
cofactor degrees are \(7-j,j-3\).

## 3. Paid tests in all four lower counts, including active pole

At \(j=3\), use the pure scalar grade-five
\(p=x(x-a)\Omega\) plus actual local
\(U_f=F_4\) masks. It erases the
entire prior pole, origin and all
earlier exterior head labels.
There is no need for an interpolation
guard at \(\rho\): it is unheaded and
hence \(\Omega(\rho)\ne0\).
Thus \(p(\rho)\ne0\) at the true
first-support clean pivot.
The genuine \(F_7\) commutator at that
row contradicts \(-\delta_\rho^2p(\rho)\ne0\).

For \(j=4,5,6\), form the actual
\(p_0\in P_6\) with values \(T/A_*\)
at the five \(P\)-roots and anchors
\(p_0(0)=p_0(\rho)=0\). Let
\(Q=(u p_0-x\Omega)/f\).
The division is **exact by \(f\)**:
the numerator vanishes at zero by
the anchor and at the other four
\(f\)-roots by their actual cofactor
samples. Its degree is at most seven,
so \(Q\in P_2\), paying the true
grade-six \(p_0(c)+w Q(c)\).
This is not division by \(u\) at any
physical clock.

At the actual earlier \(a\) block the
detector read vanishes, because
\[
 f(a)[\lambda p_0(a)+\nu Q(a)]
   =\beta_a f(a)p_0(a)-\nu a\Omega(a)=0
\]
by the paid weighted \(a\) sample and
\(p_0(a)=T(a)/A_*(a)\).
This includes \(u(a)=0\).
All earlier exterior head profiles
are matched by \(u p_0-fQ=x\Omega\);
all other earlier masks are actual
\(U_f\), and zero is anchored.
Hence the genuine \(E_7\) advance
pays \(\Omega\mid (u I p_0-f\widetilde U_3)/x\)
(the origin factor is exact again).
Its five quotient samples are
\(A_*(t)I p_0(t)/T(t)\) at \(P(t)=0\):
at the \(a\) sample use the actual
earlier \(J_{\rm e}\) with the same
weighted formula as before. Thus
the genuine degree-\((7-j)\) fit
is exactly the pinned cubic,
quadratic and affine grade-six
cofactor arithmetic. All those
counts fail, independently of
the location of a possible \(u\)
pole.

## 4. Four original high samples, never one at the active pole

For \(j=7\), the original three
independent local covectors
\(b_a,d_a,\ell\) permit \(X\)
supported entirely at \(a\) with
\(b(X)=d(X)=0,\ell(X)=1\).
This is true \(E_8=\operatorname{Ann}(dP_2)\)
by the single actual clock, even
if \(d\) has zero **pool** at \(a\).
It complements the numerical \(B_8\).
The actual \(K_A R_6\in F_8\)
has decomposition
\(p(c)+g+wQ_4+\gamma_X X\).
Genuine ordinary \(P_5\) pairing
gives scalar orthogonality: \(bU_f=0\)
raw, \(X\) has zero summed
ordinary read at its one clock,
and \(\mu_{bw}=0\) at every clock.
Its scalar is zero at the
literal origin and nonzero at
the actual first-support clean
\(\rho\), both outside \(a\).
Thus \(p=\lambda_8 H_8\ne0\)
with \(H_8=L_6+L_7\).

The seven earlier exterior heads
are all outside the support of
\(X\) and have genuine fitted
raw amplitude \(-f/u\).
Hence \(\Omega\mid (u p-f Q_4)/x\),
where the factor \(x\) is exact
by \(f(0)=p(0)=0\).
The quotient has degree at most
one. At each of the four proper
\(R_4\)-roots \(t\), its genuine
sample is \(A_* p(t)/T(t)\)
from its actual cut value
\(\Omega(t)A_*=u(t)T(t)/t\).
The factors \(t,u(t),T(t)\)
are nonzero at these four true
fixed roots as paid.
We do not sample the high
pole block \(a\), where \(X\)
can live and \(u(a)\) can vanish.
The four fixed \(H_8(t)/T(t)\)
values cannot be affine, by the
[fixed four-site omission check](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-fixed/README.md)
with the omitted \(P\)-root \(a\).
This excludes \(j=7\), completing
the stated shared reverse-clock
scope with two proper cancellations.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The two modes verify six canonical mathematical
pins and rerun the exact marked primitive and
complete fixed cofactor/high omission checks
already in public sources.
No unknown real coefficient is reduced.
Python-flint is required by older arithmetic.
No compiler is invoked.
