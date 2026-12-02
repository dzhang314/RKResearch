# Real DIRK14 M6 (1,2): a proper shared affine pole with a headed noncanceled reverse clock

**Exact scoped exclusion.** Original real ordinary order-14 lower
triangular RK on 19 physical stages, full \(E_{11}\), actual M6
double gain \(E_7\to E_8\), core dimensions \((k,z)=(1,2)\),
all numerical \(bw\) pools zero, and \(F_4=U_f\).
The affine fifth quotient is
\(F_5/U_f=\mathbb R[w(c-a)]\), with \(a\) a **proper** fixed
clock and the only shared head:
\[
 \deg J_*=3,\quad \gcd(G,K)=x-a,\quad J_*=\gcd(G,S).
\]
Let \(\theta\) be the true reverse-core clock. This packet
excludes the case that \(\theta\) is itself headed and
\(\theta\notin J_*^{-1}(0)\). It handles raw reverse straddling
at this \(\theta\) without a false high projection. It does
**not** deal with canceled or unheaded reverse clocks, more
shared heads, lower cancellations, or the unrestricted width.

## 1. Original pole and the two true chronologies

The [zero-bw join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
gives \(f_5=3\), some nonzero numerical \(q\) pool, and
nonlocal true \(d\). Use the
[Gram fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
for the original terminal \(e_s=G(c)+u_s+S(c)w\),
\(U_r=\mathbb R\ell\) at \(\theta\),
\(M_5=dP_2,\ M_6=U_r+dP_3,\ M_7^0=U_r+dP_4\),
and the true \(F_6=U_f+wP_2,\ F_7=U_f+wP_3\).
Let \(W=-(G/J_*)/(S/J_*)\), monic after head scaling.
The actual signed pooled identities are
\(\mu_{dw}=W\mu_d\) and \(\mu_d=M/(WK)'\) on
the simple hull \(WK\), with \(M\ne0\).
In particular the pooled mass at the **shared head \(a\)**
is **nonzero**; only the unheaded canceled labels have
zero pooled \(d\). No square fit is used at \(a\).

The true fifth pointwise \(bF_5=0\) gives \(bU_f=0\)
and \((C-a)bw=0\). Also \(bw\in U_r\) and \(\theta\ne a\),
so \(bw=0\) raw. All ordinary raws are therefore
\(U_f,w\)-clean and on the fixed Lobatto grid. The sole
ordinary raw at each fixed label outside \(\theta\)
is genuine by the local full span and positive rank-one
ordinary form there. The true \(\theta\) is either nongrid
or numeric one: a fixed \(G\)-root carrying a head would
be shared and canceled. Its nonterminal raws have \(b=0\)
by the actual terminal identity and cleanliness. Hence the
fixed ordinary weights are all literal distinct singletons
(including literal origin and terminal).

At a canceled unheaded label outside \(\theta\), \(d\) has
zero numerical pool and kills local \(U_f\); the full local
trace is \(1,U_f\), so the actual \(d\) row is zero there.
A degree-six \(p_5\) vanishing at inverse origin and the
first five distinct nonzero inverse weighted labels has
true \(M_7^0\) discrepancy and zero actual advance on
the strict prefix before the sixth. The
[fixed primitives](../dirk14-m6-one-two-zero-bw-canceled-clean-reverse-debuts/README.md)
are nonzero at each of the first five marks.
Hence no canceled unheaded label is in that prefix.
The literal origin is last in inverse order. If \(0\)
were not canceled, there would be three proper canceled
roots and the first five of the six proper labels would
contain at least two of them; only \(a\) is eligible.
Thus \(J_*\) has roots \(0,\rho,a\), where \(\rho\) is
the other canceled proper label, unheaded and actual
sixth inverse weighted debut. It is the literal first
proper ordinary row in forward order.

At every block outside \(\theta\), \(dU_f=0\) **raw**
by testing localized \(U_f=F_4\) against \(1,w,U_f\)
at actual grade at most \(4+6=10\) and using the full
local trace. At \(a\) the dimension consists of local
core masks, one clean \(b\)-live raw \(i_a\), and one
\(d\)-live ordinary-zero head raw with amplitude \(w_a\ne0\).
Indeed \(d(w)\ne0\) locally, and on the ordinary raw
and every pure mask \(w\) is respectively zero or
invisible to \(d\). The full raw trace has exactly
two dimensions beyond the core (unit and head).
At the early inverse weighted debut \(i_a\), \(p_5\)
thus gives \(d_{i_a}V(a)=-\beta_a I p_5(1-a)\ne0\).
The distinct head raw at \(a\) cannot also be in the
strict inverse prefix before \(\rho\); its \(b=0\)
would give \(d_{\rm head}V(a)=0\), impossible.
It therefore occurs strictly **before \(\rho\)** in
forward order. Its clean partner is strictly later.
The original signed pool gives
\[
 \kappa=1-W(a)/w_a,\qquad
 d_{i_a}=\mu_d(a)-d_{\rm head}=\kappa\mu_d(a)\ne0.
\]
In particular \(\kappa\ne0\); it is not a vanished or
projected ordinary tap.

At every other exterior head outside \(\theta,a\), the
terminal relation on its block gives \(W-w\) in local
\(U_f\) plus possibly the literal terminal. Thus the
same full trace and true \(dU_f=0\) pairing (or the raw
product with \(w\)) give exactly one ordinary-zero
\(d\)-live coordinate with \(w=W\). Each fixed root of
\(W\) is unheaded and has a single \(d\)-live ordinary
raw there, since \(dU_f=0\) and its pool is nonzero.
All other local masks outside \(\theta\) are in the
true \(F_4\).

## 2. A cut at the actual reverse clock, without a high refund

On the nonterminal raws at \(\theta\) the actual identity
\(1-w/W(\theta)\in U_f|_\theta\) holds.
The annihilator of this local \(U_f\) is the two-dimensional
span of \(d_\theta,\ell\): the local trace is codimension
one, with just the head beyond \(U_f\), and \(d_\theta(1)\)
is the nonzero pool whereas \(\ell(1)=0\).
If \(\theta=1\), the literal terminal is separate,
\(d_s=\ell_s=0\), and is not part of this assertion.

Split the nonterminal \(\theta\) raws into earlier and
later relative to the actual forward \(\rho\).
If the later restriction of \(d_\theta\) is **not** a
multiple of the later restriction of \(\ell\), assign
this one head label to the later exterior hull \(\Xi\).
For an actual zero reverse profile \(\gamma\ell+dV_4\)
there, independence modulo the line implies \(V_4(\theta)=0\).
If instead it is such a multiple \(c\), assign
\(\theta\) to the earlier hull \(\Omega\), with earlier
detector \(d_\theta-c\ell\). This detector is supported
strictly earlier, has unit read \(\mu_d(\theta)\ne0\),
and head/unit ratio \(W(\theta)\). It works also when
both later restrictions vanish, by choosing \(c=0\).

These choices also pay genuine earlier **input matching**.
Any earlier functional annihilating the restriction of
\(U_f\) extends by zero to a combination of \(d_\theta,\ell\)
on the whole nonterminal block. If assigned later,
such a functional has zero \(d_\theta\) coefficient.
If assigned earlier, on \(p(c)-wQ(c)\) its only
possible nonzero read is proportional to
\(p(\theta)-W(\theta)Q(\theta)\), since \(\ell\) kills
unit and head. At other earlier exterior heads the
same read is literal due to the single head raw.
At the exceptional earlier \(a\)-head it is instead
\(p(a)-w_a Q(a)\); the clean \(a\) row is later.
Thus an anchored scalar \(p(0)=0\) with
\(\Omega\mid p-WQ\) and \(p(a)-w_a Q(a)=0\)
can have the full strict prefix canceled by
genuine \(U_f=F_4\) on the original raws.
No equality of \(d,\ell\) support or coordinate
algebra on \(\theta\) is imposed.

## 3. The true fixed quartic and counts three through six

Put \(P=(x-a)W\), the monic quintic of all proper
fixed labels except \(\rho\). The actual source
\(R_6=C(C-a)(W(c)-w)+g\), \(g\in U_f\), is grade six
by the true \(wP_2\) band, regardless of the affine
fifth. It can retain only the actual clean \(\rho\)
and literal terminal: the polynomial factors erase
numeric zero and \(a\); the terminal identity
pays all other blocks outside \(J_*\); the unheaded
\(\rho\) uses its actual clean selector and local
core masks. Its scalar is \(xP\).
Thus actual \(AR_6\) is zero before \(\rho\), with
scalar \(T=I[xP]\) and error \(U_f+wU_3\).
The literal pivot diagonal satisfies
\(\delta_\rho=T(\rho)/(\rho P(\rho))\ne0\).
At the earlier head raw on \(a\),
\(T(a)+w_aU_3(a)=0\), so
\((T+WU_3)(a)=\kappa T(a)\).

The exact reverse terminal correction from the
[original two-cut](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-shared-high-core-complete/README.md)
subtracts \(b_sP(1)e_s\) from \(bR_6\).
Only the original \(\rho\) input survives, and its
reverse advance is zero after \(\rho\) in forward
order, with scalar \(bS_1\) and error \(\gamma\ell+dV_4\).
Here \(S_1(x)=\rho/(1-\rho)\int_x^1(1-t)P(t)\,dt\)
comes from the literal terminal advance on \(E_6\).
At \(a\) the actual later clean \(i_a\) gives
\(V_4(a)=-\beta_a S_1(a)/[\kappa\mu_d(a)]\).
The four headless roots \(t\) of \(W\) have their
actual \(d,b\) raw later than \(\rho\) since \(T(t)\ne0\);
their samples are \(V_4(t)=-\beta_t S_1(t)/\mu_d(t)\).

The exterior cuts (including the assignment of
\(\theta\) in §2) give
\[
 T+WU_3=\Omega A_*,\qquad V_4=\Xi B_*,\qquad
 WK=P\Omega\Xi,\qquad \deg\Omega+\deg\Xi=7 .
\]
The same fixed quartic \(\mathcal F_\rho\) is paid
by the five \(P\)-root samples: the factor \(\kappa\)
at \(a\) cancels exactly. Explicitly the sample
is \(-\beta_t P'(t)T(t)\int_t^1(1-x)P(x)\,dx\)
up to one common nonzero scalar. No \(\theta\)
interpolation is used to construct that fixed
quartic. Thus \(A_*B_*\propto\mathcal F_\rho\)
and both bounds \(7-j,j-3\) are exact for
\(j=\deg\Omega\), so \(3\le j\le7\).

For \(j=3\), \(O\), the fixed cubic with values
\(T/\mathcal F_\rho\) at the four \(W\)-roots, is
proportional to \(\Omega\). Choose the actual
\(E_5\) input with scalar \(p=x(x-a)O(x)\) and
only a genuine \(F_4=U_f\) correction. It vanishes
on the earlier prefix by §2, but the
[fixed cubic gate](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-distinct-high-core-pivot/README.md)
pays \(O(\rho)\ne0\). Thus \(p(\rho)\ne0\) at
the clean actual pivot, contradicting the
pure \(F_7\) commutator value \(-\delta_\rho^2p(\rho)\).

For \(j=4,5,6\) use the **genuinely grade-six** source
\(p_0(c)-wQ(c)+g\), where \(p_0=\Omega+WQ\) and the
quadratic \(Q\) is chosen from \(p_0(0)=p_0(\rho)=0\)
and \(p_0(a)-w_aQ(a)=0\).
The divisors \(W(0),W(\rho),W(a)-w_a\) are nonzero.
In particular \(\deg p_0\le6\), even for \(j=6\).
The same degree-six input matching is valid on every
earlier raw by §2. Its true \(E_7\) advance pays
\(\Omega\mid I p_0+W U_3\), giving the exact five
samples \(p_0(t)=T(t)/A_*(t)\) and
\(A_*(t)I p_0(t)/T(t)\) for the quotient of degree
at most \(7-j\), at **all five \(P\)-roots**.
At \(a\) use the actual earlier head,
\(p_0(a)=\Omega(a)/\kappa\), and the same
\(\kappa\) cancellation on the output.
Counts \(4,5\) are the existing exact grade-six
cubic and quadratic cofactor gates of the
cited original two-cut proof, §3.

For **\(j=6\)** the affine \(A_*\) has a true root
\(\eta\) of \(\mathcal F_\rho\).
Normalize \(A_*=x-\eta\) (a common scaling of the
input and quotient samples does not affect degree).
For the input samples use the polynomial cofactor
\[
 B_*(x)=\frac{\mathcal F_\rho(x)-\mathcal F_\rho(\eta)}
                   {x-\eta},\qquad
 p_0(t)=\frac{B_*(t)T(t)}{\mathcal F_\rho(t)}
                         \quad(P(t)=0).
\]
Together with \(p_0(0)=p_0(\rho)=0\) these determine
the genuine degree-six scalar. The quotient fit
has forbidden coefficients of degrees two, three
and four, each polynomial in \(\eta\) after
the displayed exact divided difference.
Each has nonzero multiplication norm modulo
\(\mathcal F_\rho\) in the exact replay.
Thus **the sixth count never uses an E8 projection
at the true reverse \(\theta\)**.

## 4. Count seven: omit the possibly contaminated factor, add the true pole sample

The true \(\theta\) is an exterior head and, when
\(j=7\), it belongs to \(\Omega\), but its earlier
detector need not kill an actual grade-eight
complement. Instead choose \(X\) supported only on
the nonterminal \(\theta\) raws, with \(d(X)=0\)
and \(\ell(X)\ne0\); these covectors are independent
because of the nonzero \(d\) pool. There is no
ordinary weight there, so \(bX=0\) raw.
Then \(X\in E_8=\operatorname{Ann}(dP_2)\) by its
one clock and complements
\(B_8=P_7(c)+U_f+wP_4(c)\subset\ker\ell\).

The pure true \(K_A R_6\in F_8\) is zero strictly
before \(\rho\) and has literal nonzero value
\(-\delta_\rho^2\rho P(\rho)\) at the actual clean
pivot. In its actual decomposition with \(X\),
the scalar \(p\in P_7\) is orthogonal to \(P_5\)
by genuine total grade thirteen and raw
\(bU_f=bw=bX=0\). It vanishes at the literal
origin and is nonzero at \(\rho\), because \(X\)
is on a different clock. Thus \(p\) is a nonzero
multiple of \(H_8=L_6+L_7\) (shifted Legendre).
Normalize by that scalar.
The six exterior early detectors other than
\(\theta\) now kill \(X\), so
\[
   \widehat\Omega=\Omega/(x-\theta)\mid H_8+W Q_4 ,
    \qquad \deg((H_8+WQ_4)/\widehat\Omega)\le2 .
\]
This is **not** divisibility by the whole \(\Omega\).

At each of the four \(W\)-roots the latter quotient
is \(A_*(t)(t-\theta)H_8(t)/T(t)\).
At the fifth root \(a\), \(X\) is absent since
\(a\ne\theta\), and the actual earlier head read
is \(H_8(a)+w_aQ_4(a)=0\). Hence the numerator
\(H_8+WQ_4\) there is \(\kappa H_8(a)\); dividing
by \(\widehat\Omega(a)\) and using
\(\Omega(a)A_*(a)=\kappa T(a)\) gives **the same
formula**. There are five paid samples, even if
\(d\) and \(\ell\) are nonzero proportional on the
later raw subset at \(\theta\). Such a straddling
case was not discarded as a fake high projection.

Since \(A_*\) is constant, let \(U\) be the fixed
degree-at-most-four interpolation of \(H_8(t)/T(t)\)
at the five \(P\)-roots. The unique degree-four-or-less
interpolation of the required samples, up to scale,
is the remainder of \((x-\theta)U\) modulo \(P\).
Writing \(u_i=[x^i]U\), the vanishing of its
two top coefficients would require
\[
 u_3-P_4 u_4-\theta u_4=0,\qquad
 u_2-P_3 u_4-\theta u_3=0 .
\]
Their independent determinant is nonzero at
each of the six actual fixed \(\rho\) choices.
This degree-two fit is therefore impossible.

## Exact replay

The new script checks the three affine-fit norms
and the five-sample high determinant at four complete
split primes. The standard mode uses modular Lagrange,
expanded divided differences and monomial reductions.
Direct uses fractional Vandermonde, rational synthetic
division, fraction quotient arithmetic, and separately
interpolates the \(xU\) read before its determinant.
At a place of the fixed splitting field above a checked
prime all six distinct fixed roots are integral and
reduce bijectively. Divisors \(429\), scalar primitive
indices, distinct interpolation differences, \(T(t)\)
and \(\mathcal F_\rho(t),[x^4]\mathcal F_\rho\) are
units as checked. The affine \(\eta\) root was accounted
for by the full quartic multiplication norm, not by
assuming it splits at the checked prime; the high
determinant eliminates every finite \(\theta\)
without reducing an unknown stage parameter.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes also verify eight exact public input pins
and replay the older fixed cubic, quartic and high
arithmetic (python-flint required by those parents).
No Lean invocation. The genuine proper-pole chart
with an unheaded or canceled reverse axis remains
outside this packet.
