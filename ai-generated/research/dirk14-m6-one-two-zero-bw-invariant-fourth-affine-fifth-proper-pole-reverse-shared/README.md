# Real DIRK14 M6 (1,2): the proper shared affine pole cannot itself carry the reverse core

**Exact scope.** Original real ordinary order-14 lower triangular RK,
19 stages, full \(E_{11}\), M6 gain \(E_7\to E_8\),
actual \((k,z)=(1,2)\), all numerical \(bw\) pools zero,
and \(F_4=U_f\). Assume the true affine fifth is
\(F_5/U_f=\mathbb R[w(c-a)]\) with \(a\) the sole shared
head and a proper fixed clock:
\(\gcd(G,K)=x-a,\ \deg J_*=3,\ J_*=\gcd(G,S)\).
This excludes exactly **\(\theta=a\)**, where \(\theta\)
is the actual reverse-core clock. Both class and nonclass
raw \(\theta\) blocks and arbitrary signed splits of
ordinary weights there are retained. Neither the actual
\(w^2\) signed fit at the pole nor a raw \(bw=0\) identity
there is assumed. Other cancellation/overlap scopes and
the unrestricted interval do not follow from this packet.

## 1. Original support and the protected later raw prefix

Use the [escaping-fourth exclusion join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
and the [actual Gram fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md).
The original \(q\) has a nonzero numerical pool,
the actual reverse cubic \(d\) is nonlocal, and
\[
 U_r=\mathbb R\ell\text{ at }a,\quad
 M_5=dP_2,\quad M_6=U_r+dP_3,\quad M_7^0=U_r+dP_4.
\]
Also \(N\ell\in M_7^0\) in actual inverse order \(N=A^{\mathsf T}\).
The original ordinary pools are the fixed positive
eight-node Lobatto masses \(\beta\).
The true \(bF_5=0\) gives \(bU_f=0\) raw, and
\(bw\in U_r\) gives raw \(bw=0\) outside \(a\),
but not necessarily at \(a\) (the actual fifth
multiplier vanishes there).
All ordinary raws are on the fixed grid; at a
grid label outside \(a\) the ordinary raw is a
single genuinely clean coordinate by the full
local trace and its rank-one positive form.
The literal origin and terminal are such singletons.

Let \(W=-(G/J_*)/(S/J_*)\) scaled monic quartic.
The actual signed fit is
\(\mu_{dw}=W\mu_d,\ \mu_d=M/(WK)'\)
on the simple signed support hull, \(M\ne0\).
In particular \(\mu_d(a)\ne0,\ W(a)\ne0\):
only the canceled **unheaded** labels have
zero \(d\) pool. At a canceled unheaded label
outside \(a\), the full local \(1,U_f\) trace
is annihilated by \(d\) (zero pool and true
\(dU_f\) pairing), so \(d=\ell=0\) there raw.

The literal origin is last among the seven
distinct nonzero inverse weighted labels.
Use the genuine degree-six input \(p_5(Y)\)
vanishing at inverse zero and the first
five such labels. On the strict prefix
before their sixth actual debut the
entire true \(v p_5(Y)\) is zero, including
every raw with a repeated label; this
uses all actual signed weights, not
just sums or selected representatives.
The [fixed marked primitive gates](../dirk14-m6-one-two-zero-bw-canceled-clean-reverse-debuts/README.md)
and actual \(M_7^0\) discrepancy say a
canceled unheaded label outside \(a\)
cannot debut among those first five.
Since only \(a\) is eligible, zero must be
canceled: otherwise three proper canceled
labels would force at least two of them
in the first five of six proper labels.
It follows that \(J_*\) has the roots
\(\{0,\rho,a\}\), with \(a\) among the
first five inverse weighted labels,
and the literal sixth \(r\) occurs at
the other proper canceled root \(\rho\).
Its actual ordinary weight is nonzero
and \(d_r=\ell_r=0\).

Let \(L\) be the subset of raw \(a\) rows
strictly **later** than the actual \(\rho\)
in forward order (strictly earlier inverse).
The original covector \(b_L\) cannot
be proportional to \(\ell_L\), even if
some raw weights are zero. Indeed suppose
\(b_j=c\ell_j\) for **every** \(j\in L\).
The whole actual earlier inverse weighted tap
from numeric \(a\) to \(r\) is then
\(c(N\ell)_r=0\) by \(N\ell\in M_7^0\)
and \(d_r=\ell_r=0\); all \(\ell\)
support is at \(a\).
Replace the root \(1-a\) of \(p_5\) by
\(1-\rho\); this is still degree six and
includes inverse zero and five distinct
fixed nonzero labels. On the row \(r\)
it kills all earlier weighted terms
except possibly this constant times
the zero \(a\)-tap, and its current
diagonal input is zero as well. The
true discrepancy again vanishes at \(r\),
so the nonzero fixed primitive at
\(1-\rho\) would force \(b_r=0\).
This contradicts the actual sixth
ordinary debut, proving the claimed
nonproportionality of the raw restrictions.

## 2. A paid earlier detector with arbitrary ordinary splitting

Let \(b_a,d_a,\ell\) denote the actual local
covectors on the full \(a\) block.
They annihilate localized \(U_f\), via
\(bU_f=0\) raw and the true \(d,\ell\)
linear pairings.
They are independent: their reads on
\(1,w\) are respectively
\[
 (\beta_a,0),\quad(\mu_d(a),W(a)\mu_d(a)),\quad(0,0),
\]
and \(\ell\ne0\).
The actual local trace \(V_a=\ker\ell\) is
\(1,w,U_f|_a\), with unit and head
independent modulo \(U_f|_a\) by these
same reads. Hence these three covectors
span **all** of \(\operatorname{Ann}(U_f|_a)\)
in the local raw coordinate space.

Write \(I_a=Ip_5(1-a)\ne0\) for the fixed
marked primitive. On **every** raw in \(L\)
the actual marked cut is
\[
                 -I_a b_L=\Gamma\ell_L+V d_L .
\]
By §1, \(V\ne0\) and \(d_L\) is not in the
span of \(\ell_L\). Set
\(c=\Gamma/I_a\), \(s=V/I_a\), and define the
supported earlier detector \(J_{\rm e}=b_a+c\ell+s d_a\).
It vanishes on \(L\), so it is supported
strictly before \(\rho\) in forward order.
Its unit/head reads are
\[
 \lambda=\beta_a+s\mu_d(a),\quad
 \nu=sW(a)\mu_d(a)\ne0,\quad
 \Delta=\lambda W(a)-\nu=\beta_a W(a)\ne0.
\]
Write \(\kappa=-\Delta/\nu=-\beta_a/[s\mu_d(a)]\ne0\).
The factor \(\beta_a\) is a true numerical
pool, not the weight on any selected raw.

Every functional annihilating the earlier
restriction of \(U_f|_a\) extends by zero
to some combination \(B b_a+D d_a+E\ell\).
On \(L\) this becomes
\((D-Bs)d_L+(E-Bc)\ell_L=0\), so \(D=Bs\).
Thus the whole earlier annihilator is
spanned by \(J_{\rm e}\) and, only when
\(\ell_L=0\), additionally \(\ell\)
supported earlier. The latter kills
\(1,w\). It follows that a profile
\(p(c)-w Q(c)\) can be removed from the
entire earlier \(a\) restriction by true
\(U_f|_a\) iff
\(\lambda p(a)-\nu Q(a)=0\).
This works for class or nonclass traces
and never projects away either signed raw
ordinary weights or the original \(A\).

## 3. The same fixed quartic with two actual paid raw cuts

The next comparisons use the
[proper-pole cofactor and grade-six gates](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-headed/README.md)
with the newly earned cut at \(a\).
Outside \(a\), \(V\) is full raw and \(dU_f=0\)
pointwise by testing local \(U_f=F_4\)
products with \(1,w,U_f\) at grade at
most ten. At each of the seven exterior
head labels the localized \(W-w\) lies
in \(U_f\) modulo the literal terminal
by the terminal identity, since no
other head is shared/canceled.
There is exactly one ordinary-zero
\(d\)-live head raw there, with value
\(w=W\), by the actual local dimensions.
The four fixed \(W\)-root labels are
unheaded, each with its actual
ordinary/d singleton. Each remaining
mask outside \(a\) is true \(U_f\).

Set \(P=(x-a)W\) and take the true grade-six
\(R_6=C(C-a)(W(c)-w)+g,\ g\in U_f\),
using \(wP_2\subset F_6\).
It is compensated at the actual
noncanceled blocks by the terminal
identity; its factors erase **all** raws
at zero and \(a\). At the remaining
canceled unheaded \(\rho\), the local
ordinary selector is literal and
preserved. Thus only the actual
clean \(\rho\) and terminal are retained.
The ordinary **raw** identity needed
for this special source is
\(bR_6=b xP(c)\): \(bU_f=0\) and
whatever nonzero \(bw\) lies at \(a\)
is killed by the factor \(C-a\).
This does not infer \(bw=0\) raw at the pole.

The actual \(AR_6\) is zero strictly
before \(\rho\), with scalar \(T=I[xP]\)
and pure \(U_f+wU_3\) error.
The actual diagonal
\(\delta_\rho=T(\rho)/[\rho P(\rho)]\)
is nonzero. The earlier \(J_{\rm e}\)
reading gives
\((T+WU_3)(a)=\kappa T(a)\).
After the original literal terminal
subtraction from \(bR_6\), its reverse
input is supported at \(\rho\) only.
Hence its actual reverse advance is
zero on every later-forward raw, with
comparison
\(bS_1+\gamma\ell+dV_4\),
\(S_1(x)=\rho/(1-\rho)\int_x^1(1-t)P(t)\,dt\).
On \(L\) substitute \(b_L=-c\ell_L-sd_L\).
The independence just proved gives
\[
       V_4(a)=s S_1(a)
             =-\frac{\beta_a S_1(a)}
                       {\kappa\mu_d(a)} .
\]
No unsigned or coordinate-class
shortcut was used.

The earlier and later exterior hulls
\(\Omega,\Xi\) give
\(T+WU_3=\Omega A_*, V_4=\Xi B_*\).
The four fixed \(W\)-root ordinary
rows are later because their true
forward value is \(T(t)\ne0\).
They provide the standard four
samples. The two exact \(a\) reads
above provide the fifth, with
\(\kappa\) canceling, so
\[
 WK=P\Omega\Xi,\qquad
 A_*B_*\propto\mathcal F_\rho,\qquad
 \deg A_*=7-j,\quad\deg B_*=j-3,\quad
                 3\le j=\deg\Omega\le7 .
\]
This is the same fixed degree-four
\(\mathcal F_\rho\) as in the cited
proof, without any \(w^2\) condition
at \(a\).

For \(j=3\), use the genuine \(E_5\)
scalar \(p=x(x-a)O(x)\) with \(O\propto\Omega\)
the fixed cubic. It erases the
whole pole block and origin, and
matches every earlier mask by
\(U_f=F_4\). Its pivot scalar
is nonzero by the fixed \(O(\rho)\)
gate, contradicting the pure true
grade-seven commutator at the
actual clean \(\rho\).

For \(j=4,5,6\), the actual grade-six
\(p_0-wQ_2+g\) with
\(p_0=\Omega+WQ_2\) can be anchored
at \(0,\rho\) and matched at \(a\)
by \(\lambda p_0(a)-\nu Q_2(a)=0\).
This uses the paid earlier annihilator
of §2 and \(\Delta\ne0\); it does not
need raw clean \(b\) at \(a\).
The five scalar input and output samples
are \(T/A_*\) and \(A_* I p_0/T\),
with \(p_0(a)=\Omega(a)/\kappa\)
and the same \(\kappa\) on the
output. They must fit the true
degree-\((7-j)\) quotient. The
cubic/quadratic/affine exact
norms of the pinned proper-pole
proof exclude all three counts.

## 4. Count seven uses only four high samples and pooled ordinary orthogonality

The independent covectors \(b_a,d_a,\ell\)
from §2 allow an actual real vector \(X\)
supported at \(a\) with
\(b_a(X)=d_a(X)=0,\ \ell(X)=1\).
It need not be zero at any particular
ordinary-live pole raw.
Its single clock nevertheless implies
\(d\,q(c)(X)=q(a)d_a(X)=0\) for all \(q\in P_2\).
Thus \(X\in E_8=\operatorname{Ann}(dP_2)\)
and complements \(B_8=P_7+U_f+wP_4\)
because \(\ell(X)\ne0\).
This is a true signed annihilator
argument, not a claim that any
product with \(X\) refunds a grade.

The genuine \(K_A R_6\in F_8\) is
zero before \(\rho\) and nonzero at
the actual clean \(\rho\) by the
literal diagonal.
In its actual decomposition
\(p(c)+g+wQ_4+\gamma_X X\), the
genuine ordinary moments against \(P_5\)
give scalar \(p\) orthogonal to \(P_5\).
Indeed \(bg=0\) raw, all \(b_X\)
polynomial reads vanish by the **single
clock** \(b_a(X)=0\), and
\[
            b\big(w Q_4(c) q(c)\big)
          =\sum_t \mu_{bw}(t)Q_4(t)q(t)=0
\]
by the actual **zero numerical pools**,
not by any individual sign assumption
or raw \(bw=0\).
The literal origin and clean \(\rho\)
are outside the extra support, giving
\(p(0)=0,\ p(\rho)\ne0\).
Thus \(p\) is a nonzero multiple of
\(H_8=L_6+L_7\).

The earlier exterior \(\Omega\) reads
are all outside \(a\), so the entire
\(\Omega\) divides \(p+WQ_4\) and the
quotient has degree at most one for
\(j=7\). Use **only** the four \(W\)-root
samples, proportional to \(H_8(t)/T(t)\)
since \(A_*\ne0\) is constant.
No high projection at the pole block,
and no fifth high sample, is needed.
These four fixed samples cannot be
affine, by the
[fixed four-sample omission gate](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-fixed/README.md)
with omitted fixed proper label \(a\).
This excludes the last count with
all actual shared-pole physical rows retained.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify the five canonical mathematical
pins and independently rerun the marked primitive
and existing fixed cofactor/high-omission arithmetic.
Python-flint is required by the older cofactor
prerequisites. The new raw-prefix, independence
and genuine grade-eight payment are mathematical
arguments above. No compiler is invoked.
