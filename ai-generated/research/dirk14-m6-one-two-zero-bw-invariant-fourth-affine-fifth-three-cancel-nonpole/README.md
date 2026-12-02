# Real DIRK14 M6 (1,2): invariant fourth with an affine fifth nonzero on the lone shared head

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), original M6 double gain \(E_7\to E_8\),
actual core ranks \((k,z)=(1,2)\), and all numerical \(bw\) pools zero.
Assume \(F_4=U_f\) and that the actual fifth quotient is
\[
                  F_5/U_f=\mathbb R[w L(c)],
\]
with \(L\) genuinely affine and nonconstant. Let \(K\) be the simple
actual eight-head hull, \(G=xD\) and \(S\) the true scalar and head
coefficients of the terminal. We exclude
\(\deg J_*=3\), \(e\le1\), where \(J_*=\gcd(G,S)\) and
\(e=\deg\gcd(G,K)\), **provided \(L(t)\ne0\) at every shared head**
\(G(t)=K(t)=0\). For \(e=0\) this last guard is empty.
A sole shared head at the zero of \(L\) is not excluded.
Lower cancellation, \(e=2,3\), other original rank cells and the
unrestricted width interval are not addressed.

## 1. One genuine affine-head-square pass, with the actual pole guard

The [original zero-bw join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
gives \(f_5=3\), nonzero numerical \(q\) pools, and nonlocal
actual \(d\). Use the [Gram and signed fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
for actual \(F_6=U_f+wP_2\), \(F_7=U_f+wP_3\),
the fixed ordinary Lobatto pools, and the original localized
terminal identity \(e_s=G(c)+u_s+w S(c)\), \(u_s\in U_f\).
Choose the real genuine \(H=w L(c)+u_H\in F_5\),
\(u_H\in U_f=F_4\). Neither \(w\in F_5\) nor a true
grade-four head is assumed. We have
\[
 U_r=\mathbb R\ell\text{ at }\theta,\qquad
 M_4=dP_1,\quad M_5=dP_2,\quad
 M_6=U_r+dP_3,\quad M_7^0=U_r+dP_4 .
\]
Write \(W=-(G/J_*)/(S/J_*)\), scaled monic with the common
head scale. At three cancellations \(W\) is quartic,
and the signed pools satisfy \(\mu_{dw}=W\mu_d\),
nonzero at every actual head; the simple \(WK\) hull
pays \(\mu_d=M/(WK)'\) there, \(M\ne0\).
Every shared head is a zero of \(S\), hence canceled.

Local core products by \(w\) and \(H\) cost \(6+4=10\)
and \(5+4=9\), respectively, when pairing with \(d\).
Core squares cost at most eight. Thus at **every** actual
clock \(t\) one has
\[
       \mu_{dH}(t)=L(t)\mu_{dw}(t),\qquad
       \mu_{dH^2}(t)=L(t)^2\mu_{dw^2}(t).
\]
These are local pairings on actual representatives,
not a refund of a localized \(w^2\) to grade ten.
Off \(J_*\), the terminal identity gives
\(W-w\in U_f+\mathbb R e_s\) on the block, so
\(\xi(t)=W(t)\mu_{dw}(t)-\mu_{dw^2}(t)=0\) by the
same actual \(d(wU_f)\) pairing and the terminal-zero
property. At an unheaded block \(w=0\) by the head
gauge, so \(\xi\) is again zero. This confines \(\xi\)
to the \(e\) shared heads. The actual \(dH^2\) zeroth
moment and the scalar \(dw\) moments through six give
\[
             \sum_t L(t)^2\,\xi(t)=0 :
\]
the scalar factor \(L^2W\) has degree at most six.
At a lone shared head the coefficient \(L(t)^2\) is
nonzero by the stated guard. Hence \(\xi=0\) and
\(\mu_{dw^2}=W^2\mu_d\) globally.
If \(L\) vanishes there, the exact same equation would
give no condition on \(\xi(t)\). We do not use it
in that pole case.

## 2. Raw ordinary cleanliness is finalized only after choosing the protected clock

The original Gram proof gives \(bF_5=0\) raw and
\(bw\in U_r\). Thus \(bU_f=0\) raw and
\(L(c)bw=bH-bu_H=0\) raw, but we **do not** infer
\(bw=0\) at \(\theta\) if \(L(\theta)=0\) yet.
Outside \(\theta\) it is already zero. There is
exactly one actual ordinary clean row at each fixed
label outside \(\theta\), by the local rank-one
ordinary block of the positive form on \(V\).
At any canceled label other than \(\theta\) its
literal clean selector \(\chi\) satisfies \(d\chi=0\).
Indeed the local decomposition \(1-\chi=g+\alpha w\)
(or unheaded \(g\in U_f\)) is read against \(dw\),
with true product cost \(6+4=10\), and the just-paid
square fit gives \(\alpha=1/W\) when headed.
Then the signed linear pairings yield \(d\chi=0\).

Apply only the **first marked-prefix step** of the
[proper-headed ingress, §2](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-proper-headed-ingress/README.md).
It needs the exterior canceled clean selectors just
proved, not pointwise cleanliness at \(\theta\).
If \(\theta\) is nongrid, the whole ordinary block
is a multiple of \(\ell\) by the original terminal
relation paired with \(b\) and \(G(\theta)\ne0\);
it is removed from the true degree-six reverse tests
only, by \(N\ell\in M_7^0\). At numeric one the test
factor \(Y=1-C\) itself erases the block. On a proper
fixed \(\theta\) block without an off-grid shift,
zeros at its numerical clock erase all physical
ordinary repeats, even if some input entries are
signed. The tested nonzero inverse weighted label
set is the same seven labels (six proper plus the
forward origin), because each pooled Lobatto mass
is positive. Its first five therefore contain one
of the three canceled labels. Any such exterior
canceled debut contradicts the nonzero fixed
primitive since the actual clean raw has both
\(d,\ell\) zero. It follows that the protected
\(\theta\) is itself canceled and among those five.

Now ordinary cleanliness at \(\theta\) is paid:
if unheaded, \(w|_\theta=0\); if headed it is a shared
head and the scope guard gives \(L(\theta)\ne0\),
forcing \(bw|_\theta=0\) by the raw fifth identity.
Thus \(bw=bU_f=0\) raw globally. In the remaining
ingress steps, the coordinate-class and unheaded
alternatives are excluded by the same \(p_5\) at the
actual sixth debut and the literal \(N\ell\) cancellation
of the earlier weighted tap. These steps now use
the complete actual clean indicators or class
functional as applicable. In the nonclass headed
case the supported covector \(d(w-W)\) belongs to
\(\mathbb R\ell\) by annihilating the actual local
\(1,w,U_f\) (two paid moments and the same \(6+4\)
product). There is one actual ordinary-live clean
raw because two raws with the same \(1,w,U_f\) trace
would force a class-difference line. The rest of
[the ingress, §3](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-proper-headed-ingress/README.md)
therefore yields proper distinct \(\rho,\theta\),
\(J_*=\operatorname{hull}\{0,\rho,\theta\}\),
the actual sixth inverse clean row at \(\rho\),
and the later-forward \(d,\ell\)-live ghost at
\(\theta\). This already excludes \(e=0\).
All applications of \(w\) in this ingress cost one
true local product with \(U_f=F_4\), never a free
uncanceled square or a claim \(w\in F_5\).

## 3. True continuation uses w only at grade six and above

Outside \(\theta\) the numerical trace is full raw.
Because \(d\) annihilates the actual local products
of every localized \(U_f\) with \(1,w,U_f\) at
grades at most ten, \(dU_f=0\) raw there.
The raw head \(d\)-live values are \(W\) by the
same test on \(d(w-W)\) off \(\theta\).
There is precisely one \(d\)-live raw on each of
the seven exterior head labels, as follows from
the actual local dimension and the separate clean
ordinary row at any fixed label. All other masks
are genuine \(F_4\). This pays exactly the exterior
shape used in
[the shared-core two-cut, §§1–3](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-shared-high-core-complete/README.md),
without making a shared-clock assumption here.
On \(\theta\), the same true earlier detector arises
from the two actual later reverse rows and nonzero
\(\Delta\), with pairings \(d,\ell,e_{i_0}^*\) as
in that proof.

With \(P=(x-\theta)W\), the cut source
\(R_6=C(C-\theta)(W(c)-w)+g,\ g\in U_f\)
is actual \(E_6\) **because \(wP_2\subset F_6\)**.
Its true scalar \(xP\), original clean support at
\(\rho\) and terminal, and actual earlier/later
cuts reproduce the very same fixed quartic
\(A_*B_*=\text{nonzero constant}\,\mathcal F_\rho\)
with \(3\le j=\deg\Omega\le7\).
The \(j=4,5\) inputs have pure parts \(wQ_2+g\)
in the true \(F_6\) and pay the same five forward
samples and degree-\(7-j\) quotient. The exact
cubic and quadratic norms are therefore unchanged.
For \(j=6,7\) the actual \(X\) on \(\theta\) with
\(bX=d(X)=0,\ell(X)\ne0\) still complements the
numerical strip of the actual \(E_8\). The pure
\(K_A(R_6)\in F_8\) has the same nonzero anchored
shifted-Legendre scalar from raw \(bU_f=bw=bX=0\).
Hence the exact [high fixed gates](../dirk14-m6-one-two-zero-bw-h3-saturated-complete/README.md)
§3 apply with no \(w^2\) grading.

For \(j=3\) use only a **scalar** grade-five input
plus genuine \(F_4\) core corrections. Let \(O\) be
the cubic proportional to the actual earlier hull
\(\Omega\), fixed by its four \(W\)-root values
\(T(t)/\mathcal F_\rho(t)\), \(T=I[xP]\).
The [fixed cubic gate](../dirk14-m6-one-two-zero-bw-unsaturated-escaping-distinct-high-core-pivot/README.md)
§3 gives \(O(\rho)\ne0\) for all true fixed pairs.
Set \(p(x)=x(x-\theta)O(x)\). Its raw scalar vector
is zero on all earlier exterior head labels, the
literal origin, and the whole \(\theta\) block;
remaining earlier masks can be matched by true
\(F_4=U_f\). Thus \(R=p(c)+g\in E_5\) is actually
zero before \(\rho\), but \(R_\rho=p(\rho)\ne0\).
The true \(K_A R\in F_7\) is zero at clean \(\rho\),
where its first-support value is
\(-\delta_\rho^2 p(\rho)\ne0\) from the first cut.
There is no use of \(w\), \(wC\), or an affine
division of \(H\) in this grade-five input.

This excludes all counts in the stated nonpole
affine-fifth scope. The earlier constant-fifth
proof is a separate frozen packet; no assumption
of a constant fifth is imported here.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify six public pins and replay the
fixed cubic, quartic and higher arithmetic in the
published parents. Python-flint is required for
older cofactor tests. No compiler is invoked.
