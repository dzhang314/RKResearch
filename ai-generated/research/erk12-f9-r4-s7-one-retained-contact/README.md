# Actual F9/R4/S7 with exactly one retained d or d/2 contact

Keep the true scaled \(F_9\) and all original paid spans,
the same actual \(R_4\) ending at \(\rho\), the same four
negative scalar folds and seven actual scalar rows with origin
of the [all-off-mesh source analysis](../erk12-f9-r4-s7-all-offmesh).
Only **one** of primal \(d,d/2\) is now a scalar site, retained
as a distinct physical row from its forward counterpart. Primal
\(x=0\) continues to be absent from the scalar mesh. Signed
weights and exterior real nodes remain allowed.
When the one retained contact happens to be the reverse
origin, treat that physical row separately; no analogy with
a nonzero donor is used. No unrestricted stage bound changes.

Let the retained reverse contact be \(p\). The first nonzero
scalar primitive is \(-I_\ell\) on the true \(V_3\),
so cubic rank zero is impossible, independent of where
the contact occurs. At the six \(K=k_d\)-live sites,
let \(Q_{\rm live}\) be their monic product and use the
true punctured vector
\(S_i=[\lambda_i k_d(x_i)Q'_{\rm live}(y_i)]^{-1}\)
there, zero at \(p\).
The original weighted polynomials \(W_j=\lambda k_dP_j\)
give
\[
 N_8=W_4^\perp=\langle e_p,S\rangle,\quad
 N_4=W_3^\perp=\langle e_p,S,YS\rangle .
\]
These describe the actual cubic defect and true repaired
quartic respectively. They follow from distinct-node
interpolation on the six independently live sites;
the actual \(\lambda_p\) is not zero.

For every nonzero \(h\) with \(\eta_h=0\), the original
signed Gram comparison if \(G_5(d)\ne0\) forbids
\(C_h\in W_3\). The same holds at a resonance for a
nonzero \(h\in H\cap\ker I_{d/2}\).
Use the **last K-live receiver**, not the last raw row:
all later possible contacts have \(h(x)=0\), so this
last live \(C_h\) entry vanishes. Its clock is distinct
from \(0,d,d/2\). Thus the true triple-double-zero
primitive of the comparison cannot vanish there.
The same argument works for \(C_h-\eta_h e_\rho\)
when it is in \(W_3\); it then forces \(\rho\) to be
the last K-live receiver (and in particular K-live).

## Nonresonance and actual rank one

In rank two and for \(h\in\ker\eta\), the original
cubic pairs force \(C_h,YC_h\in W_4\).
Their polynomial difference of degree at most five
vanishes at six distinct live sites, so
\(C_h\in W_3\). A nonzero \(h\in\ker\eta\) then
contradicts nonresonance. In rank two at resonance,
the same argument with nonzero \(h\in\ker I_{d/2}\)
proves that \(\eta_H\) cannot be identically zero.

In rank one, as in the original source proof,
\(\ell=\rho\) is impossible using the true cubic
\(g=Y(Y-\rho)(Y-\rho/2)\) and its next nonzero primitive.
Otherwise the first-defect kernel contains an input
with nonzero \(I_\rho\), forcing \(\eta_H=0\).
The original cubic and mixed pairs then kill the
defect generator and its \(Y\) multiple under both
\(C_h\) rows. If \(G_5(d)\ne0\), these rows are
independent modulo \(W_3\), so their common kernel
on \(N_4\) is one-dimensional. The generator must
be supported at a single site; by \(N_8\) it is the
contact \(p\), not a live site. The true quartet
lives on that same line. If \(p=0\), the nonzero
first primitive is impossible; if \(p\ne0\),
it must be the first nonzero scalar. True data
\((0,g)\) put the image under \(\Gamma\) of the cubic
generator in that same line. Since \(\Gamma\) is
strict and the generator is a single coordinate,
the image is zero. Thus the true contact column
of \(\Gamma\) is zero. The first nonzero live
receiver has no earlier donor on a true
zero-constant quartic \(f\), but after subtracting
the already paid zero image of the generator,
its quartic primitive must be honest. Taking
\(f=Y\) gives \(I_t f\ne0\), impossible.

## Resonance, including singleton rank one

For \(G_5(d)=0\), primal \(d\) itself as contact
would force \(Q_*=(Y-1)G_5(Y)\), since this polynomial
is monic with the required weight-\(Y\) orthogonality
and \(p=1-d\) is a \(G_5\) root by reflection.
The quasi-orthogonal companion coefficient is uniquely
determined at this \(p\) (the replay checks its \(J_5\)
denominator). Thus actual \(y=1\) would be present,
contrary to the stated primal-zero-off-mesh guard.
This case is **inadmissible here**, not an obstruction
to a separate layout with a retained primal zero.

For the remaining resonant midpoint-only case
\(p=1-d/2\ne0\), origin is genuinely K-live.
On the five live nonzero labels the true diagonal
form \(\lambda_i y_i k_d(x_i)\) makes the punctured
vector \(S\) span the complement of \(P_3\).
The real \(q_d(X)=G_5(X)/(X-d)\) is in this complement:
continuous quadrature of \(P_4\) against \(P_3\)
with \(X(1-X)(X-d)(2X-d)\) is exact degree eleven,
and multiplication by \((2X-d)G_5\) gives zero.
Thus for a true nonzero constant \(\sigma\),
\(q_d(1-y_i)=\sigma S_i\) at the nonzero K-live sites.
Indeed a quartic cannot vanish at five distinct such
values. In all seven slots,
\[
 Yq_d=\sigma YS+p\,q_d(1-p)e_p .
\]
The pure moments give
\(C_h(Yq_d)=\eta_h\rho q_d(1-\rho)\), its continuous
term zero exactly by \(G_5\)-orthogonality of
\(I_Xh/[X(X-d)]\).

If rank one has a nonzero punctured component, the
actual cubic generator \(V\) and \(YV\) are independent.
By the last-live comparison some \(C_h\) is nonzero
on \(N_4\); these two true vectors span its kernel.
Thus the true repaired data and \(\Gamma V\) are in
\(V\langle1,Y\rangle\), so the
[original sharp rank-one chronology](../erk12-f8-r4-s8-all-forward-horizons-rank-one)
applies on the real observations, killing this case.
There is no assumption that \(V\) is nonzero at
the retained contact itself.

If rank one is a contact singleton, \(C_h(p)=0\)
and \(\eta_H=0\). The overlap forces \(C_h(YS)=0\).
Some \(C_h\) is still nonzero on \(N_4\), so the repaired
space is contained in \(\langle e_p,YS\rangle\).
The true \((0,g)\) data give \(\Gamma e_p\) in that space;
its own contact entry is zero by strictness, so
\(\Gamma_{i,p}=\kappa y_iS_i\).
Subtracting the corresponding paid scalar-only term
also gives \(\Gamma f-If\in\langle e_p,YS\rangle\)
for every \(f\in P_4^0\).
The first nonzero scalar is \(p\). Let \(t,z\) be the
next first and second nonzero K-live receivers; physical
origin may occur anywhere and gives zero \(f(0)\).
At \(t\) the punctured repair coefficient of \(YS\) is
\(\kappa f(p)-I_t f/(tS_t)\).
At \(z\) its actual contact coefficient is still
\(\kappa zS_z\), so it cancels and requires
\(I_z-(zS_z/(tS_t))I_t\in\langle e_t\rangle\).
The genuine tests \(Y(Y-t),Y^2(Y-t)\) give a nonzero
two-integral determinant \(t^3 z^2(z-t)^2/24\)
up to sign, impossible. This singleton is not
treated by the all-off-mesh rank count.

## Original resonant rank-two second-cubic gates

It remains to take cubic rank two with actual live
\(\eta_H\). Write
\(\delta(v)=a(v)S+b(v)e_p\), where \(a,b\) are
independent. The mixed and unary equations give
\[
 C_h(YS)=\rho C_h(S),\quad (p-\rho) C_h(p)=0,\quad
 C_h(S)a(v)+C_h(p)b(v)+\eta_h I_\rho v=0 .
\]
Actual origin cannot be first because \(S_0\ne0\)
and \(a\) is not zero.

**Contact \(p\ne\rho\).** Here \(C_h(p)=0\) and
\(a(v)=\chi I_\rho v\) for one nonzero \(\chi\).
The homogeneous overlap above gives
\(\chi S_\rho=-1\); indeed \(q_d(1-\rho)=\sigma S_\rho\)
at that actual live nonzero match. Thus
\(C_h-\eta_h e_\rho\in W_3\). Its last-live argument
forces \(\rho\) last among the K-live sites.
A first nonzero K-live \(\ell\) as raw first would
require \(I_\ell\) proportional to \(I_\rho\), hence
\(\ell=\rho\) by the true cubic \(g\), impossible
for the last K-live site. Therefore the genuine
first is \(p\). If raw second were origin, its
cubic equation would require \(I_\rho\) proportional
to evaluation at \(p\). This requires \(g(p)=0\)
and hence \(p=\rho/2\). Then the first nonzero
K-live receiver would have zero available \(g\)
values and must equal \(\rho\), again impossible.
Thus the actual second \(t\) is nonzero, distinct
from \(p,\rho\). Its one donor \(p\) and true cubic
test \(Y(Y-p)(Y-\rho)\) force
\[
 q_d(1-\rho) I_t[Y(Y-p)(Y-\rho)]
 -q_d(1-t) I_\rho[Y(Y-p)(Y-\rho)]=0 .
\]

**Contact \(p=\rho\).** If \(p\) were first,
the first nonzero K-live receiver would have no
nonzero preceding cubic value, giving the two
independent true primitive forms \(I_p,I_t\).
The paired equations would force \(C_h(p)=\eta_h\),
\(C_h(S)=C_h(YS)=0\), so \(C_h-\eta_h e_p\in W_3\).
Its forced last K-live match is impossible because
\(p\) is the contact. Thus the actual first \(\ell\)
is live nonzero, with \(a(v)=-I_\ell v/S_\ell\).
Write \(b=\alpha I_\rho+\beta a\), \(\alpha\ne0\).
The paired equations give \(C_h(p)=-\eta_h/\alpha\),
\(C_h(S)=-\beta C_h(p)\). The same actual homogeneous
overlap pays
\((1+\alpha)q_d(1-p)=\sigma\beta\).
If \(1+\alpha=0\), then \(\beta=0\) and the already
forbidden \(C_h-\eta_h e_p\in W_3\) follows.
So the matched coefficient is live.
At second origin, the actual primitive would require
\(I_\ell\) proportional to evaluation at \(\ell\)
on \(V_3\), which by integration of
\(Y(Y-\ell)(Y-p)\) forces \(\ell=2p\).
At any nonzero second \(t\ne\ell\), the one available
donor gives the original contact equation
\[
 q_d(1-\ell) I_t[Y(Y-\ell)(Y-p)]
 -q_d(1-t) I_\ell[Y(Y-\ell)(Y-p)]=0 .
\]
For live \(t\) this uses \(S_t/S_\ell=q_d(1-t)/q_d(1-\ell)\).
For \(t=p\) the column of the true primitive is
\((1+\alpha)I_p+\beta a\); the paid overlap and nonzero
\(1+\alpha\) give precisely the same test. The actual
second may be the matched contact, not a removed stratum.

## Exact finite elimination

The real resonances lie in the rational \(d=1/2\) case
or the irreducible degree-four field for \(G_5/(X-1/2)\).
The nonzero midpoint contact \(p=1-d/2\) uniquely
fixes \(Q_*=J_6-[J_6(p)/J_5(p)]J_5\), with denominator
checked in both fields. This determines full signed
mesh choices, not just interior subsets.
The checker verifies \(Q_*(2p)\ne0\) in both fields,
ruling out actual origin second in the matching case.
For the two nonzero-second equations, the exact
difference has factor \(t-\ell\) in the matching case,
or \(t-\rho\) in the other. Divide only that actual
clock gap. Project in \(t\) with \(Q_*(t)\) if matching
and \(Q_*(t)/(t-p)\) otherwise. In either case the
first variable is in the monic \(Q_*(u)/(u-p)\);
both projected gcds with that degree-five polynomial
are one over the respective **exact** coefficient
fields. The quartic field computation covers every
real embedding. It neither assumes a root reduces
to a good finite place, nor accepts a floating miss.

Consequently exactly one retained \(d,d/2\) contact
is impossible within the original primal-zero-off-mesh
allocation. The simultaneous two-contact case is
proved separately.

## Replay

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 python3 one.py | cmp - one.log
sha256sum -c MANIFEST.sha256
~~~

SymPy exact arithmetic; FLINT backend is optional.
