# Real DIRK14 M5 γ=0: genuine escaping overlap must be on the fixed G-grid

**Scope.** Keep the original real width-19 ordinary order-14
full-\(E_{11}\) \(M_5\) gain, \((k,z)=(2,2)\), saturated
\(f_5=4\), nonzero numerical \(q\)-pools, \(\gamma=0\),
and escaping \(F_4\ne U_f\).
The [disjoint theorem](../dirk14-m5-nonzero-pool-gamma-zero-disjoint-exclusion/README.md)
already excludes a pointwise-disjoint head. In the remaining
\(f_4=2\) genuine overlap the unique overlap clock \(\tau\)
must satisfy \(G(\tau)=0\), where \(G=x L_7'/56\).
In particular genuine overlap on the preterminal part of
numeric clock 1 is also excluded. If \(P(\tau)\ne0\)
for the actual quartic head square, the formal clean and
head reads at \(\tau\) must enter at the same raw carrier.
In that nonzero-\(P\) case \(\tau\) is proper, not 0.
The fixed-grid \(P(\tau)=0\) pocket, the simultaneous
proper nonzero-\(P\) pocket, invariant fourth,
unsaturated fifth, and the overall real stage interval
are outside this result.

## 1. The actual mask and unmatched \(M_4\)

Use the [support and residue theorem](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md).
The true ordinary pools are the eight positive fixed
Lobatto weights. There are seven distinct true head labels,
each carrying nonzero pooled \(q w\); \(bw,bU_f\subset U_r\).
The matched fourth \(M_4=U_r\) has already been excluded
in this \(\gamma=0\) chart. Thus any actual \(x\in E_9\)
that also lies in \(D_\infty=\operatorname{Ann}U_r\)
must have \(q(x)=0\): the unmatched direction in the
actual cap \(M_4\subset U_r+\mathbb Rq\) has nonzero
\(q\)-coefficient and annihilates actual \(E_9\).
No assumption \(E_9=D_\infty\) is made.

Here \(f_4=2\), since \(f_4=3\) is disjoint.
The true cubic \(h\in F_3\subset U_f\) is clock-local,
as otherwise \(h,Ch\) would fill \(F_4=U_f\).
Its products with \(w,U_f\) have grade at most eight,
are literal-terminal-zero, and are localized at its
one clock. Their scalar \(H_8\) part vanishes at the
terminal, and the remaining head part of degree at
most four vanishes on the at least six other true
head labels. It follows that multiplying by \(h\)
preserves \(U_f\) and \(hw\in U_f\). Real orthogonality
gives \(hw=0\). If \(h,h^2\) were independent, they
would span \(U_f\) and annihilate \(w\) pointwise,
already excluded; thus \(h\) is one nonzero amplitude
on its support, whose normalized indicator is \(H\).

Because \(U_f\) is clock invariant and multiplying by
\(H\) preserves it, choose its other local direction
\(Z\) supported off \(H\) at the unique overlap clock
\(\tau\). It is genuinely overlapping: \(wZ\ne0\).
It is allowed that the masks share the same numerical
clock but not physical support. Normalize the
true grade-four head \(v=w+u\) by subtracting its \(H\)
component in \(F_3\), so \(v=w+\alpha Z\in F_4\).
Its genuine terminal-zero square is
\(v^2=wP(c)+u_8\), \(\deg P\le4,\ u_8\in U_f\).
It vanishes on \(H\), so the \(H\) component of
\(u_8\) is zero. Thus on the overlap clock
\[
            v^2-P_\tau v=\kappa Z,\qquad P_\tau=P(\tau),
\]
and at any true head away from \(\tau\) the actual
pointwise value is \(v=w=P(c)\ne0\).

## 2. Off-grid genuine overlap has a fixed numerically clean head value

Assume \(G(\tau)\ne0\).
Let \(J\) be the indicator on the local block at \(\tau\)
off \(H\) and off the literal terminal if \(\tau=1\).
This indicator is in the numerical trace: it is the
clock projection of the unit minus the indicated
masked and terminal directions, each available there.
The real terminal stage equation restricted to that
block gives
\[
                G_\tau J+u_{s,\tau}+S_\tau w_\tau=0 ,
\]
with \(u_{s,\tau}\) proportional to \(Z\) after
removing \(H\). Write \(Q_\tau=q(J)\); this is the
actual \(q\)-pool at \(\tau\) because \(qH=q(e_s)=0\).
Here \(S_\tau\ne0\): if zero, \(J\in U_f\) and the
true \(Jv\) lies in \(E_9\cap D_\infty\), with
\(q(Jv)=V_\tau\ne0\), contradicting unmatched \(M_4\).
That membership uses the true grade-five \(J\) in
this zero-\(S\) case and the true grade-four \(v\);
its numerical membership is just clock and mask
restriction on \(w+\alpha Z\). This is the support
paper's genuine non-grid test and includes the
preterminal part of \(\tau=1\).

The pooled terminal equation now gives, with
\(R=-G_\tau/S_\tau\ne0\),
\[
       Q_\tau\ne0,\quad V_\tau/Q_\tau=R,\quad
       w_\tau=R J+\eta Z,\quad v_\tau=R J+\delta Z .
\]
Indeed \(V_\tau\ne0\) since this is a true head label,
\(qZ=0\), and \(qJ\) is its actual pool. Furthermore
\(Z\) cannot be constant on \(J=1\): a nonzero constant
would make \(qZ\) a nonzero multiple of \(Q_\tau\);
the zero constant would make \(Z=0\).

If \(\delta\ne0\), the genuine square of §1 is a
quadratic equation in the actual \(Z\)-values on \(J=1\)
with nonzero leading coefficient \(\delta^2\).
There are then exactly two distinct values \(z_1,z_2\),
and the literal identity
\[
           Z^2=(z_1+z_2)Z-z_1z_2J
\]
puts \(Zv\) in \(D_\infty\). It is separately a
genuine grade-nine product since \(Z\in F_5,v\in F_4\).
Unmatched \(M_4\) thus gives
\(0=q(Zv)=-\delta z_1z_2Q_\tau\), forcing one value
zero. At the other nonzero value, \(w\) is constant
because it is affine in \(Z\). The real Euclidean
relation \(w\perp Z\) forces that constant zero:
the sum is the nonzero value times that constant
times its positive physical multiplicity.
This contradicts \(wZ\ne0\).
Therefore \(\delta=0\). The genuine square now says
\((R^2-P_\tau R)J=\kappa Z\), and independence of
\(J,Z\) gives \(P_\tau=R\ne0\).

## 3. Actual causal transfer, including shared terminal and origin clocks

At the off-grid overlap put the head functional
\(t_H=q|_{\tau}/Q_\tau\), with reads \((1,P_\tau,0)\)
on \((1,v,U_f)\). It has zero read on the true
literal terminal indicator \(e_s\) if \(\tau=1\).
If \(\tau\) is not 1 there is no ordinary scalar
axis at this off-grid clock. If \(\tau=1\) its
ordinary scalar axis is the literal terminal carrier,
which \(t_H\) does not need since \(q_s=0\).
At every other clock the pointwise disjoint head and
ordinary read use the usual distinct carrier argument.
Thus all independent scalar and head functionals
can be installed in earliest raw-prefix order with
no coincident replacements. No local amplitude of
\(t_H\) at \(\tau\) was called a raw row value.

All the exact hypotheses of §§2–4 of the
[disjoint chronology proof](../dirk14-m5-nonzero-pool-gamma-zero-disjoint-exclusion/README.md)
now hold: same eight scalar cleans, seven genuine
head labels each with \(t_H(v)=t_H(w)=P(c)\),
two silent directions with kernel \(U_f\), and a
clock-commuting triangular reconstruction through
actual \(E_8\). In particular the true \(L(P(c)-v)\)
contrast vanishes at every installed head. The
terminal polynomial \(G+SP\) vanishes at all seven
labels by their \(t_H\) read of the actual terminal
equation (zero on each), including the exceptional
off-grid head just proved. The first-two clean rank,
earlier-head fit and fixed second-clean exit use
only these calibrated data and their true grades.
They give the same contradiction. This transfer
asserts no numerical head equality of raw overlapping
entries, no higher-order equality of reconstructed
nonlinear products, and no zero-pool specialization.

For a remaining \(G\)-grid overlap, \(S(\tau)=0\)
since the local terminal equation at \(G=0\) would
otherwise make \(w_\tau\) pure core.
If \(P_\tau\ne0\), the formal head read
\((1,P_\tau,0)\) on the independent local unit,
head and core directions exists; it need not use
the possibly zero ordinary \(q\)-pool.
The ordinary scalar \(t_C\) at that clock has reads
\((1,0,0)\). If these two have distinct first carriers,
the same construction and proof apply, since the
terminal polynomial at this head is zero by
\(G(\tau)=S(\tau)=0\).
At \(\tau=0\) the scalar read is the literal first
forward row, where the actual \(v\) is zero, and
this nonzero-\(P\) head read cannot already be spanned.
Thus in the nonzero-\(P\) case only genuine simultaneous
entry at a proper fixed root survives. We have not
presumed a distinguishable formal target when
\(P_\tau=0\).

## Replay and proof boundary

~~~sh
bash replay.sh
lean -j1 M5GammaZeroOffGridOverlap.lean
sha256sum -c SHA256SUMS
~~~

The direct exact input manifests and standalone
fraction checks verify the two-amplitude algebra,
the zero-product implication, and the constant-\(v\)
coefficient match. The stock module checks the
algebraic elimination with its nonzero guards.
The genuine flag, real orthogonality and causal
transfer are mathematical, using the stated
grade data; no additional higher-stage realization
is formalized here.
