# Original real DIRK14 M6 (1,2): saturated nonlocal live ordinary head pools have eleven or twelve heads

**Exact scope.** Assume an original real ordinary width-19
order-14 lower-triangular RK tableau with full \(E_{11}\),
actual M6 double gain \(E_7\to E_8\), \((k,z)=(1,2)\),
nonzero numerical pools of both \(q\) and \(bw\), true
nonlocal cubic adjoint \(d\), and saturated \(f_5=4\).
We exclude **all 13- and 14-head cases** under these
original assumptions. In both remaining counts
\(h=\deg\gcd(G,S)=3\); we give their complete pooled
rational shapes and genuine low clean-cardinal selector
criteria. No sign or quotient of physical weights and
no \(F_4\) hypothesis are used. Local \(d\), \(f_5=3\),
and the unrestricted stage interval are not asserted.

## 1. Original grades give simultaneous true signed numerators

Use the [original ranks](../dirk14-m6-original-low-core-exits/README.md)
and [live-pool Gram reduction](../dirk14-m6-one-two-live-q-gram-single-exception/README.md).
Let \(K\) be the simple monic hull of the \(m\) actual
head labels, \(11\le m\le14\), and let \(H=1\) if
there is no headless \(d\)-live numerical label,
\(H=x-a\) if there is one. There is at most one
such \(a\), since normalized \(d=q+\ell\) with
\(\ell\in U_r\) has the same numerical pools as \(q\).
It is a root of \(G\), not the literal terminal,
and is formally clean: if unheaded and its unit
were in the local \(U_f\), its \(q\) and \(d\) pools
would be zero. Put \(\epsilon=\deg H\in\{0,1\}\).

The Gram fit gives true \(bU_f=0\) pointwise
and \(bw=dR(c)\) pointwise for \(R\) affine
or constant, nonzero. If \(H=x-a\), this fits
\(R(a)=0\) by the nonzero pooled \(d\) there and
the absence of a head; hence \(R/H\) is a
nonzero polynomial in both cases.
Also \(dU_f\subset U_r\) pointwise: for a localized
true \(U_f\) vector in \(F_5\), pair its product
by \(d\) with the three genuine grade-five
generators \(1,w,U_f\) of the local numerical
trace. The tested products have total grade at
most ten, and \(d\) kills \(E_{10}\).
This is the same original grade argument as in
the [saturation fit](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md)
but needs no assumption about the numerical
ordinary head pools.

The moments of \(\mu_d\) vanish through degree ten.
Those of \(\mu_{dw}\) vanish through degree six
because \(\ell\) is locally orthogonal to \(w\).
Those of \(\mu_{dw^2}\) vanish through degree two:
the genuine \(w,Cw\in F_5\) pay the actual three
products \(w^2,w(Cw),(Cw)^2\) in \(E_{10}\).
Both latter rows are numerically zero off the
head labels, including repeated unheaded clocks.
By the leading Lagrange coefficient successively
on the highest moments, the precise simple-hull
representations are
\[
 \mu_d(t)=B(t)/(HK)'(t),\quad \deg B\le m+\epsilon-12,
\]
on the roots of \(HK\), and, on the \(m\) heads,
\[
 \mu_{dw}(t)=U(t)/K'(t),\quad \deg U\le m-8,\qquad
 \mu_{dw^2}(t)=V(t)/K'(t),\quad \deg V\le m-4.
\]
Zero values at present labels are allowed. Both \(B\)
and \(U\) are nonzero: the former by live pools; for
the latter \(B(w_t,w_t)=R(t)\mu_{dw}(t)\) and at most one
head can have zero local norm by the Gram proof.

Localize the actual terminal equation
\(e_s=G(c)+u_s+wS(c)\), and pair with \(d\) and
\(dw\), respectively. The literal terminal has
\(d_s=0\); the core terms are killed by \(dU_f
\subset U_r\) and \(\ell(1)=\ell(w)=0\) locally.
Thus after multiplying by the nonzero simple
denominators at every head, the polynomials
\(G B+S H U\) and \(G U+S V\) vanish there.
Their degrees are at most \(m+\epsilon-5\)
and \(m-1\), respectively. Both are identities.
In particular \(S\ne0\) since otherwise \(B=0\).
Write \(J_*=\gcd(G,S)\) monic, \(h=\deg J_*\le3\),
\(f=G/J_*,u=S/J_*\). Then \(\gcd(f,u)=1\).
Divide the identities exactly to get
\[
          fB+u H U=0,\qquad f U+uV=0 .
\]
They hold as polynomials including shared fixed roots.
If \(H=x-a\), evaluate at \(a\): \(B(a)\ne0\)
by its genuine pooled label, so \(f(a)=0\).
Thus \(H\mid f\). The second identity gives \(U=uW_0\),
\(V=-fW_0\), and the first forces \(f/H\mid W_0\).
There is a nonzero polynomial \(L\) with
\[
       B=-u^2 L,\qquad U=u(f/H)L,\qquad V=-f(f/H)L.
\]
Using \(\deg V\le m-4\) gives
\[
                    \deg L\le m+\epsilon-18+2h.       \tag{1}
\]
In particular \(h\ge2\), with \(h=3\) at \(m=11,12\);
at \(m=13,h=2\) one would need \(H=x-a\).

## 2. The true ordinary difference forces all canceled roots to be formal

Use \(\beta\) for the fixed Lobatto measure
\(\{0,1\}\cup D^{-1}(0)\) with positive weights,
and \(\Delta=\mu_b-\beta\). The actual scalar moments
give zero \(\Delta\) moments through degree thirteen.
Localizing the terminal equation and pairing with
\(b\) gives
\[
                         G\Delta+SR\,\mu_d=0
\]
at every clock, using \(bU_f=0\), \(b_s=\beta_1\),
and the exact measured \(bw=dR\). Thus away from
heads and fixed roots of \(G\), \(\Delta=0\),
including a possible unheaded terminal clock.
Let \(J_0=\gcd(G,K)\), \(g_0=\deg J_0\), and
\(F_0=G/J_0\). Every actual head at a root of \(G\)
forces \(S(t)=0\) in the local terminal equation by
independence of \(w_t\) from \(U_f|_t\), so \(J_0\mid S\).
The simple hull \(F_0 K\) of the possible \(\Delta\)
support therefore gives numerator \(D_0'\) of degree
at most \(m-8-g_0\). Evaluation at the heads and
clearing \(H,K'\) gives
\[
                    J_0 H D_0'+SRB=0.
\]
Both sides have degree at most \(m+\epsilon-8<m\),
so this is a polynomial identity. It follows from
the exact polynomial divisibility \(H\mid R\) that
\(D_0'=-(J_*/J_0)u(R/H)B\).
Cancel the extra unheaded roots of \(J_*/J_0\) in
the simple hull, before any evaluation. Therefore
\[
       \Delta(t)=\frac{-u(t)(R/H)(t)B(t)}{(fK)'(t)}
                =\frac{u(t)^3(R/H)(t)L(t)}{(fK)'(t)}
                          \quad(t\in(fK)^{-1}(0)),
                                                        \tag{2}
\]
and is zero elsewhere. No numerator value on a
removed root is used. In particular \(f\) is
coprime to \(K\) since \(J_0\mid J_*\).

Every root of \(J_*\) is now forced **formally clean**,
meaning its actual local unit is independent of
\(U_f+\mathbb R w_t\). In fact any unheaded such
root has \(\Delta=0\) and \(\mu_b=\beta_t>0\);
since ordinary multiplication kills \(U_f\), its
unit cannot lie there. At any headed nonformal
clock, write \(1_t=g+\gamma w_t\) with \(g\in U_f\)
locally. Then \(\mu_b=\gamma R\mu_d\), and
\(\mu_d=\gamma\mu_{dw}\). The actual
\(d\) numerator identities imply
\(f(t)\mu_d(t)+u(t)\mu_{dw}(t)=0\) on each head.
If \(\mu_d(t)\ne0\) it follows that
\(\gamma=-u(t)/f(t)\); if \(\mu_d(t)=0\)
both \(\mu_b(t)\) and (2) are zero. In either
case \(\mu_b(t)=\Delta(t)\) by (2).
This is impossible at a fixed Lobatto head
where \(\beta_t>0\). In fact this shows
**every headed fixed Lobatto label is formal**,
and handles even a possible exceptional headed
zero \(\mu_d\) pool. The literal terminal and
the literal origin are already formal directly.

There are exactly \(16-m\) distinct formal labels
by the original local rank count. At \(m=14\)
only the two endpoints could be formal, but \(h\ge2\)
gives a proper \(J_*\)-root. At \(m=13\) there are
only two nonterminal formal slots; hence \(h=2\),
and (1) forces a headless \(d\)-live \(a\in f^{-1}(0)\).
This gives a third distinct nonterminal formal
slot in addition to the two \(J_*\) roots, impossible.
There is no chronological count assumption in these
two exits.

At \(m=12\), \(h=3\), the three \(J_*\) roots are
exactly the nonterminal formal labels, necessarily
\(0\) and two proper points. No distinct \(a\) can
fit, so \(H=1\), \(u,L\) are nonzero constants,
\(\mu_d=M/K'\) with \(M\ne0\), and
\[
                  \Delta(t)=-u\,R(t)M/(fK)'(t).
\]
At \(m=11\), \(h=3\), \(H=x-a\), and \(u,L\)
are nonzero constants. Its four nonterminal formal
labels are exactly the three \(J_*\) roots and \(a\);
\(R=rH,\ r\ne0\). Formula (2) has constant
numerator. These are complete necessary support
shapes, not existence results.

## 3. Genuine grade-six clean classes at every proper formal class clock except a

The actual space called \(D_0\) in the
[Gram proof](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
is \(E_6+\mathbb R e_s=S_0+F_6\), with \(S_0\)
positive and \(F_6\) isotropic, perpendicular
to it. Its true annihilator is \(M_7^0=U_r+dP_4\).
Thus a **clock-local** vector in \(V=\operatorname{Ann}U_r\)
with \(d\)-read zero belongs to \(D_0\):
every polynomial \(d\)-read vanishes at that
single clock. This does not assert membership
for a general nonlocalized vector.

Take a proper formal clock \(t\ne a\) whose actual
trace is a coordinate-class algebra (automatic
away from the sole reverse-core clock \(\theta\)).
Write \(b_\alpha,d_\alpha,w_\alpha\) for the raw
class pools and common head amplitude, respectively.
Any class with \(b_\alpha\ne0\) or \(d_\alpha\ne0\)
is zero on \(U_f|_t\), by \(bU_f=0\) and
\(dU_f\subset U_r\) tested on its actual class
indicator. Thus the union of these live classes
has size at most one if unheaded and at most
two if headed, by local dimensions. If two such
classes are present, their \(w_\alpha\) must be
distinct (the generators \(1,U_f,w\) otherwise
give identical class profiles).

If unheaded and \(t\ne a\), \(\mu_d=0\) and
\(d\) vanishes on the local trace, which is
generated by the unit and \(U_f\). Its unit is
then in \(D_0\); if no ordinary class were live
its norm would be zero, forcing it into \(F_6\).
That would contradict its formal independence
from the local \(U_f\) (the head is absent).
The unique ordinary-live class is clean and
\(d\)-silent.

At any headed formal clock, the exact signed formulas
give \(\mu_d\mu_{dw^2}-(\mu_{dw})^2=0\) and
\(\mu_d\ne0\) iff \(\mu_{dw}\ne0\).
With at most two distinct candidate amplitudes,
the signed two-point determinant is
\(d_1d_2(w_1-w_2)^2\). Thus there is at most
one \(d\)-live class, and if it exists its
amplitude is nonzero, measured as
\(W(t)=-f(t)/u(t)\) when \(u(t)\ne0\).
If \(R(t)=0\), every ordinary-live class is
clean by \(bw=0\) there. At least one exists:
otherwise the two dimensions of the local
trace modulo \(U_f\) would both add to the
global radical, whose dimension is at most
three including the two dimensions of \(U_f\).
If \(R(t)\ne0\), the class identity
\(b_\alpha w_\alpha=R(t)d_\alpha\) permits at
most one nonclean ordinary-live class. If it
were the only live one, \(1_t-w_t/w_\alpha\)
would be \(d\)-orthogonal and have zero ordinary
norm, hence belong to \(D_0\) and then \(F_6\).
This contradicts the formal unit direction.
If no live class exists the same contradiction
uses \(1_t\) directly (every \(d_\alpha=0\)).
Thus there is a unique ordinary-live clean class.
Its \(d\) mass is zero. This reasoning permits
a zero headed norm, a root of \(R\), and raw
signed splitting inside a class.

Hence its physical class selector \(\chi_t\)
belongs to \(D_0\). For the fixed nonterminal
cardinal \(P_t=G/[(x-t)G'(t)]\), exact scalar
tests show its \(S_0\) part is
\[
 \frac{b_\alpha}{\beta_t}
                 \left(P_t(c)-P_t(1)e_s\right).
\]
The remaining part is in \(F_6\). Comparing
norms gives \(b_\alpha=b_\alpha^2/\beta_t\)
and \(b_\alpha\ne0\), hence \(b_\alpha=\beta_t\).
Thus \(\chi_t+P_t(1)e_s\) is an actual grade-six
input with scalar \(P_t\), not a folded stage.
On every raw member of this clean class the
whole \(F_7=U_f+wP_3\) vanishes.

If two distinct proper clocks had these classes,
choose the earliest physical member of either.
The other grade-six cardinal input is zero
before and at that row, including the literal
terminal correction later. Its grade-seven
advance must therefore have zero scalar primitive
there. This is the exact fixed nonzero
[ordered proper cardinal primitive](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md)
§5, imported only as scalar arithmetic. Hence
**there cannot be two such proper class clocks**.
In particular at \(m=12\) at least one of the
two proper \(J_*\) roots is the genuinely
nonclass \(\theta\). At \(m=11\) the exceptional
\(a\) must be proper (else at least two among
three proper \(J_*\) roots would be class),
and one of the other two proper formal labels
has to be genuinely nonclass at \(\theta\).
The respective remaining nonclass chronologies
are not excluded by this packet.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both stdlib modes verify all four canonical inputs and
check the simultaneous numerator degree ledgers and genuine
Cauchy moment cancellations on distinct rational model
supports, with an optional headless pool and an actual
head at a shared fixed root. The audit is not a numerical
tableau search. The fixed proper-cardinal comparison
is the pinned existing gate, and no Lean is used.
