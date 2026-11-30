# DIRK14 real M₄ low two-core head: the k=1 local class and visible-mark restriction

This is a real exact branch reduction for the
[two-core low-head remainder](../dirk14-m4-rank-three-two-core-low-head-residual/README.md),
not the exclusion of that entire remainder. Assume real width
19, C(2), literal terminal-one full-E₁₁ M₄, \(f_5=3\),
\(z=2,\ k=1\), and nonzero pooled reverse head \(q\).
The previous proof gives eight head labels, an active extra
forward core clock \(\tau\notin \mathrm{roots}(G)\), and
\[
       G+SP=\omega H_{\rm off},\quad \omega\ne0,\quad
               H_{\rm off}(\tau)\ne0 .
\]
Thus \(G(\tau)\ne0\) and \(G(\tau)+S(\tau)P(\tau)\ne0\).
We rule out two distinct nonzero cubic amplitudes if \(h\)
is at \(\tau\), prove \(D_\infty=\operatorname{Ann}U\) is a
literal class-constant space in this entire \(k=1\) pocket,
and show that if \(d\notin U\) then the actual grade-four
head \(w\) is itself genuine \(F_4\).
No sign premise on individual \(b\)'s is used.

## 1. Genuine local products, including when the two cores share the clock

The actual \(h=\mathrm{const}\cdot\mathrm{indicator}\) on
each nonzero amplitude class, at one clock \(t_h\).
Its nonzero amplitude indicators are in the
two-dimensional \(U_f\), so there are at most two.
We strengthen the earlier off-\(\tau\) assertion to
**\(hw=0\) on the entire tableau**. Indeed, the genuine
local terminal-zero \(F_9\) product \(hw\) belongs to
\(U_f\) by the same \(D_{10}\) scalar refund: the only
scalar term is proportional to \(L_5-L_7\); multiplication
by \(c-t_h\) would make \((x-1)G\) divide that term,
impossible by the six simple \(D\)-roots.
The remaining degree-five head polynomial vanishes on
at least seven other head labels, so is zero.
If \(h\) has one nonzero amplitude \(\mu\), the
orthogonality \(w\perp U_f\) now gives
\(0=\langle w,hw\rangle=\mu\sum_{h_i=\mu}w_i^2\),
forcing \(w_i=0\) there over the reals. If \(h\) has two
amplitudes, their indicator masks span \(U_f\), which is
stable under multiplication by \(h\). The symmetric
multiplier then puts \(hw\) also in \(U_f^\perp\).
Thus in either case \(hw=0\).

The actual \(hv\) is in \(F_7\), with \(v=w+u_v\)
a true rescaled grade-four \(Ah\) as before. Localizing
to the \(h\)-clock and comparing the degree-three head
component at the other supported clocks gives
\(hv\in U_f\). In particular \(h u_v\in U_f\).
These are genuine products, not an assumption that all
local core vectors form an algebra.

## 2. Every real local trace is a class space in this branch

Outside \(\tau\) the local traces are already classes:
the separate \(h\)-indicator if present, zero-head clean,
and the single fixed nonzero head amplitude \(w=P(c)\).
At \(\tau=1\), first split off the literal terminal
axis, which is in \(D_\infty\) and both \(U_f,w\)
vanish there. All arguments at \(\tau\) below concern
its remaining physical rows if \(\tau=1\), or its
entire physical block otherwise. On that block the
true terminal and square equations read
\[
 G_\tau{\bf1}+S_\tau w+u_s=0,\qquad
 v^2=P_\tau w+u',\qquad
 u_s,u'\in (U_f)_\tau,\quad v=w+u_v .
\]
Here \(G_\tau\ne0,\ G_\tau+S_\tau P_\tau\ne0\) and
\(w\ne0\) on this block. Its local trace is
\((U_f)_\tau+\mathbb Rw\), since the first equation puts
its unit there. A class of physical rows means equality
of all entries of \(1,w,(U_f)_\tau\) on those rows.
This span is constant on the classes by definition;
once their count is at most its dimension, it is the
full space of their constants. We verify this using
only the actual equations.

**If \(t_h\ne\tau\)**, choose a basis \(u\) of the
one-dimensional \((U_f)_\tau\).
If \(S_\tau=0\), the unit spans this core, \(w\) is
nonconstant by \(w\perp U_f\) and \(w\ne0\), and the
square equation is a monic quadratic in the actual
\(w\) values (\(v=w+\gamma{\bf1}\)). Thus at most
two distinct classes occur.
If \(S_\tau\ne0\), write
\(w=W_0+W_1 u,\ v=W_0+(W_1+\gamma)u\),
\(W_0=-G_\tau/S_\tau\ne0\).
The vector \(u\) is nonconstant, else \(w\)
would also be constant and orthogonality to \(u\)
would force it to vanish.
If \(W_1+\gamma=0\), comparison of the constant term in
the square on this nonconstant \(u\) gives
\(W_0^2=P_\tau W_0\), contrary to
\(G_\tau+S_\tau P_\tau\ne0\).
So the square is a genuine quadratic in \(u\), at most
two actual amplitude classes. This is the full
two-dimensional literal local class trace.

**If \(t_h=\tau\) and \(h\) has two distinct nonzero
amplitudes**, their masks span the entire two-core
space. On them \(w=0\); outside them \(u_s=u_v=u'=0\).
Since the head is active, a row outside the masks
must exist with \(w\ne0\). Its terminal equation
forces \(S_\tau\ne0,\ w=-G_\tau/S_\tau\), and its
true square forces \(w=P_\tau\).
This contradicts \(G_\tau+S_\tau P_\tau\ne0\).
Thus this subcase is excluded outright.

**If \(t_h=\tau\) and \(h\) has one amplitude**, write
its mask \(H\), complement \(C\) (within the relevant
physical \(\tau\) block), and take a second core basis
\(u\perp h\). Write
\(u_v=\alpha h+\gamma u,\ u_s=\delta h+\sigma u\).
There is an active head in \(C\), since \(w=0\) on \(H\).

* If \(S_\tau=0\), the core is the span of \(1,h\),
  hence of the two masks \(H,C\). On \(H\) there is
  just one class; on \(C\), \(v=w+\mathrm{constant}\),
  and the square permits at most two \(w\) values.
* If \(S_\tau\ne0,\ \sigma\ne0\), the terminal equation
  forces \(u\) constant on \(H\), hence zero there by
  its orthogonality to \(h\). On \(C\) write
  \(w=W_0+W_1 u,\ v=W_0+(W_1+\gamma)u\), \(W_0\ne0\)
  and \(u\) nonconstant (else \(u\) is a mask and
  \(w\perp u\) contradicts its active complement).
  As above \(W_1+\gamma\ne0\) since otherwise the
  constant square coefficient violates the terminal
  remainder. Thus the complement has at most
  two \(u\)-classes and \(H\) one.
* If \(S_\tau\ne0,\ \sigma=0\), \(w\) is the constant
  \(W_0=-G_\tau/S_\tau\ne0\) on \(C\), and zero on \(H\).
  Orthogonality to \(h,w\) makes both group averages
  of \(u\) zero. If \(\gamma=0\), averaging the square
  on \(C\) gives \(W_0^2=W_0 P_\tau\), impossible.
  Therefore \(\gamma\ne0\) and \(hu\in U_f\) by
  the paid product \(h u_v\in U_f\).
  As \(hu\perp h\), it is a scalar multiple of \(u\).
  The mask multiplier then forces \(u\) to be supported
  in just one of \(H,C\). It cannot be supported in
  \(H\), since the true square on \(C\) would again
  force \(P_\tau=W_0\). Thus \(u\) is wholly on \(C\);
  there its square is a genuine quadratic, at most
  two amplitudes. The other group gives one class.

All remaining two-core traces at \(\tau\) therefore
have at most three observed unmasked/local-core
classes including \(H\), equal to their actual
dimension. If \(\tau=1\), its separate terminal
coordinate adds one literal class and dimension.
This proves \(D_\infty\) is a literal class space in
the whole stated branch. Since \(k=1\), at most
one extra physical copy remains beyond these classes
(total width 19 and effective class count 18).

## 3. When the reflected defect is visible, the forward head is truly grade four

By the true reverse cap \(d=u+\lambda q\) with
\(u\in U\) and \(\lambda\) scalar. If \(\lambda\ne0\),
the pure grade-ten vector \(vw\) lies in \(D_\infty\)
because it is now a class algebra, so \(d(vw)=0\)
and \(u(vw)=0\) imply \(q(vw)=0\).
Away from \(\tau\) the actual head satisfies \(v=P(c)\)
and the remaining rows have \(w=0\). Since \(qw\)
kills polynomials through six, the global \(q(vw)\)
is exactly the local difference \(q_\tau[w(v-P_\tau)]\).

On an active complement with \(S_\tau=0\) above,
write \(v=w+\gamma_0\) there. The constant
\(\gamma_0\) is exactly its local \(u_v\) value once
the \(h\)-component is separated, and \(q\) kills the
local unit of that complement since it is a core mask.
The true square gives \(q_\tau(w^2)=(P_\tau-2\gamma_0)
(qw)_{\rm pool,\tau}\), so the local difference is
\(-\gamma_0(qw)_{\rm pool,\tau}\). This is nonzero
unless \(\gamma_0=0\).

In each of the other surviving cases, use the actual
unmasked complement formulas \(w=W_0+W_1 u,\ 
v=W_0+K u,\ K=W_1+\gamma\ne0\). They also apply
with \(W_1=0\) in the last case, where \(u\) is on
the complement. The \(q\) row on the complement
annihilates \(u\) and its total \(q_0\) satisfies
\(W_0 q_0=(qw)_{\rm pool,\tau}\ne0\).
The mask, if present, has \(w=0\), constant \(v\),
and zero \(q\)-pool, so it adds no square correction.
From the exact square,
\(K^2 q_\tau(u^2)=W_0(P_\tau-W_0)q_0\).
Expanding the local difference gives
\[
      q_\tau[w(v-P_\tau)]
         = -\frac{\gamma}{K}W_0(P_\tau-W_0)q_0 .
\]
Here \(P_\tau-W_0\ne0\) by the same nonzero remainder.
Thus visibility forces \(\gamma=0\).
In all cases this says \(v-w\in\mathbb R h\), so
\(w\in F_4\) itself, not merely \(F_6\).

If \(d\in U\), instead \(E_{10}=D_\infty\) in the
\(k=1\) chart. The
[earliest-class contraction](../dirk14-m4-chronological-class-fold-two-paid-reads/README.md)
then shows that its single later physical duplicate must
carry nonzero ordinary weight (otherwise it contracts
to width 18 at order fourteen). Neither alternative
excludes the remaining genuine signed copy.
