# The noncommon affine head pole in the one-escape ERK12 rank-one core

**Result.** Consider real strict width nineteen, ordinary rooted
order twelve, \(f_5=5,f_6=6\), and one-dimensional invariant
forward core. Suppose the true nonzero \(\ell=bA-b(I-C)\) has
at least seven active numerical labels and its numerical
annihilator \(W=\operatorname{Ann}(E_6)\ne\ell P_5\) has one
clock escape, \(\dim(W+WC)=7\).
In the remaining \(f_3=2\) case, let
\(v=Ad=u_0+wR(c)\) have a nonconstant affine head coefficient
\(R\), with root \(\xi\), and let \(\eta\) be its backward
accessory pole in the
[one-escape normal form](../erk12-nineteen-minimal-sixth-noncyclic-one-escape/README.md).
If \(\xi\ne\eta\), then the only possible residual has \(f_4=3\)
and a polynomial fit of degree at most three \(P=RG\) for the active \(v\)-reads,
with \(\deg G\in\{1,2\}\) and \(R(0)G(0)\ne0\).
The common pole and that last residual are not excluded.
The unrestricted real interval stays **19–21**.

Grade is rooted size minus one. The
[rank-one forward proof](../erk12-nineteen-minimal-sixth-rank-one-core/README.md)
gives \(U=\mathbb R d\) the true uniform mask at \(c_2\),
\(v\in F_3\) zero on the entire mask and nonzero at physical 3.
The actual flag is \(F_5=U+wP_3,F_6=U+wP_4\), where \(w\)
is a canonical head, not assumed grade three here.
It has at least six effective numerical labels modulo \(U\);
only at the root of \(R\) can it give one such label without
any nonzero \(v\)-read. Since \(v\) is zero on the mask, its
at least five distinct active labels have genuinely off-mask
reads. The actual square gives \(v^2=w S_4(c)\) off the mask
for \(S_4\in P_4\), so on each nonzero \(v\)-read
\[
                        v_i=S_4(c_i)/R(c_i).
\]
No division is made at \(\xi\).

## 1. Pay a fit for the actual affine marked defect

In both one-escape forms the restriction of \(W\) away
from \(\eta\) is the local line of \(\ell\), and there is
no nonzero localized row there. All off-mask nonzero
\(w\)-reads at such a clock are \(\ell\)-active: otherwise
the literal axis lies in \(E_6\), and its product with
the actual \(w\in F_5\) (cost \(6+5=11\)) forces its
individual \(b_i=0\). It is anchored because \(w_1=0\).
The six zero actual marked ordinary reads then make it
pure in \(F_6\), hence in \(U\) by its single-clock
support, a contradiction. The same argument says all
off-mask nonzero head reads, including at a possible
\(\eta\), are \(\sigma\)-active in the rational form
\(W=\sigma P_5\).

At any \(v\)-active label away from \(\eta\), there is
only one physical \(v\)-active read: its exact rational
value \(S_4/R\) is common to such reads, so the \(w\)-value
is also common there and a two-row contrast would kill
\(E_6\). Its \(\ell v\) scalar pool is therefore nonzero.
There is at least one such label, since there are at
least five different active \(v\)-labels to start with.
The true \(\ell v C^j\mathbf 1=0\) for \(0\le j\le7\)
by actual \(1+3+j\le11\) force at least nine labels
with nonzero pooled read, hence at least eight active
\(v\)-labels away from \(\eta\).

Both \(\ell\odot v\) and \(\ell\odot Cv\) are in
actual \(W\) by their true costs \(1+3+6\) and
\(1+4+6\). In the localized form, compare their
representing polynomials on the at least six
\(\ell\)-labels other than \(\eta\): it gives
\(\ell\odot v=\ell T_3(c)\) off \(\eta\), for
\(T_3\in P_3\). On the at least eight nonpole
\(v\)-head labels, \(S_4=R T_3\); this is exact
as a polynomial identity. Thus take \(P=T_3\).

In the rational form \(\sigma(C-\eta I)=\lambda\ell\)
with \(\lambda\ne0\), and the two genuine marked rows
instead give \(\ell\odot v=\sigma T_4(c)\),
\(T_4\in P_4\). Compare
\[
                         (X-\eta)S_4=\lambda R T_4
\]
on the \(v\)-head labels, where the exact local
\(\sigma\)-read is nonzero. Both degrees are at most
five, so it is an identity. The guard \(\xi\ne\eta\)
makes \(R\) coprime to \(X-\eta\), hence \(S_4=RP\)
with \(\deg P\le3\), and \(T_4=(X-\eta)P/\lambda\).
In both forms \(v=P(c)\) at all nonzero \(v\)-reads,
and on all \(\ell\)-active sites away from \(\eta\)
(including such sites with \(v=0\)).

## 2. An exact model factor, without a lower grade for the canonical head

In either one-escape form the actual sum \(E_6+CE_6\)
has rank fourteen. Its numerical description is
\(P_7(c)+U+wP_5(c)\), whose last summand is genuinely
grade seven by marking \(wP_4\subset F_6\).
The formal rank is fifteen, and \(U+wP_5\) has no
pure-only relation by the six actual effective head
labels. Thus there is a nonzero actual grade-seven
pure relation \(F(c)=u_1+wQ_5(c)\), with scalar
\(F=XF_*\), \(\deg F\le7,\ \deg Q_5\le5\).
The true ordinary \(P_4\) tests put \(F_*\) in the
fixed \(X\,dX\) Jacobi \(J_5\) line or \(J_6+\tau J_5\)
pencil, up to scale. This derivation does not require
the canonical \(w\) to be genuine in grade three.
On the at least nine distinct \(v\)-head labels,
\(R F=P Q_5\), and both polynomial degrees are at
most eight. Therefore the identity is exact.

If \(P(\xi)\ne0\), then \(P\mid F\) by coprimeness
with \(R\). Also no off-mask \(w\)-active peer can
occur at \(\xi\): it would be \(\ell\)-active there
as \(\xi\ne\eta\), but its true \(v\)-read is zero
while the uniform \(\ell\)-fit requires \(P(\xi)\).
Clear \(P(c)-v\) on the uniform dirty mask by actual
\(d\), producing a genuine grade-three contrast.
It is zero at the entire actual head. Start with that
contrast if \(P(0)=0\), or with its first mark if not.
The first nonzero read is at a nonzero off-mask,
off-head \(x\) with \(P(x)\ne0\), by scalar separation.
The chosen input and its next mark cost at most five,
and \(F_6\) is wholly silent there, so the two true
primitive moments and the omitted root \(F(x)=0\)
give the
[fixed/variable Jacobi factor contradiction](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).
The factor is \(P/X\) when anchored this way, or
\(P\) when starting at the first mark.
Degree zero or one follows by the same two moments
and the positive \(X\,dX\) square.

## 3. A common factor with the affine head coefficient

It remains \(P=RG\) with \(\deg G\le2\) and
\(F=GQ_5\) from the exact identity above.
If \(f_4=4\), the true \(CF_4\subset F_5\)
degree comparison makes \(F_4=U+wP_2\).
In particular \(w,Cw,C^2w\) are all genuinely
through grade four. The true \(dw\in F_6\)
is localized, hence \(U\); this lets one gauge
\(w=0\) on the uniform dirty mask, keeping these
fourth-grade lifts. At all off-mask \(v\)-head
reads \(w=G(c)\) by cancellation of \(R\).

The genuine \(\ell\odot w\in W\) (cost \(1+4+6=11\))
now extends the fit at a possible off-mask \(w\)
peer at \(\xi\). In the localized form its degree-four
coefficient off \(\eta\) matches \(G\) on at least
eight different head labels, hence is identically \(G\).
In the rational form its degree-five coefficient after
dividing by the \(\sigma\)-row matches \((X-\eta)G/\lambda\)
identically. Thus at any \(w\)-active site outside the
mask at \(\xi\) the \(\ell\)-fit supplies \(G(\xi)\).
At other off-mask head sites \(R\ne0\) already gives
the fit, including \(\eta\) since \(\xi\ne\eta\).
Clear \(G(c)-w\) by the actual uniform mask and use the
same first two primitive tests, unmarked first if
\(G(0)=0\), otherwise marked first. The needed marks
of \(w\) are **genuinely grade four** here, so the
inputs cost at most five. Now \(G\mid F\) and the
same omitted Jacobi root excludes the branch.

For \(f_4=3\) the canonical \(w\) is not promoted.
But the genuine contrast \(P(c)-v\), cleared by \(d\),
vanishes on all head reads since \(P(\xi)=0\) also
clears every possible exceptional \(\xi\)-peer.
If \(P(0)=0\), its actual three inputs marked by
\(k=0,1,2\) cost through five and are honest with
strict zero predecessors at the first mismatch,
giving the impossible positive square for \(P/X\)
of degree at most two. If \(P(0)\ne0,\deg P\le1\),
the first two positive marks \(k=1,2\) instead
give the same square for \(P\). Thus only the
\(f_4=3\) guarded affine factor described in the
statement remains. No division by a physical
repeated clock, a stage weight, or \(R(\xi)\)
was used in reaching that guard.

[AffinePoleBudget.lean](AffinePoleBudget.lean)
checks the retained polynomial and actual grade
budgets on all stock Lean versions. The tableau
proof is written and reuses the published exact
Jacobi tests.
