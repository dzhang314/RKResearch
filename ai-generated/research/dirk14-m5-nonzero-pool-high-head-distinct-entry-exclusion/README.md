# Real original DIRK14 M5 nonzero pools: distinct clean/head entrance and the unique possible simultaneous chronology

**Scope.** Assume the hypotheses and numerical consequences of the
[eleven-head high-\(\gamma\) packet](../dirk14-m5-nonzero-pool-high-head-fixed-clean-exclusion/README.md):
real order 14, ordinary DIRK width 19, full \(E_{11}\), the original
\(M_5\) double gain, \((k,z)=(2,2)\), saturated \(f_5=4\), nonzero
numerical \(q\)-pools, \(\gamma\ne0\) and \(F_4\ne U_f\).
The same notation \(U_f,U_r,D_\infty,w,v,S,P,G,H_8\) is used.
Actual numerical pools are distinguished from raw signed entries.

There is no such tableau if the normalized clean and head
functionals have distinct first chronological carriers at both
proper scalar clocks (where both occur). This does **not**
assume pointwise disjointness on the entire physical bank.
Any remaining tableau has \(f_4=2\), one actual overlap clock
\(\tau\), and a simultaneous clean/head entrance there.
Furthermore, its other proper clean \(a\) precedes the clean
carrier at \(\tau\), and the earlier mixed carrier at \(\tau\)
precedes \(a\), all strictly in actual carrier order. The
last chronology is not excluded here.

The invariant \(F_4=U_f\) fork, \(\gamma=0\), unsaturated
\(f_5=3\), and the unrestricted stage bound are not addressed.

## 1. Actual local evaluation covectors, including repeated endpoints

By the two preceding packets, \(S\) is cubic with simple fixed
roots \(0,a,\tau\), \(P=-G/S\) is the complementary nonzero
quartic, and \(P\) is nonzero on those three roots and at 1.
The eleven nonzero \(Q\)-pools, eleven nonzero \(V\)-pools
and eleven actual head labels have the same support:
\(\mathcal C_V=P\mathcal C_Q\) is an identity with nonzero
residues at every \(Q\)-pole and none at the roots of \(P\).
At each such head label \(r\) take the normalized
**physical covector**
\[
                 t_H=q|_r/Q_r .
\]
Since \(q|_r\) annihilates \(U_f\), its reads on
\((\mathbf1,w,U_f)\) are \((1,P(r),0)\).
In particular \(t_H(v)=P(r)\), even with pointwise overlap.
These are evaluations of the local numerical trace, not
asserted raw singleton values.

At a root of \(S\), use the genuinely local functional
\(t_C=\lambda_r/[P(r)L_r]\) in §1 of the high-head packet.
Its reads are \((1,0,0)\), so \(t_C,t_H\) are independent
where both occur. The three \(S\)-root scalar directions and
the literal terminal scalar are all the scalar axes.
On any other local block there is at most the one active
\(t_H\), in addition to its possible pure-core dimensions.
At clock zero the clean covector is the literal first raw
evaluation: it has the same unit, head and pure reads, hence
agrees on the local numerical trace. If zero also has a head,
its \(t_H\) must enter strictly later because \(w\) is zero at
the literal first stage.

At clock 1 take the clean covector to be the literal terminal
evaluation, which kills all the local pure directions and reads
\(e_s\) to one. Here \(q_s=0\) from the original reverse flag,
so \(t_H\), if present, is spanned by preterminal physical
evaluations; it reads \(e_s\) to zero. The terminal is the
first carrier of its own covector since every other physical
evaluation kills the actual \(e_s\in D_\infty\). In particular
a preterminal row at clock 1 is not a terminal-only source.

## 2. Distinct minimal carriers give the full literal terminal proof

In each clock block greedily retain the first independent
physical evaluation functionals in their literal row order.
The first carrier of a specified functional is the earliest
raw prefix at which it enters the local span. At that row
the coefficient of the newest greedy basis vector is nonzero,
so replacing that greedy vector by the functional preserves
all prefix spans. Several replacements at **distinct** carriers
are done in chronological order without changing the minimal
prefix of any other functional. This extends the one-covector
causal procedure in
[the disjoint trace construction](../dirk14-m5-two-two-zero-pool-escaping-disjoint-exclusion/README.md)
§2; no ordinary-pooling assumption from that paper is used.

With distinct carriers at both proper clocks, retain all
four \(t_C\)'s and eleven \(t_H\)'s at their first carriers.
The endpoints were treated above; the other blocks have at most
one active replacement. Within a block the active covectors
are independent by the displayed reads. Their joint kernel in
the dimension-17 \(D_\infty\) is \(U_f\), of dimension two.
Let \(R\) be this retained trace and \(E\) the physical
reconstruction. A raw entry is reconstructed from retained
carriers through that raw row, and a retained output at \(i\)
uses original outputs no later than its carrier. Thus
\(\bar A=RAE\) is lower triangular; in particular it mirrors the
actual primitive and commutator steps through true \(E_8\)
with no asserted \(E_9\) equality. Both maps commute with \(C\)
in the relevant coordinate systems.

Erase the two remaining retained coordinates and lift back
by \(E\), writing \(L_0\) for this linear operation. The
difference \(L_0-I\) has values in \(U_f\subset F_5\);
\(L_0\) commutes with \(C\) and fixes the literal terminal
stage vector \(e_s\). The actual contrast
\(\Theta=L_0(P(c)-v)\) has clean value \(P(r)\), and all
retained head and silent values zero. Therefore
\(C^j\Theta\in E_{4+j}\) for \(j=1,2,3\), with scalar
model \(x^jP\). This uses the true \(v\in F_4\) and the
invariant \(F_5\) correction, not \(\Theta\in E_4\).

Let \(a,b_*\) denote the proper clean clocks in retained
forward order. These hypotheses are exactly those used for
the genuine \(E_5,E_6\) diagonal refunds in §3 of the
high-head packet. More explicitly, the true
\(K_A=CA-AC-A^2\) on \(C\Theta\) is in \(F_7\);
the first clean read at \(a\) kills \(F_7\).
The input before \(a\) is zero, yielding a negative diagonal
square times its nonzero value and hence zero diagonal.
On \(C(C-a)\Theta\) the commutator is in \(F_8\) and
has zero output at \(a\) by causality. Its possible scalar
leakage is only the \(H_8\) line, with \(H_8(a)\ne0\),
and the other pure reads vanish there. Thus that line is
zero and the same pivot argument at \(b_*\) refunds its
diagonal.

In particular the last proof input is still the **original**
stage vector
\[
         C(C-a)(C-b_*)\Theta=P(1)(1-a)(1-b_*)e_s\in E_7 .
 \tag{1}
\]
The product kills the clean anchors \(0,a,b_*\) and every
head and silent coordinate; it is supported only on the
retained terminal unit. Its reconstruction is exactly \(e_s\),
not a numerical pooling identity, because \(e_s\) is already
zero on all earlier retained evaluations. Since the original
matrix has \(Ae_s=0\), the sixth genuine primitive contact
follows in grade eight, without a third commutator or a
grade-nine test. Together with the other five high-head
contacts this gives the same independently checked
six-by-six nonsingularity, contradiction.

## 3. Simultaneous entrance requires a genuine local overlap

At a proper scalar block with pointwise disjoint head and
core, a raw nonzero head evaluation equals \(t_H\):
the actual terminal-zero square from the parent gives
\(w=P(r)\) there, and all pure-core values vanish.
Every other raw evaluation kills \(w\).
Moreover \(\lambda_r=b|_r\odot(P(r)\mathbf1-w)\)
vanishes on raw nonzero head entries, so \(t_C\) is spanned
by the evaluations killing \(w\). Adding the first \(t_H\)
cannot enlarge the span inside the kernel of the \(w\)-read.
Conversely adding a functional killing \(w\) cannot be the
first carrier of \(t_H\) because all raw evaluations with
nonzero \(w\)-read are \(t_H\) itself. Thus the carriers
are distinct at such a block. Since no other simultaneous
entrance remains after §2, there must be a proper \(S\)-root
with literal overlap and both normalized active functionals.

The \(f_4=3\) case of the high-head packet is already
disjoint. For \(f_4=2\) escaping, a true nonzero
\(h=Ac^2-c^3/3\in F_3\subset U_f\) is clock-local:
otherwise \(h,Ch\) would already span \(F_4=U_f\).
Multiplication by \(h\) preserves \(U_f\).
Indeed \(hu'\) for \(u'\in U_f\subset F_5\) and \(hw\)
are actual terminal-zero \(F_8\) products supported on the
one clock of \(h\). Their scalar leakage vanishes at the
literal terminal, and their possible quartic head coefficient
vanishes at the other at least ten heads. Hence these
products lie in \(U_f\). Real orthogonality then gives
\(hw=0\): for each \(u'\in U_f\),
\(\langle hw,u'\rangle=\langle w,hu'\rangle=0\).
As \(U_f\) is clock-invariant and has dimension two, either
all of it is on the clock of \(h\), or its only potentially
overlapping direction is the remaining local line at another
clock. Thus at most one numerical clock can be a genuine
overlap. If \(h^2\) is independent of \(h\), they would
span all of \(U_f\), and \(h^2w=h(hw)=0\) would make it
fully disjoint. Otherwise \(h\) is one nonzero amplitude
on its support, and the second axis can be taken off that
support by subtracting its supported part: multiplication
by the indicator \(h/(\text{nonzero amplitude})\)
preserves \(U_f\); if the second direction were fully
inside its support there would be no overlap. This last
normalization is optional for §4.

Write \(\tau\) for the unique proper simultaneous block,
and \(a\) for the other proper scalar clock. At \(\tau\)
the plane spanned by \(t_C,t_H\) first becomes contained
in the raw-prefix span at the common carrier. Immediately
before it the intersection with that plane has dimension
one (one raw pivot increases dimension by one, and neither
individual covector was yet in the span). Write a generator
of this earlier line as
\(h_*=\mu t_C+\nu t_H\), with \(\mu\nu\ne0\).
Place \(h_*\) at its own earliest carrier, strictly before
the common carrier, and \(t_C\) at that common carrier.
These are legitimate triangular replacements of distinct
greedy pivots. All other active functionals are as before,
and the same erasure has kernel of active reads \(U_f\).
The contrast \(\Theta=L_0(P(c)-v)\) now has one additional
nonzero retained coordinate, \(h_*(\Theta)=\mu P(\tau)\);
its clock is exactly \(\tau\). The true grade statements for
the anchored shifts and the reconstruction of \(e_s\) are
unchanged.

## 4. Both simultaneous timing restrictions are actual

**The simultaneous clean cannot be first proper.** Suppose
the clean carrier at \(\tau\) precedes that at \(a\).
The actual \(\Phi=C(C-\tau)\Theta\in E_6\) is supported
on retained coordinates only at \(a\) and possibly the
literal terminal: its clock factor kills both the mixed
and the clean entry at \(\tau\). Thus \(K_A\Phi\in F_8\)
has zero at the clean \(\tau\), earlier than \(a\), by
causality. The clean read there kills \(U_f,w\) and
\(H_8(\tau)\ne0\). This removes the sole grade-eight scalar
leak, so \(K_A\Phi\) at the first nonzero coordinate \(a\)
is zero. Its actual negative diagonal square times
\(a(a-\tau)P(a)\ne0\) forces zero diagonal. The true
\(E_7\) advance \(A\Phi\) has scalar primitive
\(J[x(x-\tau)P]\) and vanishes at \(a\) by that diagonal.
With \(S=\kappa x(x-a)(x-\tau)\), \(\kappa\ne0\),
this requires \(J[G/(x-a)](a)=0\), contrary to the
first fixed primitive replay below.

**The earlier mixed entry must precede the other clean.**
Now the clean at \(a\) precedes the clean at \(\tau\).
If the carrier of \(h_*\) were later than \(a\), the true
\(C\Theta\in E_5\) would be zero before \(a\) in retained
order (including at the literal origin). Its true
\(F_7\) commutator has zero clean read there, so the same
square refunds the diagonal and the true \(E_6\) advance
requires \(J[xP](a)=0\). In fact
\(xP=-G/[\kappa(x-a)(x-\tau)]\), and the second fixed
primitive replay excludes this. The carriers of \(h_*\)
and the clean at \(a\) cannot tie, since they are raw row
indices at distinct numerical clocks. The necessary strict
order is thus
\[
       \operatorname{carrier}(h_*)\
       <\operatorname{carrier}(t_C\text{ at }a)\
       <\operatorname{carrier}(t_C\text{ at }\tau).
\]
This is exactly the remaining chronology. No grade-nine
scalar refund follows from it.

One additional exact read in this chronology is
\(\bar A_{aa}=J[x(x-\tau)P](a)/[a(a-\tau)P(a)]\ne0\):
\(\Phi=C(C-\tau)\Theta\) starts at \(a\) after it has killed
the earlier mixed entry. This is the true \(E_7\) primitive
on the same nonzero retained input, not a claimed raw diagonal.

## 5. Replay and boundaries

```sh
bash replay.sh
lean -j1 M5HighHeadDistinctEntry.lean
sha256sum -c SHA256SUMS
```

The exact input manifests may be in different checkouts,
using colon-separated `RK_M5_INPUT_ROOTS`. The primitive
replay works with no packages and optionally compares FLINT.
It checks \(D=L_7'/56\), simple complete split at each prime,
exact synthetic division witnesses and two independent
evaluations of each integral. All 30 ordered proper pairs are
included, and the \(H_8\) check remains at all six proper
knots. The fixed denominators (leading coefficient and
integration denominators) are units at the used primes.
Reduction of the complete split algebraic root set therefore
shows nonvanishing for every real ordered pair, without
reducing any tableau parameter or free amplitude. The stock
Lean module checks the scalar identities and fixed products;
physical trace calibration and actual order-grade transfer
are the mathematical proof above.
