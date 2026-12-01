# Original real DIRK14 M6: the zero-reverse two-forward zero-pool branch is impossible

**Exact scope.** Real ordinary order-14 lower triangular
RK of width 19, full E11, original M6 gain E7 to E8,
k=0,z=2, and all numerical q pools zero. We exclude
this branch for both constant and affine actual D3
multiplier. The nonzero-q-pool k=0,z=2 cell and all
remaining M6 dimensions are not covered. This is
not an unrestricted stage-bound change.

Use the [original M6 low flags](../dirk14-m6-original-low-core-exits/README.md).
The actual scalar moments are true through thirteen;
the literal terminal coordinate is at 1, Ae_s=0,
q_s=0. The canonical numerical trace is the full
physical 19-space when k=0. Here

    F4 ⊂ U_f+R w,  F6=U_f+wP2,  F7=U_f+wP3,
    M6=qP4,       M7^0=qP5,      d=D3=qL_r(c),

where L_r is nonzero of degree at most one by the
true low backward cap. In particular **d** annihilates
E10. No pointwise zero for the signed numerical q
measure is substituted for the physical q.

## 1. Exact raw occupancy and the two literal masks

Every numerically localized nonzero q restriction
has nonzero (qw) pool: it has zero unit read by the
premise and zero U_f read because U_f is invariant
and in true E6. If its w read were zero it would kill
the full local trace (1,w,U_f), impossible at k=0.
The genuine qw moments through degree seven then
force at least nine distinct such labels. The
terminal hatted form e_s=G(c)+u_s+w S(c) with
G=xD, deg S<=3 gives S=0 by the local q reads at
those labels (q_s=0). Every q-live label outside
the seven roots of G requires a separate nonzero
clock-local piece of u_s: on each such actual
nonterminal row u_s=−G(c). This includes a
preterminal block at numerical clock 1, if any.
There are at most two such labels by dim U_f=2.
Thus exactly nine q-supported labels occur, all
seven G-roots and two further distinct labels.

Each q-supported label requires at least two
raw nonzero q entries, because its pool is zero.
There are 19 physical rows and q_s=0. Hence there
are exactly eighteen raw q-live rows, exactly two
at each of the nine labels, and the only q-silent
row is the literal terminal. There is no other
unmeasured or undefined clock row. At each of the
two extra labels r, the local u_s is −G(r) times
the **full nonterminal unit** at that clock,
since S=0; the literal terminal is subtracted
if it is a numeric repeat at 1. Thus the actual
U_f is spanned by these two literal indicators.
The raw w values differ on the q-live pair in each
of the nine blocks because its q-sum is zero but
its qw-sum is not.

## 2. Genuine F7 refund prevents an escaping fourth

The true forward cubic h=Ac²−c³/3 is nonzero
and lies in U_f (original f3=1 and the bound
F3⊂U_f at z=2). The actual signed product d h
belongs to M6=qP4: d kills E10, and h costs three
when testing a genuine E7 vector. Its support
can occur only on the two mask clocks, so its
quartic multiplier vanishes at the other at least
seven actual q-support labels. Thus d h=0
pointwise. A nonzero constant L_r is now impossible,
because the true h is nonzero and every mask row
is q-live. For affine L_r, h must be a nonzero
multiple of the mask H_ρ at its root ρ; let H_u
be the other literal mask, u!=ρ.

For any genuine f∈F4, the product h f is genuine
F7, supported only at ρ. In the true F7 band
its w multiplier has degree at most three and
vanishes on all the other at least eight head
labels (their nonzero qw pools imply actual head
support; w is orthogonal to the clock-local core).
Thus h f is in U_f, and restricted to ρ it is
constant on H_ρ. But f∈U_f+Rw, and w has two
different raw values on that full mask. Since
h is nonzero constant on both, any nonzero w
coefficient of f would make h f vary. Hence
every actual f∈F4 is in U_f. The original strict
pure growth gives dim F4>=2, so F4=U_f exactly.

Now H_u is a genuine grade-four input and w a
genuine grade-six input, irrespective of f5.
Their physical coordinatewise product H_u w is
genuine **grade ten** and is annihilated by d.
Its actual signed value is
L_r(u) (qw)_u, which is nonzero because u!=ρ
and this is the full nonterminal u-block.
A possible literal terminal at the same numeric
clock contributes q_s=0. This contradiction
excludes the entire stated zero-pool cell.

## Replay

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The verifier pins the original numerical and signed
grade premises. This new occupancy/product proof
does not use a finite arithmetic elimination or
new Lean module.
