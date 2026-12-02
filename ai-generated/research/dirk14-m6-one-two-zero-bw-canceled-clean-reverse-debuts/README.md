# Original real DIRK14 M6 (1,2): canceled clean labels miss the first five true reverse debuts

**Exact scope.** Take an original real ordinary width-19 order-14
DIRK, full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
\((k,z)=(1,2)\), nonzero numerical \(q\) pool, zero ordinary \(bw\)
pools, and true nonlocal reflected cubic \(d\). Assume either
\(f_5=4\) or a genuine grade-four head with fixed-grid **raw**
ordinary support. Here \(J_*=\gcd(G,S)\) is monic, \(h=\deg J_*\)
and \(\theta\) is the numeric forward clock of the single reverse
core. Every ordinary clock in this statement is an actual weighted
debut in physical reverse order, not the eigenvalue order or the
order of a folded tableau.

A root of \(J_*\) cannot debut among the first five distinct
nonzero inverse weighted clocks unless it is \(\theta\). In
particular when \(h=3\), the sole \(\theta\) must be a canceled
label among those first five, along with all four uncanceled
nonterminal grid labels; the two other canceled labels are
the last two distinct inverse weighted debuts. We additionally
exclude a resolved singleton at \(\theta\) and force genuine
physical straddling for a doubled clean class, under the raw
cleanliness assumptions stated below. This uses neither an
anchored forward contrast nor a fourth-grade head in the
saturated case. It is not a complete \(h=3\) exclusion or an
unrestricted lower-bound result.

## 1. A clean raw at a canceled clock is really silent on d when its selector is available

Use the [saturated signed fit](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md)
with \(H=w\in F_5\), or the
[true grade-four fit](../dirk14-m6-one-two-zero-bw-nonlocal-unsaturated-escaping-fit-exit/README.md)
with genuine \(H=w+u_H\in F_4\), \(u_H\in U_f\). Both give
the actual necessary signed equations
\[
 f\mu_d+u\mu_{dH}=0,\quad u\mu_{dH^2}+f\mu_{dH}=0,\quad
 f=G/J_*,\quad u=S/J_* ,
\]
zero pooled \(d\) at each unheaded root of \(J_*\), and
\(f,u,\mu_{dH}\ne0\) at all eight head labels.
The exact numerical ordinary masses are the positive fixed
Lobatto masses on \(\Lambda=\{0,1\}\cup D^{-1}(0)\)
with \(D=L_7'/56\). Saturation and \(bF_5=0\) give the
claimed raw support and cleanliness automatically. Without
saturation, **raw** ordinary support on \(\Lambda\) is an
extra hypothesis, not inferred from numerical pools. Outside
\(\theta\) raw ordinary multiplication by \(U_f,w\)
is zero because \(bU_f,bw\in U_r\) have support only at
\(\theta\).

At a canceled label \(t\in J_*^{-1}(0)\) suppose the relevant
ordinary support is clean and a selector \(\chi\) belongs
to the actual local trace \(V|_t=(\operatorname{Ann}U_r)|_t\).
We use either its literal ordinary-live raw indicator, or the
indicator of the entire clean live coordinate class (including
any weight-zero raw copy there). In both cases \(\chi H=0\)
and \(\chi\) has value one on every ordinary-live raw at that
label. The kernel of evaluation on these clean rows in the
local trace is precisely \(U_f|_t+\mathbb R H_t\), by the true
generators \(1,U_f,H\). Write \(1-\chi=v_0+\alpha H_t\)
in that local trace. If unheaded, it is already local \(U_f\);
then \(d(\chi)=\mu_d(t)=0\). If headed, pairing with the raw
\(dH\) gives \(\mu_{dH}=\alpha\mu_{dH^2}\), since
the local \(v_0\in U_f\) is paid at actual grade at most five
in saturation and six otherwise, and its product by \(H\)
has grade at most ten. Thus \(\alpha=-u(t)/f(t)\) by the
true second fit. The first fit gives
\[
             d(\chi)=\mu_d(t)-\alpha\mu_{dH}(t)=0 .
\]
In both cases \(\chi\in V|_t\) also gives \(U_r(\chi)=0\).
These are reads on the aggregate indicator of actual physical
coordinates. They do not assert separate raw zeros for a class
with two copies.

At \(t\ne\theta\), the local \(V\) is full raw space. There is
exactly one ordinary-live raw row at such a fixed clock from
the zero ordinary Gram reduction (local positive rank one).
It is clean, so \(\chi\) is its literal singleton. At
\(\theta\in J_*^{-1}(0)\), under saturation, if the actual
trace is a coordinate-class algebra, its ordinary form has
exactly one live clean class, with the full fixed mass. There
is at most one physical repeat in a class since the local
annihilator is one-dimensional; if the class is doubled its
two rows are retained for all subsequent statements. In the
unsaturated variant the same claims at \(\theta\) are used
only if all ordinary-live raw rows there are known clean;
the fixed positive pools and semidefinite rank-eight form
still apply. When the trace is not a class algebra, two
ordinary-live clean rows would have identical \(1,U_f,H\)
profiles and would give a one-dimensional pair-difference
annihilator, contrary to nonclass. Hence if it is nonclass
and clean, the raw ordinary-live indicator is a singleton.

## 2. All five actual primitive tests use the true signed flags

In actual reverse order let \(Y=1-C\), \(N\) be \(A^{\mathsf T}\)
with reversed indices, and \(v\) be reversed ordinary weights.
The actual seven distinct nonzero weighted numeric labels are
\(\Lambda_{\rm inv}=D^{-1}(0)\cup\{1\}\), since
the six \(D\) roots are reflection-invariant and the raw
ordinary support is fixed. Do not discard rows at inverse
numeric zero or repeated labels. Let \(a_1,\ldots,a_7\) be the
chronological **first distinct nonzero weighted** labels, and
\[
                       p_n(y)=y\prod_{j=1}^{n}(y-a_j),
                           \qquad 1\le n\le5.
\]
For every raw row before the first debut of \(a_{n+1}\), its
whole prefix has literal \(vp_n=0\); all inverse-zero and
the first \(n\) labels are roots, and arbitrary ghosts have
\(v=0\). Hence the actual \(N(vp_n)\) is zero on that entire
prefix. This allows repeats even at a clock whose second
copy is separated from the first.

By the original scalar integration-by-parts reads,
\(N(vp_n)-v I p_n\) is in actual \(M_{n+2}\), with
\(I p(y)=\int_0^y p(s)\,ds\). At \(n=5\) use the true
terminal-zero space \(M_7^0\): both the actual reverse first
row and primitive at inverse zero vanish there. The true
sequence is
\[
 \mathbb R d,\quad dP_1,\quad dP_2,\quad
                 U_r+dP_3,\quad U_r+dP_4
\]
for \(n=1,\ldots,5\). These are the original nonlocal flags
and all pairings are actual. No surplus direction of \(E_8\)
has been identified with a numerical vector.

Each \(I p_n(a_j)\) with \(j\le n\) is nonzero. The exact
replay checks all choices of its marked evaluation label and
the other \(n-1\) labels at three complete split primes; the
other labels are unordered because only their product
appears. The numbers checked per prime are
\(7,42,105,140,105\) respectively. At an early singleton
clean canceled debut (\(t=1-a_j\)), the true discrepancy
pairing on the marked row is zero by §1 whenever its literal
selector has paid \(d,U_r\) zero. This would force
\(v_i I p_j(a_j)=0\) at its actual nonzero ordinary weight,
contradiction. Thus no canceled \(t\ne\theta\), and no
available clean singleton at \(\theta\), can be among the
first five.

## 3. The h=3 tail and the actual additional raw constraints

There are seven nonterminal fixed forward labels and exactly
\(h\) canceled ones (all are roots of \(G\) and none is the
literal terminal numeric \(1\)). When \(h=3\), some canceled
label must occur in the first five, and it can only be
\(\theta\). The other four are all the uncanceled labels,
and the last two distinct inverse weighted debuts are the
other canceled labels. In particular \(\theta\notin J_*^{-1}(0)\)
is excluded outright, as is an available clean singleton at
\(\theta\) (in saturation automatically clean). If \(h=2\)
and \(\theta\notin J_*^{-1}(0)\) the five uncanceled labels
are exactly those first five; the two canceled labels are
last. These are chronology restrictions, not claims of
monotone numeric order.

At \(h=3\), suppose the actual clean ordinary class at
\(\theta\) is doubled. Take \(p_5\) killing the first five.
If both physical copies of that class were before the sixth
distinct nonzero weighted debut, the true reverse advance
would be zero on both even if one copy has ordinary weight
zero. Its discrepancy paired with their full class indicator
is zero by §1, yet this would force the nonzero fixed
ordinary class mass times \(I p_5(1-\theta)\) to vanish.
Thus the later of the two copies is **strictly after** the
sixth one in original reverse chronology. No row is removed
and the sixth label differs from \(\theta\).

In saturation there is a further restriction when \(\theta\)
is a root of \(J_*/J\) (an extra unheaded cancellation) and
its trace is genuinely not a class algebra. The
[signed-fit packet](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md)
§3 proves \(d|_\theta=0\) literally there. The only ordinary-live
raw at \(\theta\) is clean. Its debut cannot be one of the
first three, whose discrepancy has only \(dP_j\) and no
core; hence it is fourth or fifth when \(h=3\). Take \(p_5\)
again. The actual defect on this entire \(\theta\) block
is a multiple of the single local \(U_r\) axis. Its
coefficient is nonzero by evaluating at the ordinary-live
row (literal advance zero and primitive nonzero). At
any other raw row of this block before the sixth distinct
weighted debut the ordinary weight is zero and the same
literal advance vanishes. Its \(U_r\) coefficient there
must consequently be zero, so **all other actual support of
the reverse axis is after the sixth debut**. If \(\theta=0\)
numeric forward and this nonclass geometry holds, the
ordinary-live row must be the literal first forward row:
it and any other clean raw at zero have identical trace
and would force a class-pair annihilator. Its actual debut
is therefore the last nonzero inverse weighted label,
contradicting the first-five condition. No exclusion of the
general headed nonclass \(\theta\) or valid doubled tail is
claimed here.

For reference, at any nonclass \(\theta\) with its only
ordinary-live raw clean, the \(p_5\) discrepancy is some
fixed combination of the two **actual** restricted signed
rows \(d,U_r\) on that block. It is zero at every ordinary-zero
row before the sixth weighted debut, but nonzero at the
ordinary-live row. This forces its two-coordinate signed
row to be outside the span of all those earlier ghost
rows (in particular their rank is at most one), without
assuming whether an individual \(d\) entry vanishes.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Standard and direct use independent modular versus literal
rational primitive arithmetic, and verify exactly all marked
fixed assignments at primes \(1237,202751,202987\).
At a place above each prime the fixed proper roots are
integral and reduce to six distinct roots, the degree-six
leading coefficient \(429\) and integration denominators
are units, and both inverse endpoints are separate. Thus
exact vanishing of a fixed polynomial primitive would survive
at the appropriate assignment there. No unknown weight,
tap, clock, or eigenline is reduced. No Lean is needed.
