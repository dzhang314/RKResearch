# Original real DIRK14 M5: complete exclusion of (2,2) when every numerical q-pool is zero

**Theorem (scoped).** No real width-19 ordinary order-14
DIRK tableau in the original full-\(E_{11}\) \(M_5\)
double gain \(E_8\to E_9\) has \((k,z)=(2,2)\) and
every numerical \(q\)-pool zero.
The new part excludes the invariant fourth
\(f_4=2,\ F_4=U_f,\ f_5=4\) which remained in the
[escaping chart join](../dirk14-m5-zero-pool-escaping-complete/README.md).
The nonzero-\(q\)-pool \((2,2)\) branch, any other
unresolved rank cell or gain placement, and the
unrestricted real stage interval are not decided.
In particular the real unrestricted interval remains
19–21.

## 1. The invariant fourth has two actual literal masks

Use the genuine original bands from §1 of the
[zero-pool seven-head theorem](../dirk14-m5-two-two-zero-pool-unsaturated-exclusion/README.md),
before its unsaturated specialization. In this cell
\[
 E_8=P_7(c)\oplus U_f\oplus wP_4(c),\qquad
 F_5=U_f+wP_1(c),\quad F_6=U_f+wP_2(c),\quad
 F_7=U_f+wP_3(c).
\]
The true \(F_5\) equality uses \(f_5=4\) and the
backward cap, not an assumed shape of \(E_9\).
There are seven true head labels, exactly the raw
\(q\)-support labels. Their numerical \(qw\)-pools
are all nonzero. The terminal has
\(e_s=G(c)+u_s,\ u_s\in U_f,\ G=xD\).
The numerical ordinary \(b\)-pools are exactly the
eight positive Lobatto masses. Also \(bu\in U_r\)
for every \(u\in U_f\) and **every numerical pool of
\(bw\) vanishes**, since \(bw\in M_6=U_r+qP_2\).
No assertion yet puts \(bw\) itself in \(U_r\) or
gives individual signs for \(b_i\).

For two \(U_f=F_4\) vectors localized to one clock,
the pointwise product is a genuine \(F_8\) vector.
Its terminal value is zero (the actual \(F_4\)
is terminal-zero), so its scalar leakage is zero:
the sole \(F_8\) scalar line is \(H_8=L_6+L_7\),
with nonzero value at the literal terminal, as
paid in the [full fourth paper](../dirk14-m5-two-two-zero-pool-full-fourth-exclusion/README.md).
The degree-four head multiplier then vanishes,
since the product is zero at the other at least
six head labels and \(w\) is locally independent of
the pure core. Thus the product lies in \(U_f\).
Products from different clocks vanish.
The real clock-local core is therefore a
coordinatewise algebra with two independent
literal indicators \(H_1,H_2\): choose a vector
separating all distinct nonzero coordinate
functionals, and interpolate each of its
nonzero values and zero by polynomials vanishing
at zero. The indicators have disjoint physical
supports, one numeric clock each, possibly the
same numerical clock. Both are genuine \(F_4\)
and vanish at both literal endpoints.

The true cubic \(h\in F_3\) is nonzero and belongs
to \(U_f\). The actual product \(hw\) has grade
eight (since \(w\in F_5\)), terminal value zero,
and support on at most two numeric clocks.
Again there is no scalar leakage; its degree-four
head polynomial vanishes on the other at least
five labels, so \(hw\in U_f\).
Since multiplication by \(h\) preserves \(U_f\)
and \(w\perp U_f\) locally over the reals,
\(hw\) is also orthogonal to \(U_f\).
Consequently \(hw=0\).
At least one of the two mask amplitudes of \(h\)
is nonzero. Thus \(w\) is zero on that mask and
can have pointwise overlap with at most one
of the two actual masks. This argument does not
need distinctness of the two mask clocks.

## 2. Matched reverse roof: the scalar endpoint guard really suffices

The causal greedy trace and reverse shear of §§1–2
of the [matched-roof proof](../dirk14-m5-zero-pool-escaping-matched-roof-exclusion/README.md)
apply to the numerical 17-space
\(D_\infty=\operatorname{Ann}U_r\), clock-locally
spanned by \(1,w,U_f\), without saying it equals
any genuine higher grade.
They give \(\pi,E,Q=I-E\pi,N'=\pi NE\),
with \(N'\) causal and all maps respecting
numerical clock. At off-grid clocks the full
unit indicator belongs to \(U_f\) from
\(e_s=G(c)+u_s\), so the entire discarded ordinary
covector there lies in \(U_r\) and \(\beta=\pi b\)
vanishes. At preterminal numeric clock 1 the
indicator \(1_{c=1}-e_s\) is likewise in \(U_f\).
The true \(e_s\in D_\infty\) forces the literal
terminal independent in the greedy trace, with
\(Ae_s=0\), \(q_s=0\) and \(b_s\ne0\).
Hence the sole weighted \(y=0\) is the literal
first reverse terminal with a zero row and \(W_0=0\).

At forward clock zero, that clock's ordinary
functional kills the local pure core, and
\(\sum_{c_i=0} b_iw_i=0\) by the
**numerical** \(bw\)-pool statement in §1.
That is the entire ordinary \(w\)-guard required
here, not \(bw\in U_r\).
The literal first forward evaluation has these
same zero reads and value one on the unit,
because the true first row, clock and all pure
defects vanish there. Thus the ordinary
clock-zero mass is concentrated at that one
retained evaluation, last in reverse. On each
proper grid block the ordinary vector is nonzero
by the positive pooled mass; the same-clock
causal shear consolidates it to its earliest
nonzero retained ordinary source. No weights
are moved to earlier physical rows, and \(Q\)
stays the same raw operator.
This proves exactly one ordinary weighted
retained row per grid clock. Its individual
coefficient after shear need not be positive.

Assume now \(M_4=U_r\).
For \(W=\pi q\), the projected scalar errors
through degree six and the discarded correction
range are the ones in (1) of the
[canonical half-clock proof](../dirk14-m5-offgrid-overlap-complete/README.md).
In particular \(\pi N d=0\) and \(\pi N U_r\)
has rank at most one in \(WP_1\), and
\(N'W\in WP_2\).
The first five proper ordinary coordinates have
\(W\ne0\): if one did not, its anchored ordinary
prefix hull of degree at most six would have
zero actual output but nonzero scalar primitive
by the fixed anchored gate. Thus the full virtual
half-clock argument applies to this bank.
Its arbitrary head-clock result does not require
this actual \(F_4\) to be escaping, literal
ordinary/head classes, or any restriction on
physical head location. The matched fourth
is therefore impossible.
From now on \(M_4\ne U_r\), so
\(M_4\cap U_r=\mathbb R d\) and the actual \(d\)
is node-local (otherwise \(d,Yd\) fill both
two-dimensional spaces).

## 3. All true invariant mask overlaps: local \(Hw\) pays the same unmatched quadratic bank

Suppose a mask \(H\) at clock \(\tau\) overlaps
\(w\). Its \(h\)-amplitude is zero by \(hw=0\),
and the other mask has \(w=0\).
The \(w\)-values on \(H\) vary: local Euclidean
orthogonality gives their raw sum zero and at
least one is nonzero. The true \(Hw\) has grade
nine, from \(F_4\) and \(F_5\), not a
numerical clock closure assumption.

If \(G(\tau)\ne0\), the terminal relation shows
every nonterminal raw row at \(\tau\) is in
one of the two masks. If the clock is numerically
1, keep the literal terminal separately, also
with \(w=0\). Thus \(Hw\) equals exactly the
localized \(w\) at \(\tau\), belongs to \(D_\infty\)
and has nonzero \(q\)-read.
Since actual unmatched \(M_4\) has a nonzero
\(q\)-component, any true \(E_9\cap D_\infty\)
element has zero \(q\)-read. This contradicts
genuine grade nine without supposing
\(E_9=D_\infty\).

Now \(G(\tau)=0\).
The unmasked complement at that clock has
positive pooled ordinary mass: both mask
pool contributions are zero. If its \(w\)
values were all a constant \(s\), then the
numerical \(bw\)-pool, after removing the
two \(bH_i(w)=0\) contributions, would give
\(s\beta_\tau=0\), hence \(s=0\).
This again makes \(Hw\) the entire localized
\(w\), with the same nonzero true \(q\)-read
contradiction. Therefore \(w\) varies on both
the overlap mask \(H\) and on its unmasked
complement. Then \(Hw\) is outside
\(D_\infty\): a local expression
\(A+B w+C_1H_1+C_2H_2\) would require
\(B=1\) on \(H\) and \(B=0\) on the complement
by the respective variations.
The comparison is within a single physical
clock block and preserves any separate
same-clock second mask.
This is a genuine local \(E_9\setminus D_\infty\)
escape, not a claim of nonzero numerical
\(q(Hw)\) when outside.

Choose \(\ell\in U_r\) detecting this escape
and localize it to \(\tau\) by clock invariance.
It is independent of \(d\), since \(d\) kills
true \(E_{10}\supset E_9\).
Consequently \(\{d,\ell\}\) spans \(U_r\).
This is the reverse requirement of the
[unmatched quadratic classification](../dirk14-m5-zero-pool-escaping-grid-escape-classification/README.md),
now paid by \(Hw\) rather than the escaping
fourth's \(Zv\). There is no use of the latter's
local square or its literal \(E_{10}\) class
conclusion. We spell out the remaining
interface to the early/late replays:

* The ordinary endpoints, proper single-source
  shear and \(\beta\) pools have already been
  paid in §2, independently of matching.
  All supported \(w\) and \(q\)-labels are among
  the seven \(G\)-roots now: any other clock
  would have to be supported on a pure mask
  by the terminal identity, and only the one
  overlapping mask is \(w\)-active, at its
  known fixed \(\tau\). The literal terminal is
  \(w=q=0\).
* Let \(m\in M_4\) lift the actual \(W=\pi q\),
  possible because \(M_4\ne U_r\).
  \(\pi Nd\in\mathbb R W\) from \(Nd\in M_4\).
  Only the extra clock-local \(\ell\) can
  contribute a nonconstant correction in
  \(Q(bp)\). Its actual advance is
  \(N\ell\in M_6\), giving the **whole quadratic
  debit** \(-p(1-\tau)W L(Y)\), \(\deg L\le2\).
  The other correction has constant \(W\)
  multiplier, even if the two axes share a clock.
  The true \(Nm\in M_5,\ N(Ym)\in M_6\),
  combined with \(\pi N U_r\subset WP_2\),
  pay both \(N'W,N'(YW)\in WP_2\).
  These are exactly the two genuinely headed
  caps used by the earlier eliminants.
* The intrinsic scalar residuals through degrees
  one/two project zero, degree three constant
  \(W\), and degrees four, five, six in
  \(WP_1,WP_2,WP_3\) by the original true flags;
  the literal zero row pays \(M_7^0\) at the
  last read. Thus the scalar profile and quadratic
  correction are **identical** to §4 of that
  classification. At each first-five proper
  ordinary receiver \(W\ne0\) by the same
  rooted prefix primitive. At the first proper
  \(a\) the two true anchored inputs \(f=y(y-a)\)
  and \(yf\) have prescribed residuals
  \(a^3/6,a^4/12\) after \(B_1=1\).
  The whole quadratic cancels in
  \(\mathcal R[yf]-(1-\tau)\mathcal R[f]\),
  leaving nonzero \(a^3(a-2(1-\tau))/12\).
  Hence there is no \(W\)-live ordinary-silent
  receiver before the second proper and
  the actual \(a\)-source update is causal.

All the guards have been checked without
\(bw\in U_r\), \(E_9=D_\infty\), or the escaping
anatomy. The actual inverse \(\theta=1-\tau\)
is one of the six proper inverse knots or
the value 1 (when \(\tau=0\)), not zero.
The [early three](../dirk14-m5-zero-pool-grid-escape-early-theta-exclusion/README.md)
and [late two-parameter](../dirk14-m5-zero-pool-grid-escape-late-theta-exclusion/README.md)
reverse eliminants therefore cover every possible
placement in this \(Hw\) branch. They depend
only on those paid projected reads and physical
source/clock guards, not on which true product
detected the extra localized axis.
In particular the late denominator-pair exclusions
are the exact same nonzero \(B_i\)'s of real
ordinary receivers, never hypothetical raw weights.
This finishes the invariant overlap case.

## 4. Disjoint invariant case and the complete zero-pool join

If \(w\) is disjoint from both actual literal
masks, the
[fixed forward prefix proof](../dirk14-m5-zero-pool-invariant-fixed-prefix-exclusion/README.md)
applies independently of the reverse fourth.
Its imported linear calculus spends only the
actual flags through \(E_7\).
The only surviving four/five states of the
general linear prefix would be either the
active clock zero at physical retained fourth
(after three proper active grid labels), or a
fifth unequal repeat of the fourth proper
clock. The first is ruled out by the exact
three-column affine comparison on the first
three proper labels; it does not use the
fifth row at all. The repeat is ruled out by
the nonzero \(J[xV_4]\) contact at its fixed
fourth proper clock. The words “active zero”
refer to the physical head-active zero clock,
not the first dormant raw origin, and points
of active zero among the first three were
already excluded in the competing proper
fourth/fifth logic. No division at a possibly
zero head sample occurs.

The invariant fourth is now completely
excluded in this cell by §§2–4.
The preceding [escaping chart join](../dirk14-m5-zero-pool-escaping-complete/README.md)
forces precisely that invariant fourth if
this original \(M_5,(2,2)\) tableau had zero
numerical \(q\)-pools.
This completes the stated **zero-pool** cell.
No step transfers to nonzero pools: both the
numerical ordinary fixed grid and, in the
unmatched bank, the restriction of \(W\) to
the seven fixed inverse labels were essential.

## 5. Reproduce

```sh
bash replay.sh
lean -j1 M5TwoTwoZeroPoolComplete.lean
sha256sum -c SHA256SUMS
```

The runner verifies every direct mathematical
manifest and replays the new fixed-prefix gate
and the canonical and unmatched exact gates
transferred above. All source digests are exact.
The new module checks the local constant and
variation equations and grade arithmetic.
The physical overlap classification and
matched/unmatched interface audit are the
mathematical proof, not a native rooted
tableau end theorem.
