# A noninvariant first eigenline has at most one genuine outside-terminal ERK12 phase

**Result.** Suppose a strict real width-nineteen ordinary rooted
order-twelve tableau has \(f_5=5,\ f_6=7\), nonzero
\(\ell=bA-b(I-C)\) supported at a single numerical clock, and
clock-noninvariant genuine \(L_2\). Write \(D=\operatorname{supp}\ell\)
for its actual physical support. Then \(2\le |D|\le4\), and all
genuine \(E_4\) reads are constant on \(D\). If the original
physical terminal is outside \(D\), the tableau is impossible
unless
\[
  |D|=4,\qquad \dim(F_5+CF_5)=6,\qquad f_4=3 .
\]
In this exception a genuine phase first appears on \(D\) in
grade five, and a genuinely independent phase appears at
grade six. Its only nonunary top-root deficit under the
rank-one reconstruction is a grade-five by grade-six binary
product. The four-coordinate exception and terminal-in-support
cases are **not** excluded. The real interval remains **19–21**.

Use true grade rooted size minus one, \(C=\mathrm{diag}(c)\),
\(Y=I-C\), ordinary output \(b\), genuine numerical and pure
rooms \(E_j,F_j\), and true backward rows \(L_j\) with
\(L_i E_j=0\) if \(i+j\le11\). All fibre restrictions
below retain every physical peer, including zero output
weights.

## 1. The entire localized row space is the actual first line

Real anchored separation through grade six gives
\(\dim E_6=7+f_6=14\), hence \(W=\operatorname{Ann}(E_6)\)
has rank five. Nonalignment and strict genuine backward growth
give \(\dim L_j=j\) through five and \(L_5=W\).
As in the
[minimum backward dispatch](../erk12-nineteen-minimal-sixth-backward-dispatch/README.md#2-invariance-at-genuine-minimum-grade-five-is-impossible),
the genuine lagged gains at \(L_3,L_4,L_5\) rule out an
invariant room there at these ranks: the next rank gain
is at most one for \(L_3,L_4\), and at most two for \(L_5\)
if it is invariant. Their respective physical Hermite gains
are at least two, two and three. This proof did not use
\(f_6=6\); it uses the genuine backward recurrence and
the true ordinary reflected moments. Thus, starting from
the assumed noninvariant \(L_2\),
\[
      L_j=\mathbb R\ell+\rho P_{j-2}(C),\qquad 2\le j\le5
\]
for any genuine \(\rho\in L_2\setminus\mathbb R\ell\).
One does **not** set \(\rho=\ell A\) unless that advance
is known nonzero modulo the first line.

Let \(j=\max D\), and let \(\pi\) retain all coordinates
except \(j\). The same-clock reconstruction \(S\) keeps
each retained coordinate, and its omitted \(j\)-read is
\(-\sum_{i\in D,\ i<j}\ell_i x_i/\ell_j\).
It maps onto \(\ker\ell\), commutes with the actual
clock, and copies \(\mathbf1\) because \(\ell\mathbf1=0\).
Rows aggregate by \(R\mapsto RS\) with kernel
\(\mathbb R\ell\), and \(W\) has image \(zP_3\),
\(z=\rho S\). This rank-four row space is noninvariant:
otherwise its full preimage \(W\) would be invariant
because the kernel is already invariant. Hence it has
at least five distinct \(z\)-active numerical labels.
A nonzero row in \(zP_3\) cannot be supported at just
one clock, since its degree-at-most-three multiplier
would have to vanish on at least four other active
labels. Clock-equivariance of \(S\) now shows that any
original localized row of \(W\) lies in
\(\mathbb R\ell\). This includes all subset-supported
localized rows, not just full fibres.

In particular the actual local image is
\(E_6|_D=(\ell|_D)^\perp\), a hyperplane. For any true
\(u\in E_4\), the original row \(\ell\odot u\) kills
\(E_6\) by the genuine product budget \(1+4+6=11\).
It is localized and hence proportional to \(\ell\).
Every individual \(\ell_i\) in \(D\) is nonzero,
so \(u\) is constant on this entire physical support.

## 2. The real signed Gram leaves just one four-coordinate phase

The [outgoing invariant-intermediate lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
with \(n=6\) forbids any invariant intermediate between
\(F_5,F_6\), since their gain is two, not three. In
particular the genuine spread \(V=F_5+CF_5\) has dimension
six or seven. Its restriction to a single clock equals
that of \(F_5\); scalar polynomial evaluations add just
the constant. Since \(F_6/V\) has dimension at most one,
\(\dim E_5|_D\ge |D|-2\). In full spread this improves
to \(\dim E_5|_D=|D|-1\).

The local \(E_5\) image is totally isotropic for
\[
                    (u,v)\longmapsto\sum_{i\in D}\ell_i u_i v_i
\]
by the genuine budget \(1+5+5=11\). This real diagonal
form is nondegenerate on the physical support; projection
onto either sign summand is injective on an isotropic
subspace. Thus its dimension is at most
\(\lfloor |D|/2\rfloor\). The constant is present and
\(\ell\ne0\), \(\ell\mathbf1=0\), so \(2\le |D|\le4\).
For at most three sites the local \(E_5\) image is exactly
the constants. In full spread the stronger hyperplane
bound forces just two sites, a literal opposite \(\ell\)
pair, not merely two clocks with the same numerical label.

In one-spill with \(f_4=4\), write the genuine one-escape
form from the
[actual overlying spread](../erk12-nineteen-five-pure-localized-spill/README.md)
as \(F_5=U+wP_{r-1}\), \(V=U+wP_r\),
\(\dim U=5-r\), with invariant \(U\). Noninvariance of
\(V\) gives at least \(r+2\) head labels modulo \(U\).
Since \(CF_4\subset F_5\), comparing a member of
\(U+wP_{r-1}\) and its actual clock mark on those labels
removes its highest-degree coefficient. For \(r=1\)
this would give \(F_4=U\), invariant, which is impossible
by the same outgoing lemma with \(n=5\) and gain one.
For \(r\ge2\) the room \(U+wP_{r-2}\) has rank four,
so it is exactly \(F_4\). Its local \(E_4\) span agrees
with \(E_5\) at every clock because both are generated
there by \(1,U,w\). Thus \(E_5|_D\) is constant.
At ordinary order twelve the
[dense quintic surplus and strict earlier growth](../erk-dense-width/README.md)
give \(f_4\ge3\): the actual nonzero quadratic residue
and the strict pure growth through grade four already
give this bound. Since \(f_4\le4\), the only possible
nonconstant \(E_5|_D\) now has four sites, true
one-spill and \(f_4=3\).

For this last case the local ranks through grades
four, five and six are \(1,2,3\). Choose a nonconstant
grade-five local read \(s\); \(E_5|_D=\langle1,s\rangle\).
The paid reads \(\ell \mathbf1=\ell s=\ell s^2=0\)
make the joint kernel of \(\ell,\ell\odot s\) on \(D\)
exactly \(\langle1,s\rangle\): the two rows are independent
because \(s\) varies and every \(\ell_i\ne0\).
Thus \(\ell\odot s\) does not kill \(E_6\).
All lower rooted grades are constant on \(D\) until
grade five, so a genuinely varying grade-five rooted
read can be selected from unary roots (lower-factor
products are constant). At grade six, all nonunary
roots have at most one grade-five factor, with the other
factor necessarily the clock, constant on \(D\). They
give no new local direction. Consequently one can
choose a genuine unary grade-six read \(t\) with
\(\ell(st)\ne0\), witnessed by a genuine grade-eleven
binary rooted sum. The phase that is not paid is not
a hypothetical pairing of abstract numerical columns.

## 3. Exact deletion and the true outside-terminal unary repair

Suppose \(E_5|_D\) is constant, equivalently we are in
one of the excluded rank slices above. In any grade-eleven
nonunary root, at most one advanced factor has grade
above five, and each factor has grade at most ten.
The low factors are constant on \(D\), and the possible
high factor is killed by the true \(\ell E_{10}=0\).
Hence the genuine \(\ell\)-read is zero at every
nonunary top root.

For completeness, in the exceptional phase in §2 this
argument instead leaves only the two larger varying
grades \(5,6\). Two grade-five varying factors leave one
ordinary clock factor, constant on \(D\); their product
is killed by the genuine signed Gram. With three such
factors the grade exceeds eleven. A single varying
factor has grade at most ten and is killed outright.
This accounts for every possible nonunary deficit and
does not assign a zero read to the \(5,6\) binary test.

Now assume the actual terminal 19 is outside \(D\), so
\(j<19\). Its original weight \(b_{19}\ne0\) by the
[real width-eighteen exclusion](../erk12-eighteen-last-minimum-complete/README.md):
if it were zero, literal strict truncation preserves
ordinary order. Set \(A_0=\pi AS\), \(\bar b=bS\) with
the same \(S,\pi\) as in §1. Each inserted read comes
only from earlier physical stage indices, so \(A_0\)
is strict and keeps the actual retained clocks.
By induction all retained rooted vectors through
grade eleven are the original retained values: at each
advance their genuine children have grade at most ten
and are exactly reconstructed by \(\ell E_{10}=0\).
The scalar difference at the root is exactly
\[
  b\Phi(t)-\bar b\,\pi\Phi(t)
          =(b_j/\ell_j)\,\ell\Phi(t).
\]
When \(E_5|_D\) is constant the only possible deficit is
therefore the actual unary top read
\((b_j/\ell_j)\ell A\Phi(q)\) for a grade-ten child \(q\).

In the last retained physical row add
\[
                     \frac{b_j}{\ell_j b_{19}}\,(\ell A)S .
\]
This is strict because the original \(\ell A\) is supported
strictly before \(j\). It has zero row sum by
\(\ell A\mathbf1=\ell c=0\); \(S\) copies the constant.
The genuine grade-two row \(\ell A\) kills \(E_9\).
Thus all profiles through grade ten stay unchanged,
and no nonunary grade-eleven root changes. At a unary
top root this edit supplies exactly the missing
elementary weight, since its actual grade-ten child
still reconstructs by \(S\). This produces ordinary
order twelve at real width eighteen, contrary to the
same floor. It is the
[actual late one-row repair](../erk12-nineteen-minimal-sixth-invariant-second-top-root-repair/README.md#2-the-eigenrow-repair-needs-only-one-later-living-stage)
with its product premise proved here without invariant \(L_2\).
No zero score at the removed site, or weighted reverse
tableau, is used. If \(\ell A=0\) no edit is needed.

[FibrePhaseCosts.lean](FibrePhaseCosts.lean) independently
checks the finite rank and genuine grade arithmetic on
the four stock Lean releases. The local real inertia,
actual restriction and rooted repair above are written
arguments, not an end-to-end Lean tableau theorem.
