# Real DIRK14 M6 (1,2): paid one-hole reads erase the latest proper nonclass mask after the clean raw

**Exact scope of the application.** Original real order-14
ordinary DIRK with nineteen physical stages, full \(E_{11}\),
original M6 gain, \((k,z)=(1,2)\), numerical \(bw\) pools
zero, and true \(F_4=U_f\). Use the
[proper nonclass first-clock reduction](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-proper-nonclass-first/README.md),
including its original no-late hypotheses with \(h=e=2\),
actual proper unheaded \(\theta\) distinct from both
shared roots, and paid proper-unit guards.
Its first proper block has one actual ordinary-live
clean raw and two true masks with distinct nonzero \(g\)
values and literal \(b=d^\sharp=0\). The third weighted
proper cut is raw 15. We exclude the case where the
actual clean raw precedes the **last** of the two mask
raws at \(\theta\). The other mask also precedes that
last mask. When **both** masks precede the clean,
the needed causal decoder below is not earned; that
case remains open. No other clean-five or unrestricted
stage bound is claimed.

## 1. A genuine low-budget one-hole read

In the original nineteen coordinates consider any
linear one-hole operation \(\mathcal C\), built from
unary \(A\) and componentwise multiplication by a
fixed **original** rooted forest stage vector of
grade \(h\). Charge one for each \(A\), and \(h\)
for such a multiplier. Fixed real scalar factors
do not change the charge. Let the total charge
be \(r\le5\), and regard
\(\kappa=b\mathcal C\) as a row covector on the hole.

For any original rooted forest \(u\) of grade
\(g\le13-r\), substitute its stage vector in
the hole. Attaching the ordinary output root
yields genuine order at most \(g+r+1\le14\).
This pays its exact elementary-weight coefficient.
In the scalar exact model the forest stage
function is its factorial coefficient times
\(t^g\); unary \(A\) corresponds to \(I\) with
\(If(t)=\int_0^t f(s)\,ds\), and multiplying
by a fixed original forest of grade \(h\)
corresponds to multiplication by its scalar
coefficient times \(t^h\).
The ordinary exact coefficient is obtained by
integrating the resulting function from \(0\) to \(1\).

Evaluate the fixed context backwards on the
constant final integral functional. An \(I\)
operation sends a weight polynomial \(p(t)\) to
\(\int_t^1 p(s)\,ds\), raising its degree by at
most one. A multiplier of grade \(h\) sends
\(p(t)\) to the original exact coefficient times
\(t^h p(t)\), raising degree by at most \(h\).
Thus one fixed polynomial \(p_{\mathcal C}\in P_r\),
independent of the forest placed in the hole,
represents the scalar exact contracted context.
The original \(b p_{\mathcal C}(c)\) pairing with
the same forest \(u\) is likewise exact because
each scalar power is realizable by leaf factors
and total order again is at most \(g+r+1\le14\).
So original rooted order implies
\[
  \kappa-b p_{\mathcal C}(c)\in
        \operatorname{Ann}(E_{13-r})\subseteq
        \operatorname{Ann}(E_8)=M_5=d^\sharp P_2 .
\]
This holds against the complete linear span of
all original forests up to that grade, not
just one special input or a rank alias.
In particular if actual raw \(j\) has \(b_j=0\)
and \(d^\sharp_j=0\), then
\[
                  b\mathcal C(e_j)=0
                   \qquad\text{for every charge }r\le5 .
\]
The direction may feed actual subsequent rows; it
is the paid **contextual read** that vanishes,
not necessarily the physical column.

## 2. Causal deletion where all genuine E7 profiles reconstruct

A general order transfer follows in this exact
\(M_5=d^\sharp P_2\) chart. Suppose actual raw
\(j\) has \(b_j=d^\sharp_j=0\) and that its coordinate
on **every** genuine \(E_7\) profile can be recovered
by one fixed linear combination of strictly earlier
actual coordinates. Let \(T\) literally restrict
to the other eighteen rows, and let \(S\) insert
at \(j\) this earlier-coordinate linear combination.
Then \(TS=1\), \(\Pi=ST\) fixes all original \(E_7\),
and \((\Pi-1)x\in\mathbb R e_j\) for every vector
\(x\), with no assertion that \(\Pi\) preserves
arbitrary products. In particular \(\Pi\mathbf1=\mathbf1\).
Set \(\widetilde A=TAS\) and keep the eighteen
original ordinary entries in \(\widetilde b\);
then \(\widetilde b\,T=b\) exactly.
Any tap from \(j\) into a retained row had row
index strictly greater than \(j\) by triangularity.
It is now replaced by taps from its strictly
earlier reconstruction coordinates, so the
retained array is lower triangular in the original
order. Earlier retained rows acquire no such tap.
The clock vector is \(\widetilde A\mathbf1=T c\).

Here are full error propagation details. For any
original rooted forest expression \(u\), write \(x_u\)
for its original stage vector and \(\widehat x_u\)
for the new stage vector embedded by \(S\).
For a unit, both are exactly the original unit.
For a unary advance the recurrence for the embedded
new value is \(\widehat x_{Au}=\Pi A\widehat x_u\).
For a product \(uv\) it is
\(\widehat x_{uv}=\Pi(\widehat x_u\odot\widehat x_v)\):
indeed the restriction \(T\) (not \(S\) or \(\Pi\))
commutes with pointwise products, and the embedded
new values all belong to the image of \(S\).
Induction using \(\Pi|_{E_7}=1\) gives exact agreement
for all expressions of grade at most seven.

For every \(u\) of grade \(g\le13\), the error
\(\widehat x_u-x_u\) is a linear combination of
vectors \(\mathcal C(e_j)\) with **original**
one-hole contexts of charge at most \(g-8\);
at grades below eight this says simply zero.
For a unary next step, apply the original \(A\)
to each previous context and charge one; the
separate new \((\Pi-1)A\widehat x_u\) contribution
lies on \(e_j\). For a product, either there is
no previous error or at most one factor can
carry one, because two factors of grade at
least eight would already cost sixteen.
Multiply its original context by the unchanged
**original** other factor and charge that factor's
grade. The product of two errors is identically
absent in this range. The new projection
contribution again lies on \(e_j\). Every new
nonzero correction has grade at least eight
by the exact low induction. These statements
earn the charge bound by induction, including
arbitrary nested future applications of the
original \(A\). No actual higher-grade row is
assumed to remain the same, or treated as another
copy of the deleted mask.

Since \(g-8\le5\), §1 shows that the exact
ordinary read of each such error vanishes.
Therefore
\(\widetilde b(\widetilde x_u)=b(\widehat x_u)
=b(x_u)\) for every rooted forest through grade
thirteen, transporting the ordinary order
through fourteen on eighteen retained rows.
No invariance of \(\mathbb R e_j\) under \(A\),
positivity, or coordinate-algebra identity of
the original plane is assumed.

## 3. The actual nonclass chronology earns causal reconstruction

By the pinned original proper nonclass reduction,
the local numerical plane at \(\theta\) is
\(\operatorname{span}(1,g)\) on three actual raws,
with the clean \(g=0\), distinct nonzero masks,
and both masks \(b=d^\sharp=0\) literally.
Every actual \(E_7\) restriction lies in that plane:
the local \(\ell\) spans the annihilator of
\(1,g\) and \(\ell\in\operatorname{Ann}E_7\).
Let \(j\) be the last mask in forward order.
Under the stated chronology both the other mask
\(m\) and the actual clean \(p\) are strictly earlier.
The required fixed decoder is
\[
   x_j=(1-g_j/g_m)x_p+(g_j/g_m)x_m ,
\]
valid for all functions in that two-dimensional
plane, since \(g_m\ne0\). Its coefficients need
not have the same sign. The fact that \(g^2\)
is a truly new grade-eight direction causes no
gap: its possible error is precisely first
paid at grade eight as §2 requires.

The resulting real eighteen-stage order-fourteen
lower triangle contradicts the direct pinned
[unconditional DIRK14 stage theorem](../../lean/DIRK-ORDER-FOURTEEN.md),
RKCert.Paired.dirk_order14_charZero_field.
It has no chart assumptions on this retained
tableau. This excludes only the stated late-mask
proper nonclass chronology. If both masks are
strictly earlier than the clean, this proof
does not replace the future clean with an
earlier coordinate or erase the problematic
intermediate actual taps.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes verify the actual floor source and
replay the scoped proper nonclass proof. The new
small exact controls verify the continuous
one-hole polynomial read for every primitive and
monomial multiplication grade through cost five,
not a numerical tableau or a substitute for the
actual original-stage error induction.
