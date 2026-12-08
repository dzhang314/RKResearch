# Ordinary head support removes the large complementary dirty census

**Theorem.** Retain the exact original hypotheses and notation of
the [single-clock noncore raw census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-noncore-raw-census/README.md)
in the real width-nineteen aligned full-spread two-escape ERK12
chart. Thus \(h\) has one clock, \(g=hA\), \(d\) is noncore,
\(Bd=\lambda h\), the raw pure kernel is \(v_0P_{m-1}(C)\)
with \(m=5\) or \(4\), and \(D\) is its literal support.
Write
\[
 W=\mathbb Rh\oplus gP_2(C)\oplus\mathbb R\sigma .
\]
Let \(\delta\) measure the complementary rank of \(\sigma|_D\)
modulo \(gP_2|_D\) and \(k\) the number of \(g\)-active
\(D\)-clocks. Then only these two structural forms remain:

* If \(\delta=1\), \(k\le2\), all \(g\odot v_0\) pools
  are zero, and the census has exactly \(m+1\) distinct
  \(D\)-clocks, \(k\) paired active labels and the other
  singleton silent labels. Moreover \(Bw=\eta h+gT_2(c)\)
  with \(T_2\ne0\) of degree at most two. Every \(g\)-active
  raw coordinate away from \(h\)'s clock is at a root of
  \(T_2\).
* If \(\delta=0\), exactly \(m+3\) distinct singleton
  \(D\)-positions occur, all \(g\)-active with nonzero
  \(g_i(v_0)_i\). The fifth complement can and will be chosen
  as the actual ordinary image \(Bw\), giving the exact row
  flag
  \[
                   W=\mathbb Rh\oplus gP_2(C)\oplus\mathbb R Bw.
  \]
  If \(\lambda\ne0\), there are precisely seven nonorigin
  raw physical coordinates, exactly \(D\). If \(\lambda=0\),
  there are eight or nine nonorigin raw coordinates,
  with the extra ninth if and only if \(h\) has a nonorigin
  raw active coordinate. That sole extra is at \(h\)'s clock
  and has \(d=0\). In this entire dense case the genuine
  product has the actual global form
  \[
                       g\odot d=\gamma h+gP(c)+\zeta Bw ,
  \]
  with the original uniform degree-one or degree-two
  forward fit \(P\).

This removes all nonzero-pool \(\delta=1\) alternatives
and the former \(k=3\) paired alternative. It does not
exclude the two remaining forms. Real unrestricted ERK12
stays **19--20**. Written exact rank proof; no new
arithmetic or native Lean certificate.

## Proof

The true head image \(Bw\) belongs to \(W\), and is not
in its invariant line \(\mathbb Rh\) by the
[nonlocalized ordinary image theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-nonlocalized-image/README.md).
In the actual row decomposition write
\(Bw=\eta h+gT_2(c)+\mu\sigma\).
It vanishes on \(D\) because all those literal positions
are raw, and \(h=0\) there. Thus
\[
                 gT_2(c)|_D+\mu\sigma|_D=0 .
\]
If \(\delta=1\), this forces \(\mu=0\).
Then \(T_2\) is a nonzero polynomial, since otherwise
\(Bw\in\mathbb Rh\). Every \(g\)-active \(D\)-clock is
a root of this degree-at-most-two polynomial, giving
\(k\le2\). The former nonzero-pool census required
\(k\ge m+3\), impossible. Only the paired/silent zero
pools alternative of the exact preceding census remains.
Likewise at any other raw physical site away from
\(h\)'s clock, the same global row identity and \(b_i=0\)
give \(g_iT_2(c_i)=0\), proving the extra root restriction.

Now take \(\delta=0\). The noncore census already forces
the dense singleton form with exactly \(m+3\) distinct
active \(D\)-labels. There is a polynomial \(R_2\) of
degree at most two with \(\sigma|_D=(gR_2(c))|_D\),
by definition of \(\delta\).
The displayed equation for the restriction of \(Bw\)
gives \(T_2+\mu R_2=0\) on those \(m+3\ge7\) distinct
labels. It is therefore the identically zero polynomial.
If \(\mu=0\), then \(T_2=0\), which is impossible.
Thus \(\mu\ne0\); replacing the fifth complement by
\(Bw\) gives the asserted direct sum. It does not
replace any actual forward column by a nonpure one.

Let \(\mathcal R\) be the entire nonorigin raw coordinate
plane, of dimension \(r\). Its intersection with \(E_6\)
has exact dimension \(m\): every such vector is pure
by the anchored ordinary Gram, and conversely the
actual ordinary pure kernel \(v_0P_{m-1}(C)\) has support
in \(D\subset\mathcal R\). Thus
\(r=m+\operatorname{rank}W|_\mathcal R\).
In the new exact row decomposition the fifth complement
\(Bw\) vanishes on all of \(\mathcal R\).
The restriction of \(gP_2\) has rank three already on
the dense \(D\), and \(h\) vanishes on \(D\).
If there is any nonzero raw read of \(h\), its row
is independent of those three: no nonzero polynomial
multiplier of \(g\) of degree at most two vanishes
on the \(m+3\) distinct active \(D\)-clocks.
Conversely if \(h\) is zero on the raw plane it adds
no rank. Hence
\[
                 \operatorname{rank}W|_\mathcal R=3+\epsilon,
                 \qquad r=m+3+\epsilon,
\]
where \(\epsilon=1\) precisely when \(h\) has a nonorigin
raw active read, and zero otherwise.

When \(\lambda\ne0\), \(Bd=\lambda h\) makes every
\(h\)-active coordinate living, so \(\epsilon=0,m=4\).
There are exactly seven raw nonorigin sites, all already
in \(D\). When \(\lambda=0\), \(m=5\); the \(D\) support
has eight sites and \(h\odot d=0\), so the possible
ninth raw coordinate is the unique nonorigin raw
\(h\)-active site, at the \(h\)-clock with \(d=0\).
The epsilon and all raw counts above
are explicitly **nonorigin**, so no assertion about
\(b_1\) or a raw origin is needed. The conclusion about
the ninth physical raw site refers only to a
nonorigin raw \(h\)-read.

Finally the true \(g\odot d\in W\) can be represented
in the new direct sum as
\(\gamma h+g\widetilde P_2(c)+\zeta Bw\).
On the dense \(D\) support both \(h,Bw\) are zero,
\(g_i\ne0\) and \(d_i=P(c_i)\) by the actual uniform fit.
There are more than two distinct such labels, so
\(\widetilde P_2=P\) identically.
This proves the global product identity and the
remaining dense structure.
