# Shared fixed roots: the inactive measurement and the active clean variation

**Results.** In the remaining real nineteen-stage two-layer
late-surplus \((2,3)\) chart, the marker is [genuinely
linear](../erk12-late-surplus-two-three-nonconstant-marker/README.md).
Suppose it shares a fixed root \(\xi\) with \(F=XD_5\).

* If \(\xi\) is **inactive**, all the [pooled reciprocal
  conclusions](../erk12-late-surplus-two-three-pooled-reciprocal/README.md)
  still hold, including the formulas at fixed half and double.
  The shared root cannot be the reverse half, double, or either
  of the first two new scored labels.
* If \(\xi\) is **active**, its excess variation occurs on its
  **clean** representatives: the restrictions of the actual
  compensated ordinary score \(B\) and reverse head \(g\) to
  these clean representatives are independent, and there are
  at least two different clean \(w\)-values. A variation confined
  to a dirty block cannot witness an active shared fixed root.
  The preceding pooled measurements remain valid at each
  measured clock different from \(\xi\), with the Cauchy
  numerator adjusted below.
* If the active shared root and reverse double are both the
  forward origin, the number of clean zero stages is exactly
  three or four according as the first reverse defect is not,
  or is, supported there. The value of \(\lambda\) at this
  exceptional double is still determined by the clean hull,
  this time through a **head-weighted** pool.

These are necessary original-tableau properties, not a global
bound or a complete exclusion of shared roots.

## 1. Identify the correct simple Cauchy denominator

Let \(\varepsilon=1\) for an active shared root
(\(w^\xi\notin U^\xi\)) and \(\varepsilon=0\) otherwise. Write
\(Q_*(X)=X-\xi\), and \(H\) for the monic hull of all distinct
nonterminal clean labels. The [clean-residue classification](../erk12-late-surplus-two-layer-clean-poles-and-repeats/README.md)
gives \(\deg H=11-\varepsilon\). The monic product \(G
B_{\mathcal N}\) in the [exact Cauchy formulas](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
is \(Q_*^\varepsilon H\): the effective and fixed shared lists
overlap precisely at \(\xi\) if it is active. With consistently
scaled \(T_*,\nu\ne0\) (only \(\nu\) is asserted to be a
nonzero scalar), the nonterminal ordinary and reverse-head rows are
\[
 \frac{A_H}{H},\quad \frac{\nu Q_*^{1-\varepsilon}}{H},
 \qquad
 A_H=\frac{LH+T_*Q_*^{\,2-\varepsilon}}{F}.
\]
Thus on an active shared fibre the \(g\)-pool is
\(S_\xi=\nu/H'(\xi)\ne0\); on an inactive shared fibre it
is zero. These identities retain the literal terminal separately.

## 2. Inactivity still leaves exactly two surplus rows

On an inactive shared root \(w^\xi\in U^\xi\); its reads are
constant separately on each dirty status and zero on the cleans.
All other matched pairs are already constant by the marker.
There are eleven distinct clean labels and five dirty-status
representatives, hence exactly two excess nonterminal positions.
Every use of the physical multiplicity and pooling arguments in
the [three-score theorem](../erk12-late-surplus-two-three-three-measured-ratios/README.md)
and [pooled double proof, §1](../erk12-late-surplus-two-three-pooled-reciprocal/README.md)
therefore applies unchanged **before** any division by a pooled
score.

In particular actual \(u,a,b\) have their full individual
nonzero \(g\)-read as the pool and cannot equal \(\xi\).
The double \(v\) satisfies \(B_{(v)}=\lambda g_{(v)}\).
But the rational ordinary correction
\(T_*Q_*^2/(F H)\) has no pole at an inactive \(\xi\):
its numerator vanishes to at least order two while \(F,H\)
each have a simple zero. The nonterminal ordinary pool there
is **exactly** the positive fixed Lobatto mass \(\omega_\xi\).
The compensated \(B\) has that same pool. Hence \(v=\xi\)
would contradict the pooled doubled identity. As \(Q_*\) does
not vanish at any of the four measured labels, all divisions
in the pooled reciprocal and partner formulas are now justified.
At the shared root itself one clean row bears \(B=\omega_\xi\)
and \(g=0\): away from \(\eta,v\) it is unique, and at
\(\eta\ne v\) the only possible extra clean peer is physical18
with \(B_{18}=g_{18}=0\). This score cannot be mistaken for one
of the first three distinct nonzero measured head scores.

## 3. An active shared root needs two genuinely different clean measurements

Keep the *original* (not necessarily monic) marker \(Q\),
\(F(c)=e_{19}+u_0+w Q(c)\), and put
\(w_* = F'(\xi)/Q'(\xi)\ne0\), the continuous scalar value
of \(F/Q\) at the simple shared root. Take residues of the
true Cauchy identities
\[
        FS=QM,\qquad F(B_{\rm ord}-B_{\rm Lob})=TQS
\]
at \(\xi\), **after canceling only the common polynomial root**.
Together with the original \(b w^\xi=T(\xi)S_\xi\) they give
\[
 M_\xi=w_* S_\xi,\qquad
 b_{(\xi)}=\omega_\xi+[T(\xi)/w_*]S_\xi .
\]
The first quantity is the pooled \(g w\); it receives nothing
from any dirty block by the clean-residue theorem.

The same dirty terms can be removed from the ordinary identities.
The pointwise restriction of \(b\) to each dirty block is a
multiple of \(h\), which kills the true \(w\). Also each dirty
block contributes zero to \(h w\): away from the support of \(h\)
this is automatic, and at its support use the true
\(h(d_f w)=h(v_f w)=0\). They are paid by grades seven and
eight and \(h\in\operatorname{Ann}E_9\); only one \(d_f\)-block
and at most one \(v_f\)-block occur on that single clock and
their own amplitudes are nonzero. Finally \(h\) sums to zero
separately on each status. Thus replacing \(b\) by the
compensated \(B=b+\alpha h\) changes neither ordinary clean
pool, weighted or unweighted, at \(\xi\).

Consequently, with every sum here restricted to the *clean*
representatives of \(\xi\),
\[
 \det\begin{pmatrix}
       \sum B_i & \sum B_i w_i\\
       \sum g_i & \sum g_i w_i
      \end{pmatrix}
   = \det\begin{pmatrix}
       \omega_\xi+T(\xi)S_\xi/w_* & T(\xi)S_\xi\\
       S_\xi & w_*S_\xi
     \end{pmatrix}
   = w_*\omega_\xi S_\xi\ne0 .
\]
This gives both the asserted independent physical score
restrictions and the nonconstant clean head. In particular the
one extra position needed by activity is a clean duplication
at \(\xi\), not merely a possible dirty duplication.

There is a useful precise local budget. At a nonterminal label
\(j\), let \(p_j\) be the number of physical coordinates in
excess of one for each represented dirty status and one for the
clean status if present. The dimension of the invariant annihilator
supported on that label is
\[
              p_j-\varepsilon\,\mathbf1_{j=\xi}.
\]
Indeed the local features are the scalar constant, the represented
dirty indicators and the head; its clock mark has the same local
direction. Away from an active shared root the head is already
constant on each status. At an active shared root its variation
on the clean status adds exactly one dimension. The terminal
coordinate is already separated by \(e_{19}\in E_6\), and
a local annihilator extends by zero to the invariant \(K\).
These local dimensions sum to two. Thus all arguments based on
one or two surplus directions still apply **at each measured
label away from the active shared root**, even when one of the
other labels is \(\xi\): the compulsory clean variation at \(\xi\)
does not spend either of the two invariant directions.
In particular \(u,a,b\ne\xi\) individually carry their measured
\(B,g\) as the full pools, and \(B_{(v)}=\lambda g_{(v)}\)
whenever \(v\ne\xi\). In the active case the proper \(g\)-pool
numerator for these formulas is the constant \(\nu\), not
\(\nu Q_*\).

## 4. An active shared origin can calibrate a doubled zero

Suppose now \(v=\xi=0\) is active, so \(u=1/2\). All dirty
clocks in this remaining inlet are nonzero. Accordingly the
only status at zero is clean, and the dimension of its invariant
annihilator is the number of its nonterminal representatives
minus two. If \(\eta\ne0\), only \(Z\) is supported there;
if \(\eta=0\), both \(h,Z\) are. This gives exactly three or
four zero rows, respectively. The three are necessarily the
literal origin 1 and the two measured doubles \(i,k\); the
fourth, when present, is physical18. The reverse ordering
makes the marked indices distinct, as in the multiplicity proof.

At \(i,k\) we know \(B=\lambda g+Z\); at 18 all three vanish,
if it is present. Only physical 1 could contribute to the
failure of this individual formula on this fibre, but its
true forward head value is \(w_1=0\). Thus
\(\sum B_j w_j=\lambda\sum g_j w_j\), since \(Z\) kills \(w\).
By §3 these sums are \(T(0)S_0\) and \(w_* S_0\) with the
second nonzero. Therefore
\[
          \lambda=T(0)/w_* = T_*(0)/(\nu F'(0))
                            \qquad (Q_*(X)=X).
\]
The last equality uses the consistent scaling in §1:
if \(Q=q_0X\) and the unscaled Cauchy constant is \(\nu_0\),
then \(\nu=\nu_0 q_0,\ T_*=\nu_0 q_0^2T\).
The measured half is away from zero and gives
\(\nu=-A_H(1/2)/4\), so \(\lambda\) is prescribed by the hull
even though **both the double and the half are fixed roots of
\(F\)**. An unweighted ordinary ratio at the shared zero
would not give this coefficient.

The checker exercises the two distinct simple-denominator
identities on formal residue fixtures, at both the zero and
interior shared roots. The fixtures are not tableaux. No
native Lean or new unrestricted bound is asserted.
