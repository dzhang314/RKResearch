# Fifteen physical seeds are impossible at reverse rank seven and seven labels

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades (size minus one), with pure/full spaces \(F_j,E_j\)
and original reflected monomial flags \(L_j\). Put
\[
 c=A\mathbf1,\quad y=1-c,\quad N=A^{\mathsf T},\quad
                 s=Nb-yb,\quad d=2N(yb)-y^2b ,
\]
and let \(Y\) multiply pointwise by \(y\). Assume \(f_8=9\),
\(s=0\), \(\dim L_6=7\), exactly seven numerical labels
on the physical \(d_i\ne0\) rows, and exactly fifteen
such physical rows. Assume the extra direction
\[
 L_6=E_8^\perp=D_6+K\ell,\qquad D_j=dK[Y]_{\le j-1}(y)
\]
has a nonzero offseed restriction. Then the chart is
impossible, over every paid field. This is the saturated
\(m=15\) case, not a conclusion about \(m=14\).

## 1. Saturation removes the blind part of the extra row

Use the [original three-clock and pool theorem](../erk16-width25-eighth-nine-rank-seven-offseed-three-clock-floor/README.md).
It gives \(b_t\ne0,\ y_t=d_t=0,\ e_t\in E_8\),
\(f_5=5,\ f_6=6,\ f_7=7\), the actual two single
clock spans, \(L_5=D_5\), and the following true
room and support facts. Put
\[
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\},
 \quad G=S_0\setminus(J\cup\{o,t\}),\quad h=|G| ,
\]
where \(o,t\) are the physical origin and terminal.
Let \(\mathcal H\) be the rank-\(h\) compensated
zero-mass space on \(G\cup\{t\}\), and \(W=F_7+YF_7\).
The original \(bW\) vanishes offseed, \(W\) is uniform
on each seed fibre, and the seed trace of \(W\) is
zero outside the \(r_0\) seed labels active in \(F_5\).
The kernel of that trace lies in \(\mathcal H\).
Thus \(r_0\ge8-h\) and \(\dim W\ge8\).

There are at least eight nonzero \(yb\)-pools by the
paid weighted Cauchy test. The theorem's upper
count is
\[
                  (24-15-h)+(7-r_0)\le8 .
\]
The first term counts possible physical offseed
contributors outside \(G,t\); the second counts
inactive seed labels, because all active seed-only
output pools vanish. Equality is therefore necessary,
so \(r_0=8-h\). Also every available offseed physical
site in \(S_0\setminus(G\cup\{t\})\) gives a nonzero
pool at its own distinct label. These \(J\)-labels
are disjoint from the \(h-1\) inactive seed labels,
each of which must add a separate nonzero seed-only
pool. They may coincide with an **active** seed label.
In particular an offseed origin, if present, belongs
to \(J\); there is no unpaid dead offseed origin in
the equality count.

Since \(\dim W\ge8\), its trace kernel now has
dimension at least \(8-r_0=h\). It is contained
in \(\mathcal H\), hence equals it and
\(\mathcal H\subseteq W\subseteq E_8\).
The extra row annihilates all the literal compensated
columns \(e_g-(b_g/b_t)e_t\), \(g\in G\). Since
\(\ell_t=0\), this gives \(\ell_g=0\) individually.
Thus every offseed entry of \(\ell\) lies in \(J\),
where the pure \(F_7\) reads are zero.

## 2. Earn low original base and marked lifts

The first-fit polynomial space \(\mathcal Q\) from
\(dw=dQ_w(y)\), \(w\in F_5\), is positive by the
[literal offseed fits](../erk16-width25-eighth-nine-literal-offseed-fit/README.md):
the offseed support meets at least three numerical
clocks, and positivity in that proof does not impose
rank six or require a reverse port. Let \(r=\dim\mathcal Q\).
The genuine next trace is \(\mathcal Q+Y\mathcal Q\),
separated through degree six on seven distinct labels.
Its top degree grows, while the pure rank grows only
one, so this next trace has rank \(r+1\). Both original
seed kernels are then the same rank-\((5-r)\) space
\(U\). It is invariant under the actual clock because
the mark preserves zero seed reads and takes \(F_5\)
into \(F_6\). At grade five the
[paid outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
gives \(5-r+3\le6\), so \(r\ge2\).
The same rank argument shows
\[
              \mathcal Q=Q_0K[Y]_{\le r-1},
                              \qquad \deg Q_0\le6-r :
\]
there is only one new, higher-degree marked direction,
so every polynomial of lower degree than the top
in \(\mathcal Q\) marks back into \(\mathcal Q\).
Starting with a least-degree polynomial gives the
consecutive basis by leading-term subtraction.

For the second fit it is useful to keep the
unweighted original output:
\(bw=dB_w(y)\) on \(F_5\). This is true because
\(bF_7\subseteq E_8^\perp\) and its offseed part
vanishes, so \(bF_7\subseteq D_6\). Comparing the
first two literal \(Y\)-marked fits in \(F_6,F_7\)
through degree six yields \(\deg B_w\le3\).
For consecutive members of the first-fit basis,
the \(B\)-partners are corresponding marks by
pointwise comparison on the seven seed labels.
In particular the base partner satisfies
\(\deg B_0\le4-r\).

If \(r\ge4\), then \(Q_0\) and \(P_0=YB_0\) have
degrees at most two and one. Put \(V=ybQ_0(y)-dP_0(y)\).
Its contrast is supported on \(J\).
For \(\deg R\le2\) the original monomial primitive
discrepancy for \(bYRQ_0\) belongs to \(L_5\), because
\(\deg(YRQ_0)\le5\); also \(N(dRP_0)\in L_5\),
since \(\deg(RP_0)\le3\). By \(L_5=D_5\) both
vanish on \(J\). Thus every stopped primitive
of the [paid cubic veto](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements)
is exact. Its separate contrast moments are
\(\sum_i R(y_i)V_i=I_{0,1}(YRQ_0)\), paid for
\(\deg R\le10\) by the ordinary scalar moments
and \(d\in E_{13}^\perp\). These imply at least
two true contrast labels by the weighted Cauchy
test; the two latest distinct labels give the
cubic veto's three and two reverse stops by actual
strictness. Therefore \(r\le3\).

It remains to locate actual low lifts, not just
their fitted polynomials. Since \(YF_4\subseteq F_5\)
and the degree-six comparison is injective, the
trace of \(F_4\) is contained in
\(Q_0K[Y]_{\le r-2}\). Indeed any last multiplier
of degree \(r-1\) would gain an unrepresented
direction on marking. Since \(YF_3\subseteq F_4\),
the same comparison inside this smaller trace
puts the \(F_3\) trace in \(Q_0K[Y]_{\le r-3}\)
when \(r=3\). No comparison through degree seven
on seven nodes is being used.

* If \(r=2\), the original \(F_4\) has nonzero
  seed trace: otherwise \(F_4=U\) has rank three
  and is invariant. The paid **incoming** gain
  from \(F_3\) into that invariant \(F_4\) then
  gives \(f_4\ge f_3+2\ge4\). So \(Q_0\) has an
  actual \(F_4\)-lift \(w_0\).
* If \(r=3\) and \(f_4=4\), the trace of \(F_4\)
  has rank at least \(4-\dim U=2\), and is exactly
  \(Q_0K[Y]_{\le1}\). Thus there are genuine
  \(F_4\)-lifts \(w_0,w_1\) of \(Q_0,YQ_0\).
  If \(f_4=3\), then \(f_3=2\) by the paid pure
  lower ranks and strict growth. If \(F_3\) had
  zero trace it would equal \(U\) and be invariant;
  the outgoing grade-three gain would again force
  \(f_4\ge4\). So \(F_3\) has an actual \(Q_0\)-lift.

## 3. The paid extra-row moments leave no live singleton read

The kernel \(U\) lies in \(\mathcal H\), so
\(h\ge5-r\) and \(r_0=8-h\le3+r\).
The row \(\zeta=\ell\,w_0\) is seed-supported:
\(\ell\) vanishes outside the seeds and \(J\),
and every such pure lift is zero on \(J\).
Its values on the seed fibres can be pooled using
the common actual \(Q_0\)-read there. The active
labels are exactly those with \(Q_0\ne0\), by
the consecutive basis.

For \(r=2\) the actual \(F_4\)-lift gives the five
moments \(\sum_i \zeta_i y_i^k=0\) for \(0\le k\le4\),
since the test \(w_0 y^k\) is in \(E_8\).
Here \(r_0\le5\). For \(r=3\) we need and have six
moments through \(k=5\), since \(r_0\le6\).
An actual \(F_3\)-lift pays all six directly.
In the \(F_4\)-pair case, the first five moments
come from \(w_0\). The actual marked lift \(w_1\)
has the same \(YQ_0\)-read on each seed and is
also zero on \(J\); since \(\ell\) is zero elsewhere,
\(\ell w_1=Y\ell w_0\) on the entire tableau.
Its fourth scalar moment pays the sixth moment
of \(\ell w_0\). This is a genuine grade-four
marked lift, not an extra unlicensed \(Y\)-step.

Interpolation on the \(r_0\) active labels therefore
kills each separate \(\zeta\)-pool. As \(Q_0(\alpha)\ne0\)
there, each **seed-only** \(\ell\)-pool at an active
label is zero. The remaining pooled contributions
of \(\ell\) lie on the \(h-1\) inactive seed labels
and the distinct \(J\)-labels, together exactly
eight numerical values by saturation. The ordinary
scalar moments of \(\ell\) through degree eight
kill every such pool. Each \(J\)-label has just one
physical \(J\)-site, no inactive seed contribution,
and zero aggregate active seed contribution, even
if the label is shared with actual active seeds.
Hence the individual \(\ell\)-entry at every
\(J\)-site vanishes. This contradicts its nonzero
offseed restriction and proves the claim.
