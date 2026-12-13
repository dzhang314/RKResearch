# Independent proper core restrictions in the hidden moving-\(q\) DIRK14 chart

**Exact scope.** Retain the original real ordinary
order-fourteen width-twenty hidden moving-\(q\) chart:
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal invariant \(U=\mathbb R u\subset M_4\) at one
proper forward clock \(\tau\ne0,1\), true \(M_2=\mathbb Rq\)
with \(q\notin U\), and \(g|_H=0\) on the off-core
support \(H=\{i:c_i\ne\tau,\ q_i\ne0\}\).
Assume the actual restriction \(q_\tau=q|_\tau\),
extended by zero, is independent of \(u\).
Here the already
[excluded zero ordinary mass](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-mass/README.md)
leaves \(K\ne0\). The separate cuts below exclude
every zero signed core pool, and exclude three
actual core raws with nonzero signed core pool.
Only a nonzero signed \(q_\tau\) pool with at least
four core raws is left by these cuts.

## 1. True local subspace and pointwise marks

Write \(\mathcal T=\{i:c_i=\tau\}\) for the entire
actual core fibre, \(t_\tau=|\mathcal T|\), and
\(Q_\tau=\sum_{\mathcal T} q_i\), the numerical
signed pool. From the
[hidden local-rank proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-rank/README.md)
and the mass proof take the actual quartic
\(v\in F_4\), its nonzero polynomial \(P\in\mathcal P_4\)
on \(H\), and \(m_\tau=(P(c)-v)|_\tau\) extended by zero.
Then \(m_\tau\in E_7\), \(K=b^{\mathsf T}m_\tau\),
and \(b\odot v=\alpha_b u+qT(C)\), \(\deg T\le2\).
The \(E_7\) subspace supported on \(\mathcal T\) is
exactly
\[
          V_\tau=(\operatorname{span}(u,q_\tau))^\perp
                        \quad\text{on \(\mathcal T\)},
              \qquad \dim V_\tau=t_\tau-2 .
\]
This follows from the actual
\(M_6=U\oplus q\mathcal P_4(C)\), without assuming
that either generator vanishes on any core raw.

The genuine \(4+7=11\) pairing also gives
\(q\odot v=\alpha_q u+q P(C)\) as a full physical
covector, not just on \(H\): its grade-six cyclic
polynomial has degree at most four and must equal
\(P\) on every \(H\) clock. There are at least six
such distinct clocks, so this polynomial is unique.
In particular the actual pointwise local relation is
\[
                        q_\tau\odot m_\tau=-\alpha_q u .
 \tag{1}
\]
Thus a nonzero constant \(m_\tau\) on the whole
core is impossible under independence.
The other true local identity is
\[
                         K=P(\tau)B_\tau-T(\tau)Q_\tau,
                 \qquad B_\tau=\sum_{\mathcal T}b_i .
 \tag{2}
\]

## 2. Zero signed core pool, unrestricted raw positions

Suppose \(Q_\tau=0\). The hidden local-rank result
earns some nonzero \(q\)-pool, at least thirteen
live numerical pools by the true degree-eleven
signed moments, and the bound \(|H|\le13\) for
independent \(q_\tau\). Since the core pool is
zero, all thirteen live labels must be in \(H\);
therefore \(|H|=13\), with thirteen distinct
singleton \(H\) raws. A double on any of those
labels would add a raw beyond thirteen.
Also \(t_\tau\ge3\), because \(u,q_\tau\) are
independent and both have zero local sum.
The indicator \(\mathbf1_\tau\) of the entire
fibre belongs to \(V_\tau\).

There are at least two ordinarily weighted
off-core exterior raws (real cleans) by the
hidden local-rank proof. If there are exactly two,
the original mass cubature
\(\int Pp=\sum_{\rm clean} b_iP(c_i)p(c_i)+Kp(\tau)\)
through degree nine, tested against the three-node
hull times \(\mathcal P_6\), gives \(P\) times
that hull proportional to \(L_7\). Thus the core
and both cleans are proper Gauss roots and \(P(0)\ne0\).
The literal first clock is zero. It cannot be in
\(H\) because \(v\) is zero at the literal first,
cannot be core because \(\tau\) is proper, and
cannot be a weighted clean because the clean
labels are proper Gauss roots. It is therefore
a separate unweighted exterior literal ghost,
not part of \(H\), the core, or the two cleans.
For three or more cleans the direct count
\(13+t_\tau+3\le20\) suffices. In both cases
\(t_\tau\le4\).

If \(t_\tau=3\), the actual \(V_\tau\) is the
constant line since it has rank one and contains
\(\mathbf1_\tau\). This contradicts (1) for
\(m_\tau\ne0\).

If \(t_\tau=4\), the preceding count uses every raw:
either there are three real cleans and no other
exterior raw, or two real cleans and the separate
literal exterior ghost. In particular there is no
unweighted exterior **proper** axis. The original
\(g\) is zero on \(H\), on real cleans by the true
pure flag, and at the literal first. It is nonzero
at the first proper stage, so it is supported on
the actual core and is a nonzero member of \(V_\tau\).

The zero-ordinary-mass kernel in this \(V_\tau\)
has dimension one, since \(\dim V_\tau=2\) and
\(K\ne0\). It is exactly the clock-local pure
space in \(F_6\): a vector in that kernel has
true \(E_7\) scalar model a multiple of \(L_7\)
by the degree-six ordinary Gram, and its value
at the literal first is zero because \(\tau\ne0\);
the pure field is also zero there. Thus its
scalar model is zero and it is pure in \(F_7\).
It is clock-local, hence in \(F_6\) by the
[true clock exit](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes)
\(\{f\in F_7:Cf\in F_7\}=F_6\).
Conversely genuine pure vectors have ordinary
mean zero. As \(g\) is a nonzero such vector,
this kernel is its span.

The actual \(v|_\tau=P(\tau)\mathbf1_\tau-m_\tau\)
lies in \(V_\tau\) and its ordinary mass is
\(T(\tau)Q_\tau=0\). Hence it is a scalar multiple
\(\beta g\). Replace \(v\) by the actual
\(v'=v-\beta g\in F_4\), subtracting only a
genuine grade-three field. The \(H\)-trace is
still \(P\) since \(g|_H=0\); on the entire core
\(v'=0\). The true \(4+7=11\) signed pairing
of \(v'\) therefore again gives on *all original
coordinates*
\(q\odot v'=\alpha'_q u+qP(C)\) by the uniqueness
of the cyclic polynomial on the thirteen actual
\(H\) labels. At the core this is
\(0=\alpha'_q u+P(\tau)q_\tau\).
Independence gives \(P(\tau)=0\), contrary to
\(K=P(\tau)B_\tau\ne0\) from (2).
This excludes every zero signed core pool,
without identifying a virtual sample as a
physical detector.

## 3. Three core raws and nonzero signed core pool

Suppose \(t_\tau=3\) and \(Q_\tau\ne0\).
The true localized square
\(m_\tau^{\odot2}\) is in \(V_\tau\).
Indeed the unlocalized \((P(c)-v)^{\odot2}\)
belongs to \(E_8\), and its entries on \(H\)
are zero. Both \(u\in M_4\) and \(q\in M_2\)
annihilate it; restricting to the core preserves
these pairings because \(u\) is core-supported
and the rest of the support of \(q\) lies in
\(H\). The localized square then annihilates
the true \(M_6\). Since \(\dim V_\tau=1\),
\(m_\tau^{\odot2}=\rho m_\tau\) for a real
\(\rho\ne0\), as \(m_\tau\ne0\).
Thus \(m_\tau=\rho e_S\), where \(e_S\) is the
actual indicator of a nonempty subset
\(S\subset\mathcal T\). Its ordinary mass
\(B_S=b^{\mathsf T}e_S=K/\rho\) is nonzero.
It cannot be all three raws, since \(q_\tau\)
annihilates \(m_\tau\) but \(Q_\tau\ne0\).

If \(S\) is a singleton, its actual axis
\(e_S\in E_7\) and nonzero ordinary weight
force \(F_6\) to vanish at that row by
\(7+6=13\). If \(S\) has two members, \(u\)
has sum zero on \(S\) and on the entire fibre,
and hence is zero at the unused third raw.
Necessarily \(u\) is a nonzero multiple
of the difference of the two members of
\(S\). They agree on all \(E_9\) entries.
Pairing against \(e_S\in E_7\) with ordinary
mass \(B_S\) again forces the common \(F_6\)
entry there to vanish. In either case the
true \(F_7=F_6+CF_6\) gives literal pure
vanishing at each selected raw. Also the
core contrast \(b\odot m_\tau\) is supported
**only** on these selected members, pointwise.
There is no unused signed core term to drop.

The exact
[proper pair proof, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-pair-core-complete/README.md)
now applies to this one additional actual
sample at \(\tau\), represented by \(e_S\).
Here are the transfers, without assuming
collinear \(q_\tau\).

* The actual \(e_S\in E_7\) has nonzero ordinary
  mass and the true \(F_7\) error vanishes at its
  earliest support raw. The \(B_*\) hyperplane
  applies to \(e_S\) by clock locality.
  The physical input mask contains the entire
  selected support or none of it. Samples
  ordered by earliest support row therefore
  give the same causal read at the earliest
  actual detecting raw.
* The scalar cubature is unchanged, including
  the \(Kp(\tau)\) term. The same Gauss or
  non-Gauss pencil holds at the proper \(\tau\)
  sample by the mass theorem. Two real cleans
  still give Gauss and a separate literal
  ghost. The proper-label counts for fixed
  Gauss or \(\lambda=0\) and general moving
  \(\lambda\ne0\) are the ones in §2 of the
  pair proof. In the last moving case there
  are three effective proper labels plus the
  actual weighted literal origin, with the
  exact quartic contrast and two scalar
  equations of its §3.
* For the last reverse read, the original
  input \((C-tI)(b\odot P-b\odot v)\) has no
  core contribution outside \(S\). If the
  last effective label \(t\) is a real clean
  after the sample start, a singleton \(S\)
  is earlier. For a two-raw \(S\), the genuine
  \(A^{\mathsf T}u\in M_5\) vanishes at the
  real clean column, so the two row taps to
  it agree and are zero by causality at the
  first member. This handles a later second
  member crossing the clean. If \(t=\tau\),
  all other input support is earlier than
  the selected class and the clock factor
  kills the core. Pair with the actual
  \(e_S\in E_7\) of mass \(B_S\ne0\).
  Its signed advance and scalar reverse error
  both lie in \(M_6\), by the same original
  grade-five budget. Thus the reverse gate
  transfers with no contribution from the
  unused core raw.

This excludes the three-raw nonzero-pool case.
Proper independent \(q_\tau\) with nonzero pool
and at least four core raws is not excluded by
this packet. No stage-bound change or numerical
replay is used.
