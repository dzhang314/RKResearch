# A four-raw independent proper DIRK14 core cannot carry the hidden cubic

**Exact scope.** In the real ordinary order-fourteen
width-twenty hidden moving-\(q\) chart with original
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal invariant \(U=\mathbb R u\subset M_4\) at
one forward clock \(\tau\ne0,1\), true \(M_2=\mathbb Rq\)
with \(q\notin U\), and \(g|_H=0\), assume that
the actual core fibre has four raws, \(q_\tau=q|_\tau\)
extended by zero is independent of \(u\), its
signed numerical pool \(Q_\tau\) is nonzero, and
\(K\ne0\). Here \(H\) is the off-core support
of \(q\), and \(K\) is the true ordinary mass of
\(m_\tau=(P(c)-v)|_\tau\) from the
[local mass proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-mass/README.md).
If \(g\) is supported on the core, this chart
is impossible. The external cubic at four
core raws and the five-raw allocations are
outside this proof.

## 1. Exhaust the support shapes

The true signed relations
\(q\odot g\in U\) and \(q_\tau\odot m_\tau\in U\),
and \(b\odot g=0\), are the original marks of
the
[hidden local-rank proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-rank/README.md)
and the
[larger-core cuts](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-independent-large-core-cuts/README.md).
If \(\operatorname{supp}u\subset\operatorname{supp}q_\tau\),
§3 of the latter proof already excludes the
four-raw core-supported cubic. This includes
the empty \(q\)-zero set: multiplication by
\(q_\tau\) is then invertible on the actual
fibre, and would make \(g\) and \(m_\tau\)
proportional, contrary to their different
ordinary masses.

Otherwise some actual zero of \(q\) on the
core has a nonzero \(u\) entry. Reading each
of the two displayed signed products there
forces the whole corresponding multiple of
\(u\) to be zero. Thus both \(g\) and \(m_\tau\)
are supported on the core \(q\)-zero set.
They are independent there, because \(g\ne0\)
has zero ordinary mass and \(m_\tau\) has
mass \(K\ne0\). The actual local \(u\)
restriction is nonzero and both vectors
are in its kernel. There must therefore
be at least three core \(q\)-zero raws,
and \(Q_\tau\ne0\) leaves exactly three,
with one \(q\)-live raw \(j\).

The
[restricted-support proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-restricted-support-cuts/README.md)
excludes \(u_j=0\), and excludes a
singleton \(g\)-support when \(u_j\ne0\).
By the actual four-raw local square result
the core \(g\) is a nonzero scalar multiple
of an indicator. It cannot occupy all three
\(q\)-zero raws, since their \(u\)-sum is
\(-u_j\ne0\) and \(u\) annihilates \(g\).
Thus only a genuine two-raw \(g\)-support
remains, with \(u_j\ne0\).

## 2. The original product at the actual \(g\)-pair

Write \(p,q_*\) for the two actual \(g\)-support
raws, and \(k\) for the third \(q\)-zero raw.
Their common nonzero \(g\) value gives
\(u_p+u_{q_*}=0\) because \(u^{\mathsf T}g=0\).
Since \(u\) kills the unit, this implies
\(u_k=-u_j\ne0\).

The actual coordinatewise product satisfies
\[
                    m_\tau\odot g=(P(c)-v)\odot g .
\]
Indeed \(m_\tau=P(c)-v\) on the entire physical
core and \(g\) is identically zero outside it.
The right side belongs to \(E_7\) by the
genuine grade budget \(4+3=7\), not by
multiplying an arbitrary \(E_7\) field by
\(g\). Thus \(u\in M_4=\operatorname{Ann}E_9\)
annihilates it, so after dividing by the
common nonzero \(g\) value,
\[
                      u_p(m_\tau)_p+
                         u_{q_*}(m_\tau)_{q_*}=0 .
\]
Also \(u^{\mathsf T}m_\tau=0\) and
\((m_\tau)_j=0\) by the true support in §1.
Subtracting the pair equation gives
\(u_k(m_\tau)_k=0\), hence \((m_\tau)_k=0\).
On the other hand, the pointwise
\(b\odot g=0\) gives \(b_p=b_{q_*}=0\).
Together with the zero coordinate at \(j\)
this yields \(K=b_k(m_\tau)_k=0\), a
contradiction.

This pays the last actual support of a
four-raw independent core carrying \(g\),
with no chronology or virtual row
assumption. No computation or
unrestricted stage-bound change is claimed.
