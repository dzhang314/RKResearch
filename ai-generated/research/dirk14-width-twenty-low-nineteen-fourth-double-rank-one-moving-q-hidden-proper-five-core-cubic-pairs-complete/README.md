# A hidden cubic on a five-raw proper DIRK14 core has singleton support

**Exact scope.** Retain real ordinary order fourteen,
width twenty, original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal invariant \(U=\mathbb R u\subset M_4\)
at the proper forward clock \(\tau\ne0,1\), true
\(M_2=\mathbb Rq\) with \(q\notin U\), and original
cubic \(g\) invisible on the off-core support \(H\).
Assume the five physical core rows of the
[larger independent case](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-independent-large-core-cuts/README.md),
with independent \(q_\tau=q|_\tau\), nonzero
signed core pool \(Q_\tau\), and nonzero ordinary
discrepancy mass \(K\). The exact width count
there makes \(g\) core-supported in this case.
We prove that its actual support is a singleton.
The singleton five-core and the four-core
external-cubic cases are not excluded here.

## 1. Local amplitudes and actual cleared columns

Write \(v\in F_4\), \(P\in\mathcal P_4\), and
\(m=m_\tau=(P(c)-v)|_\tau\) extended by zero
as in the
[hidden local mass proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-mass/README.md).
Let \(V_\tau\) be the true \(E_7\) subspace
supported on the actual core. Its defining
local annihilators are \(u,q_\tau\), and its
ordinary mass kernel is the localized
pure \(F_6\) space \(Z_\tau\) of dimension two.
These are the actual local and anchored
grade facts of the larger-core result, not
fits to the clock values.

Use the original signed marks \(q_\tau\odot m\in U\),
\(q\odot g\in U\) and \(b\odot g=0\) from
the [local-rank](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-rank/README.md)
and larger-core results. If \(q\odot g\ne0\),
then \(u\) is supported where \(g\ne0\).
But an actual raw with \(b_i m_i\ne0\)
exists by \(K\ne0\); it has \(g_i=0\) by
\(b\odot g=0\), hence \(u_i=0\).
The pointwise \(q_\tau\odot m\in U\) then
forces \(q_i=0\). This is a forbidden
weighted joint-zero core axis by the
larger-core singleton cut. Thus any
survivor has \(q\odot g=0\).

Write \(D=\operatorname{supp}g\) in the
physical core and \(C_0\) for its complement
there. The true localized powers
\(g,g^{\odot2},g^{\odot3}\) are in
\(E_3,E_6,E_9\), respectively, and are
ordinary mean-zero by their pure grades.
Any actual \(E_9\) vector supported on
the core already lies in \(V_\tau\):
the core restrictions of the actual
\(M_4=U\oplus q\mathcal P_2(C)\) and
\(M_6=U\oplus q\mathcal P_4(C)\) both
span just \(u,q_\tau\). Thus even the
grade-nine third power enters \(E_7\)
here only via these local covectors.
All three powers are in \(Z_\tau\).
By the Vandermonde test there are at
most two distinct nonzero amplitudes
of \(g\).

The actual global-to-local product is
\[
                           m\odot g=(P(c)-v)\odot g ,
\]
because \(g\) is supported only on the
core. Its grade is at most \(4+3=7\).
It is a true member of \(V_\tau\) with
zero ordinary mass by \(b\odot g=0\),
so it lies in \(Z_\tau\).
If \(g\) has two distinct nonzero
amplitudes, each true class indicator
is a linear combination of \(g,g^{\odot2}\)
and hence in \(Z_\tau\). They span the
whole two-dimensional \(Z_\tau\).
Thus \(m\odot g\) makes \(m\) constant
on each of the two nonzero-amplitude
classes. The genuine restriction
\(m_D\) of \(m\) to \(D\) is then a
linear combination of their actual
indicators, so \(m_D,m_D^{\odot2}\in V_\tau\).
In the one-amplitude case
\(m_D=(m\odot g)/\gamma\) for the common
nonzero amplitude \(\gamma\), so
\(m_D\in V_\tau\); we will pay the
square separately.

In either case put \(m_C=m-m_D\).
It is an actual member of \(V_\tau\)
supported in \(C_0\), of ordinary
mass \(K\), since \(b\) vanishes
pointwise on \(D\). Each nonzero
\(g\)-amplitude class has zero sum
of \(u\) by its true indicator (for
one amplitude the indicator is
\(g/\gamma\)). Therefore \(u|_{C_0}\)
sums to zero. The original \(q_\tau\)
is zero on \(D\) by \(q\odot g=0\),
so its restriction to \(C_0\) has
sum \(Q_\tau\ne0\).

## 2. A two-raw nonzero support and its remaining selector

Assume \(|D|\ge2\).
If \(u|_{C_0}=0\), any raw of nonzero
ordinary contribution to \(m_C\)
has both \(u_i=0\) and \(q_i=0\)
by \(q_\tau\odot m\in U\), again a
forbidden weighted singleton.
So \(u|_{C_0}\ne0\). Since it has
zero sum and \(q|_{C_0}\) has nonzero
sum, these two actual local covectors
are independent. The nonzero \(m_C\)
annihilates both, requiring
\(|C_0|\ge3\). With five core raws
and \(|D|\ge2\), this gives exactly
\(|D|=2,\ |C_0|=3\).

We now have \(m_C^{\odot2}\in V_\tau\)
also in the one-amplitude case.
Indeed the \(u\)-sum on the two
\(D\) raws is zero. If the two
entries are nonzero, they are
opposite and the already paid
\(u^{\mathsf T}m_D=0\) makes \(m_D\)
constant on the pair, so its
square is a multiple of the true
indicator. If both entries
are zero, then both actual axes
belong to \(V_\tau\) since \(q_\tau\)
is zero at both, so the square
belongs to \(V_\tau\) in this case
also. The true square \(m^{\odot2}\)
is in \(V_\tau\) by the larger-core
proof (localize the actual \(E_8\)
square of \(P(c)-v\)); subtract
\(m_D^{\odot2}\), with disjoint
supports, to get \(m_C^{\odot2}\).

The \(V_\tau\) subspace supported in
\(C_0\) is a line by the two
independent local covectors on its
three raws. Thus \(m_C=\rho\mathbf1_S\)
for a nonzero \(\rho\) and an actual
nonempty subset \(S\subset C_0\).
It is not all three, since its
\(q\)-sum is zero and \(Q_\tau\ne0\).
A singleton \(S\) yields a weighted
joint-zero actual axis by the
nonzero mass \(K\), already excluded.
Thus \(S\) is a pair with \(u\)-sum
zero, and the \(u\)-sum over \(C_0\)
is also zero. On the remaining
raw \(j\in C_0\setminus S\) we have
\(u_j=0\).

If \(u|_D=0\), all \(U\) is
supported on \(S\), \(q|_S\) is
collinear with it by the two-raw
zero-sum condition, and
\(b^{\mathsf T}\mathbf1_S=K/\rho\ne0\).
The
[restricted-support pooling exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-restricted-support-cuts/README.md)
applies. If \(u|_D\ne0\), the
pointwise relation \(q_\tau\odot m\in U\)
must be zero, since its restriction to
\(D\) is zero. Therefore \(q|_S=0\)
and \(j\) is the sole \(q\)-live core
raw. On the four-row subset
\(R=D\cup S\), the actual
\(\mathbf1_R\in E_7\) because it
annihilates \(u,q_\tau\).
It has nonzero ordinary mass:
the original \(m\) is supported in
\(R\), so its ordinary product
with \(\mathbf1_R\) has mean \(K\).
Equivalently this is
\((b^{\mathsf T}\mathbf1_R)P_m(\tau)\),
where \(P_m\) is the true scalar
model of \(m\). This uses \(7+6=13\)
on its pure \(F_6\) part and clock
locality on \(CF_6\) in the true
\(F_7=F_6+CF_6\), not a \(7+7\)
order pairing. Thus
\(b^{\mathsf T}\mathbf1_R\ne0\);
also \(U\) is supported in \(R\)
and \(q|_R=0\). The restricted
pooling exclusion applies on
this actual subset as well.

Both cases are impossible.
The only remaining five-core case
has an actual singleton \(g\)-support.
No old rank tuple, numerical replay,
or unrestricted stage-count claim
is involved.
