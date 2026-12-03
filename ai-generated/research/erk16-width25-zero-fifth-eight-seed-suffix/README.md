# Output normalization forces a short, literal suffix in the eight-seed zero-fit chart

Use the normalized tableau of the
[eight-seed zero-fifth proof](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
over a field with \(16!\ne0\). Thus an original
strictly explicit width-25 order-sixteen tableau
has \((f_5,f_6,f_7,f_8)=(5,6,8,10)\), zero fifth
fit and exactly eight numerical reflected seed
labels. The order-preserving normalization leaves
one output-bearing and one zero-output seed at
each such label, and the separate output-bearing
terminal. The eight nonorigin blind rows all have
zero output weight. Every output-bearing row has
zero pure \(F_8\) read.

In this normalized tableau the actual penultimate
stage is output-bearing. Stage 23 is either the
previous output-bearing stage or the sole
zero-output seed between those last two nonterminal
outputs, with a different numerical clock from
stage 24. There is also a single common blind
tap row functional: either all output-bearing
rows annihilate it, or every nonorigin output
reads it nontrivially and all its nonzero blind
predecessors must be earlier than the first
nonorigin output. The common functional involves
at least four numerical blind clock classes.
These are scoped restrictions, not an exclusion.

## 1. Exact reverse suffix

Write \(N=A^{\mathsf T}\), \(y=1-c\).
Use the
[actual full-eighth band and first reflected seed zero](../erk16-width25-full-eighth-lower-middle-census/README.md):
\(Nb=yb\), \(y_t=0\), and
\(d=2N(yb)-y^2b\).
Every zero-output seed \(j\) has \(d_j\ne0\).
Then \((Nb)_j=0\) and
\((N(yb))_j=d_j/2\ne0\). In the original
strict reverse read this requires at least two
later distinct output-bearing rows with nonzero
taps. Indeed with at most one such output the
first equation already kills its sole term in
the second. Hence every zero-output seed
precedes the penultimate output-bearing row.

There cannot be a physical gap of blind
rows between that output and the terminal.
There are no untreated seed rows left there,
and any blind \(j\) in that gap has
\(0=(Nb)_j=b_tA_{t,j}\) by strictness.
One could delete all such blind rows: all
earlier rows are unchanged, and the terminal
reads none of the deleted rows. The retained
width would contradict the
[ring floor 25](../erk16-arbitrary-ring-floor25/README.md).
Thus the penultimate output is actual stage 24.
Call its reflected clock \(a=y_{24}\), nonzero
by the eight-label census. Its seed satisfies
\(d_{24}=-a^2b_{24}\ne0\).

The true second-power reflected residual is
\[
          N(by^2)-\frac{by^3}{3}=d\,p_2(y),
                           \qquad \deg p_2\le1 .
\]
Indeed the monomial primitive residual lies in
\(L_2\), by the
[paid reflected primitive law](../erk16-paid-physical-weak-ingress/README.md),
and \(L_2=\operatorname{span}(d,dy)\) by the
exact low reverse ranks and independent seed
marks. Reading the residual at stage 24,
where only the zero-reflected terminal is
later, gives \(p_2(a)=a/3\).

If a zero-output seed \(j\) lies strictly
between the antepenultimate output and stage
24, its only later output weights are at stage
24 and the terminal. Hence \((N(by^2))_j
=a(N(yb))_j=a d_j/2\), so
\(p_2(y_j)=a/2\). In this case \(p_2\)
is a nonconstant affine function since
\(a\ne0\). There can be at most one such
physical zero-output seed, since the
normalization has exactly one per label;
its label differs from \(a\).
A blind row after this possible seed, or
any blind row in the interval if there is
no such seed, has no later seed row to
feed except stage 24 and no later direct
output reads. For the latter property use
\((Nb)_j=(N(yb))_j=0\) and the two distinct
later output clocks \(a,0\), which force
both individual output taps zero. All such
blind rows can be deleted together since
none of the retained later rows reads
them, again impossible by the floor.
Therefore stage 23 is either the previous
output, or the one possible zero-output
seed of a different numerical label.

## 2. Common blind functional and its chronological alternative

Write \(\mathcal H\) for the eight-dimensional
literal blind carrier and
\(U=F_7\cap\mathcal H\) for the true rank-seven
kernel. The
[zero-fit structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
gives \(F_6+BF_6=U\), where \(B=\operatorname{diag}(c)\).
Choose a nonzero \(\ell\) on \(\mathcal H\)
with kernel \(U\). At an output-bearing row
\(i\), the \(A\)-row vanishes on \(U\)
because \(AU\subset F_8\) and that row
has zero pure \(F_8\) read. Its restriction
to actual blind axes is therefore
\(\tau_i\ell\). The original origin has
\(\tau_o=0\).

For every blind coordinate \(j\),
\((N(bY^k))_j=0\) for \(0\le k\le6\) by
the full \(E_8\) reverse primitive port
and its actual \(d_j=b_j=0\).
Using some \(j\) with \(\ell(e_j)\ne0\)
gives
\[
                \sum_{i\ \rm output}
                         b_i y_i^k\tau_i=0,\qquad 0\le k\le6 .
\]
The eight nonorigin output labels are
distinct. Thus either all \(\tau_i=0\)
or the seven-by-eight Vandermonde
kernel makes every \(b_i\tau_i\ne0\)
on those eight labels. In the latter case
strictness at the first nonorigin output
makes **every** blind position with
\(\ell(e_j)\ne0\) an earlier original
physical predecessor with nonzero tap.

The functional \(\ell\) is not a clock
eigenfunctional: that would make \(U\)
invariant and the paid outgoing Hermite
gain at grade seven would require
\(f_8\ge7+4=11\).
Thus \(\ell,\ell B\) are independent,
and \(F_6\) is exactly their common
kernel in \(\mathcal H\), using
\(F_6+BF_6=U\) and dimension six.
If \(\ell\) were supported on only two
distinct numerical clock classes, this
dual span would be stable under \(B\),
so \(F_6\) would be invariant. Its
paid outgoing gain into \(F_7\) would
force \(f_7\ge6+3=9\), impossible.
Thus \(\ell,\ell B,\ell B^2\) are
independent. The same comparison using
\(BF_5\subset F_6\) gives \(F_5\) as
their common kernel, by dimension five.
If exactly three numerical clocks
supported \(\ell\), this three-row span
would be invariant and the outgoing
gain would force \(f_6\ge5+3=8\),
also impossible. Thus at least four
distinct numerical blind clocks
support \(\ell\). Numeric equality,
not ordered abscissa position, is what
is used in these invariant-span tests.
