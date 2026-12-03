# Fourteen physical seeds require the nine-sum equality

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use original rooted grades, \(c=A\mathbf1,\ y=1-c,\ N=A^T\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\), and the actual clock mark \(Y\).
Assume \(f_8=9,\ s=0,\ \dim L_6=7\), exactly seven numerical
seed labels and fourteen physical \(d_i\ne0\) rows. Suppose the
extra row \(\ell\) of \(L_6=E_8^\perp=D_6+K\ell\) has a nonzero
offseed restriction, with \(D_6=dK[Y]_{\le5}(y)\).
Let \(r_0\) count the numerical seed labels with a nonzero
read by some actual \(F_5\) column, and let \(h\) count the
original nonorigin, nonterminal, zero-seed, \(yb\)-zero
physical rows. Then
\[
                                r_0+h=9.
\]
In particular the sum-eight branch is excluded. The
sum-nine branch is not excluded by this argument.

## 1. In a hypothetical sum-eight chart the blind carrier is already earned

The [rank-seven physical pool theorem](../erk16-width25-eighth-nine-rank-seven-offseed-three-clock-floor/README.md)
gives at least three distinct numerical clocks in the
nonzero offseed support of \(\ell\), and the original
rank-eight-or-higher \(W=F_7+YF_7\subseteq F_8\).
Its seed trace is supported on the \(r_0\) active
numerical labels and uniform within each fibre.
Put
\[
             S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\},
             \quad G=S_0\setminus(J\cup\{o,t\}) .
\]
The seed kernel of \(W\) lies in the rank-\(h\)
zero-mass carrier \(\mathcal H\) on \(G\cup\{t\}\).
The same theorem gives \(bW|_{S_0}=0\), at least
eight nonzero numerical \(yb\)-pools, and zero
seed-only \(yb\)-pools on each active seed label.
Thus the actual rank and pool counts give
\[
                       8\le r_0+h\le9 .
\]
Specifically the first inequality is from the trace
and kernel ranks, and the second is from
\(8\le (24-14-h)+(7-r_0)=17-h-r_0\).

Assume \(r_0+h=8\). Then the true seed kernel of
\(W\) equals \(\mathcal H\) by dimension, so
\(\mathcal H\subseteq E_8\). Each compensated
column \(e_g-(b_g/b_t)e_t\) is in \(\mathcal H\);
the paid literal terminal has \(\ell_t=0\).
Hence \(\ell\) is individually zero at all \(G\)
positions. It may still have an entry at a dead
offseed physical origin, which is kept in the
accounting below.

Use the low-fit and early-lift argument in
[the fifteen-row proof, Section 2](../erk16-width25-eighth-nine-rank-seven-fifteen-seeds/README.md#2-earn-low-original-base-and-marked-lifts).
That section uses only the seven numerical
labels, pure ranks \(5,6,7\), \(L_5=D_5\), the
actual vanishing \(bF_7|_{S_0}=0\), and positive
fit (which is earned by its stated offseed
multicolour premise). It does not use fifteen
physical rows or the saturated support count.
In particular the positive polynomial fit
has rank \(r=2\) or \(3\), common base \(Q_0\),
and actual seed kernel \(U\subseteq\mathcal H\)
of rank \(5-r\); the active labels are precisely
the nonzeros of \(Q_0\) on the seeds. For \(r=2\)
the base has an actual \(F_4\) lift. For \(r=3\)
there is either an \(F_3\) base or an \(F_4\)
pair lifting the base and its first mark.

For such an actual base lift \(w_0\), the row
\(\ell w_0\) has no offseed part: \(\ell\) kills
\(G,t\), the lift is zero on \(J\), and an
offseed physical origin has zero pure read.
The same holds for the actual marked lift
when used. Multiplying by scalar powers pays
five moments for the \(F_4\) base, and six
for \(r=3\) either directly at \(F_3\) or
because the actual \(F_4\) marked product is
\(Y\ell w_0\) at every original row.
Since \(h\ge5-r\), \(r_0=8-h\le3+r\); these
moments separate the active seed labels.
Thus every active **seed-only** pool of
\(\ell\) is zero, regardless of offseed
sites with the same numerical clock.

## 2. Nine roles permit at most one clock collision

The remaining pooled contributions of \(\ell\)
are at the clocks of exactly these potential
roles:
* each original physical offseed site outside
  \(G,t\), including the origin if offseed even
  when its \(yb\) is zero;
* each numerical inactive seed label, counted
  once as its possible seed-only pool.

There are
\[
                          (24-14-h)+(7-r_0)=9
\]
roles. Their labels need not be distinct. All
nonzero numerical \(yb\)-pools also have labels
among these roles, by the vanishing of the
active seed-only \(yb\)-pools. Hence the roles
contain at least eight distinct numerical
values. The scalar moments of \(\ell\) through
degree eight now separately kill the pooled
\(\ell\) at every one of their at-most-nine labels.

If a label has any nonzero offseed entry of
\(\ell\), it must occupy at least two of these
roles. Otherwise its total \(\ell\)-pool would
be that single nonzero physical entry: there
would be no inactive seed contribution, no
other offseed entry, and the active seed-only
pool has already vanished. Across nine roles
and at least eight distinct values there is
at most one such duplicated numerical label.
This contradicts the already-proved requirement
of at least three numerical offseed clocks.

The contradiction excludes \(r_0+h=8\).
In the remaining sum-nine chart the number
of roles is exactly eight, so each gives a
separate nonzero numerical \(yb\)-pool.
This last saturation is a necessary condition,
not an exclusion.
