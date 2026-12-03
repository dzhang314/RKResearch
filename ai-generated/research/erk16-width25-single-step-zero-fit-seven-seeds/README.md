# Zero fifth fit in the single advance: exact eighth structure and a seven-seed exit

Consider an original strictly explicit 25-stage tableau of ordinary
order sixteen over a field \(K\) with \(16!\ne0\). Write \(F_j,E_j\)
for the pure and full spaces at rooted grade \(j\) (size minus one),
\(f_j=\dim F_j\), \(c=A\mathbf1\), \(y=1-c\),
\(C=\operatorname{diag}(c)\), and \(d=2A^{\mathsf T}(yb)-y^2b\).
Assume the actual ranks
\[
                            (f_5,f_6,f_7,f_8)=(5,6,8,10)
\]
and that the actual degree-five/four fifth fit has rank zero.
Then the distinct reflected seed labels
\(S=\{y_i:d_i\ne0\}\) cannot number exactly seven.
The following eighth-grade structure is proved without restricting
the number of physical seed rows or the repetition pattern.
No positive-fit or lower-eighth-rank exclusion is asserted.

## 1. The actual eighth seed trace has two independent marks

The [original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(|S|\ge7\), \(E_8^\perp=dK[Y]_{\le5}(y)\), and the true
terminal \(t\) with \(d_t=0,c_t=1,b_t\ne0\). It also gives
\(F_6\subseteq\mathcal H\), \(h=\dim\mathcal H=8\), and
\(F_7\not\subseteq\mathcal H\). Here, with \(o\) the physical origin,
\[
 G=\{i\notin\{o,t\}:d_i=0,\ y_i b_i=0\},
 \qquad
 \mathcal H=\{v:\operatorname{supp}v\subseteq G\cup\{t\},\ b^Tv=0\}.
\]
The census earns \(\mathcal H\subseteq F_8\), \(C\mathcal H\subseteq
\mathcal H\), and \(f_9\le12\). Every \(F_7\) column vanishes at
every live zero-seed coordinate, by the original paid product with
its individual axis in \(E_8\). Thus the kernel of the original
physical seed read on \(F_7\) equals \(F_7\cap\mathcal H\), using
pure anchor and zero \(b\)-mass as well.

Since \(\mathcal H+F_7\subseteq F_8\), this seed read has rank at
most two. If it has rank two, \(F_8=\mathcal H+F_7\). This would
make \(F_8\) clock-invariant, because \(\mathcal H\) is invariant
and the genuine multiplication \(CF_7\) lies in \(F_8\).
The [paid incoming Hermite gain](../erk-native-paid-forward-primitives-and-hermite/README.md)
at grade seven then gives \(f_8\ge f_7+4=12\), contradiction.
The requisite separation of polynomials through grade eight
is paid: a degree-at-most-eight pure scalar representative is
anchored at zero, and its moments through the seventh scalar
power, at cost \(8+7+1=16\), give the eight \(X\)-weighted
Cauchy equations for its quotient by \(X\). Thus the only such
pure scalar polynomial is zero.

There is therefore exactly one trace line at grade seven.
Choose a true \(w\in F_7\) spanning its nonzero seed read.
If the seed values of \(Cw\) are a multiple of those of \(w\),
the difference has zero seed read. It also vanishes at every
live zero-seed row, since both \(w\) and \(Cw\) do, and is pure,
with zero origin and \(b\)-mass. Thus that difference is in
\(\mathcal H\). It follows that \(\mathcal H+F_7\) is a
clock-invariant space of dimension nine in \(F_8\).
The paid outgoing gain on it at grade eight gives
\(f_9\ge9+4=13\), contrary to the census. Here grade-eight
polynomial separation is the same paid argument as above;
the actual \(A\) advances and primitive defects lie in \(F_9\).
Consequently the two literal seed reads of \(w,Cw\) are
independent and
\[
                             F_8=\mathcal H+\operatorname{span}\{w,Cw\}.       \tag{1}
\]
The compensating blind carrier is not used in place of a
true \(Cw\) column.

Two further properties follow before the seven-label
specialization. Let \(U=F_7\cap\mathcal H\), of dimension
seven. If the terminal coordinate functional on \(\mathcal H\)
were nonzero, its kernel would equal \(U\) by terminal
visibility of \(F_7\). The functional is a clock eigenfunctional,
since \(c_t=1\), so \(U\) would be invariant. The same paid
outgoing gain at grade seven from \(U\subset F_7\) would give
\(f_8\ge7+4=11\), impossible. Hence \(\mathcal H\) has zero
terminal read. Its compensated vectors \(e_g-(b_g/b_t)e_t\),
\(g\in G\), therefore imply \(b_g=0\) individually and
\(\mathcal H\) consists of literal blind axes. From (1),
\(F_8\) vanishes at every actual live zero-seed site as well.
In addition, \(F_6+CF_6\) has dimension at least seven
(otherwise \(F_6\) is invariant and incurs a three-rank
outgoing gain into \(F_7\)). It lies in \(U\), so equals \(U\).

## 2. Seven independent physical fibre rows contradict the full band

Now let \(|S|=7\). For each numerical \(a\in S\), define \(d_{[a]}\)
to be the original row with entry \(d_i\) at \(y_i=a\) and zero
elsewhere. Its pooled mass is zero by isolating \(a\) with the
actual degree-six Lagrange polynomial. It therefore kills every
scalar column. The same polynomial used on any \(v\in F_7\)
gives \(d_{[a]}v=0\), at original size \(7+6+3=16\).
These identities do not replace or merge the physical rows:
each \(d_{[a]}\) is a true signed linear functional with its
own nonempty physical support.

Each \(d_{[a]}\) kills \(\mathcal H\), hence kills \(F_8\) by (1):
it kills \(w\), and its pairing with \(Cw\) is \(1-a\) times its
pairing with \(w\). Since \(E_8=F_8+P_8(c)\), where \(P_8(c)\)
is the scalar-polynomial evaluation space, all seven rows belong
to \(E_8^\perp\). Their disjoint nonempty supports make them
independent. But the complete original annihilator
\(dK[Y]_{\le5}(y)\) has dimension six, contradiction.

Everything above uses only the paid units \(16!\ne0\) and
original grades. This is a written application of the existing
native Hermite gains, not a separately compiled Lean endpoint.
The same argument does not rule out eight labels: at eight the
degree-six tests leave one possible nonzero pooled seed-profile
line, and they do not kill each fibre row individually.
