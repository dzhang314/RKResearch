# Seven seed labels at reverse rank seven require three offseed clocks

Let \(K\) be a field with \(16!\ne0\). Consider an original
strictly explicit 25-stage Runge–Kutta tableau of ordinary
rooted order sixteen. Use actual rooted grades (tree size minus
one), full and pure spaces \(E_j,F_j\), and original reflected
monomial flags \(L_j\). Write \(c=A\mathbf1,\ y=1-c,\
N=A^{\mathsf T}\), let \(Y\) multiply by \(y\), and put
\[
                      s=Nb-yb,\qquad d=2N(yb)-y^2b.
\]
Assume \(f_8=9,\ s=0,\ \dim L_6=7\), and exactly seven
distinct numerical labels on the physical \(d_i\ne0\) rows.
Let \(S_0=\{i:d_i=0\}\), \(D_j=dK[Y]_{\le j-1}(y)\),
and let \(\ell\) be an extra row in
\(L_6=E_8^\perp=D_6+K\ell\). Suppose \(\ell|_{S_0}\ne0\).
Then its offseed support meets at least three distinct
numerical clocks. Moreover there are at most fifteen
physical seed rows, the actual fifth flag is \(L_5=D_5\),
and
\[
                     L_7=D_7+\operatorname{span}(\ell,Y\ell),
                     \qquad \dim L_8=11 .
\]
The result excludes both inactive and active monochrome
extra rows and all two-clock extra rows. It is not an
exclusion of the three-or-more-clock branch.

## 1. Original output pools force at most one enlarged seed fibre

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(L_6=E_8^\perp\), literal \(e_t\in E_8\), the live last
row \(b_t\ne0,\ y_t=d_t=0\), and \(f_5=5,\ f_6=6\).
The [paid literal midpoint jump](../erk-written-even-literal-all-fields/README.md)
and pure growth give \(f_7=7\). The
[paid forward Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
gives \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\); if either first
space were invariant its outgoing gain would exceed one
rank. Also \(W=F_7+YF_7\subseteq F_8\) has rank at least
eight, since invariance at grade seven would force
\(f_8\ge7+4\). None of these statements assumes \(F_7\)
already clock-invariant.

We first prove that \(bw\) is seed-supported for every
\(w\in F_7\). If the offseed extra row lies at one clock,
this is the
[paid rank-seven active exclusion](../erk16-width25-eighth-nine-rank-seven-single-clock-active/README.md).
Otherwise its restriction meets different clocks, so the
restriction and its \(Y\)-mark are independent. For
\(w\in F_6\), both \(bw,bYw\) are in \(E_8^\perp\) by
the original products at size at most \(7+8+1=16\).
Their offseed restrictions lie in the same line of
\(\ell|_{S_0}\). Independence then forces the first
restriction to vanish, as otherwise it and its mark
give two directions. Taking the actual one clock
span gives the result on \(F_7\), in either case.
It still holds on \(W\) by its defining mark.

For \(w\in F_5\), the original \(dw\in E_8^\perp\)
is seed-supported, by the grade-\((5+8)\) product
and \(d\in E_{13}^\perp\). Thus \(dw\in D_6\), so
its actual columns have constant reads within each
numerical seed fibre, and this persists on \(W\)
by the three clock marks. Let \(r_0\) count the
seed labels with a nonzero read by some member of
\(F_5\). These are the only seed labels read by \(W\).

Put \(J=\{i\in S_0:y_i b_i\ne0\}\), and let \(h\) count the
physical sites \(G=S_0\setminus(J\cup\{o,t\})\), where
\(o\) is the original origin. The seed-null kernel
of \(W\) has zero read on \(J\), is anchored at the
origin, and has zero \(b\)-mass. Thus it lies in
the rank-\(h\) carrier of zero-mass columns supported
on \(G\cup\{t\}\); the mass compensation costs precisely
one equation because \(b_t\ne0\). The physical seed
trace rank is at most \(r_0\), so \(r_0\ge8-h\).

Each of the seven original signed \(d\)-pools is zero
by interpolation against \(d\in E_{13}^\perp\).
If a seed label \(\alpha\) is active, choose an actual
\(w\in F_5\) whose common seed read there is nonzero.
The original \(bw\) is in \(E_8^\perp\) and has no
offseed part, so \(bw\in D_6\). Pooling this identity
on just the seed sites at \(\alpha\) gives
\[
                  w(\alpha)\sum_{i:\ d_i\ne0,\ y_i=\alpha} b_i
                  =P(\alpha)\sum_{i:\ d_i\ne0,\ y_i=\alpha}d_i=0 .
\]
Consequently the **seed-only** output pool at that
label is zero, even if there are other offseed
contributors at the same label. This does not divide
by an aggregate output weight.

There are at least eight nonzero numerical \(yb\)-pools
in the full tableau. Otherwise the hull of their labels,
of degree at most seven, tested against the ordinary
weight-\(Y\) moments and powers through degree seven,
vanishes by the paid Cauchy Gram, contrary to its
being monic. If \(m\) counts the physical seeds, at most
\(24-m-h\) numerical pools receive an offseed
contribution: \(G\) and \(t\) have zero \(yb\), and
the \(m\) original seed sites are not offseed sites.
Every other nonzero pool is at an inactive seed label,
of which there are at most \(7-r_0\le h-1\). Therefore
\[
                            8\le 24-m-h+h-1=23-m .
\]
So \(m\le15\). Every signed-zero seed fibre has at least
two physical rows with \(d_i\ne0\). Seven such fibres
therefore have at most one enlarged fibre, and an
enlarged fibre can have only three physical seed
rows. This counts physical rows, not numerical
\(yb\)-pools.

## 2. The extra quotient requires four distinct clock components

The saturated rank-seven \(D_7\subseteq L_7\) is
\(Y\)-invariant by interpolation on the seven seed
labels. In the original ambient row space modulo
\(D_7\), the diagonal clock still acts by its numerical
eigenvalue on each fibre quotient: at a seed label
the quotient subtracts the line of its actual signed
row \(d|_{\alpha}\), and at other labels it subtracts
nothing. This follows because \(D_7\) is the direct
sum of the seven individual signed seed-fibre lines.

Write \(q\) for the number of nonzero numerical
components of the extra class of \(\ell\) in this
quotient. This class is nonzero by its offseed read.
Its first \(q\) consecutive \(Y\)-marks are
independent by Vandermonde on those distinct
eigenvalues and span an invariant \(q\)-space.
The actual marks \(\ell,Y\ell,\ldots,Y^{k-6}\ell\)
belong to \(L_k\) for \(k\ge6\).

The terminal-zero rank caps are
\[
                        \dim L_7\le9,\qquad
                        \dim L_8\le11,\qquad
                        \dim L_9\le13 .
\]
Indeed \(L_k\subseteq E_{14-k}^\perp\) by the
[actual reverse budget](../../lean/RKCert/ReviewedNative/ReverseFlag.lean)
and all these rows are terminal-zero. The
[live endpoint exclusion](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
makes the terminal evaluation nontrivial on each
annihilator, and the
[explicit scalar separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean)
gives the respective \(\dim E_7,\dim E_6,\dim E_5
=15,13,11\).

If \(q\le2\), the span of \(D_7\) and the first \(q\)
marks is invariant in \(L_7\), with rank at least
eight. The paid reverse outgoing gain of four puts
rank at least twelve in \(L_8\). If \(q=3\), the
same construction is invariant in \(L_8\) with
rank ten, and the next paid gain is five, putting
rank fifteen in \(L_9\). These gains apply to the
invariant **subspace**, not to a claimed invariant
whole flag: use the original transpose in reverse
physical order, the
[paid nodal subspace theorem](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean),
the [reflected failed-block detector](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean),
and the
[paid primitive membership theorem](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean).
The subspaces annihilate the constant by their
flag membership; \(r=4,5\) pays \(2r=8,10\le16\).
The true transpose and required primitive
discrepancies belong to the actual next flag, by
the flag recursion and the paid primitive theorem
(\(\deg P+1\le2r\) in both cases).
Both lower bounds violate the stated caps. Hence \(q\ge4\).

In particular \(\ell,Y\ell\) are independent modulo
\(D_7\), so \(L_7=D_7+\operatorname{span}(\ell,Y\ell)\)
by its rank-nine cap. The same outgoing gain from
\(D_7\) alone makes \(\dim L_8\ge7+4=11\), giving
equality. If a row in \(L_5\) had a nonzero offseed
part, it would represent a nonzero scalar multiple
of \(\ell\) modulo \(D_7\); its first three marks
in \(L_7/D_7\) would be independent, impossible
in that rank-two quotient. Thus \(L_5\subseteq D_6\).
It cannot be all of \(D_6\), or its mark there
would put \(D_7\) inside \(L_6\), contradicting the
nonzero offseed line in the rank-seven \(L_6\).
Since \(D_5\subseteq L_5\), this gives \(L_5=D_5\).

## 3. At most two offseed clocks cannot provide four components

Suppose \(\ell\) has nonzero offseed entries at
at most two distinct numerical values. Its entire
numerical support has at most \(7+2=9\) labels.
Since \(\ell\in E_8^\perp\), its scalar moments
through degree eight are zero, so every signed
pool of \(\ell\) is separately zero by interpolation
on those actual labels.

At a seed label with no offseed entry of \(\ell\)
and just two physical seed rows, the two entries
of \(d\) are nonzero and opposite, and the two
entries of \(\ell\) also sum to zero. Thus its fibre
part is a scalar multiple of \(d|_{\alpha}\) and
vanishes in the quotient, including at any coincident
zero-\(d\) rows where \(\ell\) has zero read. The
only possible nonzero components are therefore at
the at-most-two offseed values or at the at-most-one
enlarged seed fibre. This gives \(q\le3\), a contradiction.
No rank-six port theorem, finite-field arithmetic,
or identification of repeated physical rows was used.
