# Reverse rank seven with up to three seed labels has one long cyclic part

Let \(K\) be a field with \(16!\ne0\), and an original strictly
explicit 25-stage Runge–Kutta tableau have ordinary rooted
order sixteen over \(K\). Use rooted grades equal to size
minus one, full and pure spaces \(E_j,F_j\), and the original
monomial reflected flags \(L_j\). Write \(N=A^{\mathsf T}\),
\(y=1-A\mathbf1\), \(Y\) for multiplication by \(y\), and put
\[
                 s=Nb-yb,\qquad d=2N(yb)-y^2b .
\]
Assume \(\dim F_8=9,\ s=0,\ \dim L_6=7\), and \(n=1,2,3\)
distinct numerical \(y\)-labels on the physical nonzero
\(d\)-sites. The first index of reverse rank excess is at most
four at \(n=1\), at most three at \(n=2\), and at most four at
\(n=3\).

There are a \(Y\)-invariant row space \(U\), with
\(n\le k=\dim U\le3\), and an actual \(h\in L_4\) with
\[
                     L_j=U+hK[Y]_{\le j-k}(y)
                           \qquad(j=4,5,6) .
\]
Here \(hK[Y]_{\le m}(y)\) is the span of \(h,Yh,\dots,Y^m h\).
The class of \(h\) modulo \(U\) has at least \(10-k\)
nonzero distinct numerical clock components. At least
\(10-2k\) of these are actual clock labels supporting \(h\)
and not supporting \(U\). The genuine product \(dF_5\)
lies in \(U\), and for \(0\le j\le7\) the actual row
\(bw\) of \(w\in F_j\) fits \(h\) modulo \(U\) by a
polynomial of degree at most \(j-1-k\) (a negative bound
means zero). These are necessary conditions only.

## 1. Where the sole reverse excess can start

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(L_6=E_8^\perp,\ e_t\in E_8,\ b_t\ne0,\ y_t=d_t=0\)
at the literal terminal \(t\). All the original reverse
flags vanish at \(t\). The paid strict increase and rank-seven
end imply that \(\dim L_j-j\), for \(1\le j\le6\), starts
at zero and changes to one at a unique index \(\tau\).
The [literal paid midpoint jump](../erk-written-even-literal-all-fields/README.md)
and pure growth give \(f_5=5,\ f_6=6,\ f_7=7\).

We use the paid outgoing inequality for a \(Y\)-invariant
subspace \(V\subseteq L_j\):
\[
                \dim L_{j+1}\ \ge\ \dim V+\lfloor(j+2)/2\rfloor .
\]
Indeed \(V\) kills the constant, so the
[reflected failed-block detector](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean)
applies to \(V\) itself. Its clock-block invariance follows
by numerical interpolation. Its true transpose moves into
\(L_{j+1}\) by the flag recursion, and the
[paid primitive law](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean)
puts the required primitive discrepancies there:
their input degrees are at most \(2\lfloor(j+2)/2\rfloor-1
\le j+1\). Apply the
[paid ordered nodal subspace theorem](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean)
to this subspace in reversed physical order. All uses
below have \(j\le8\), so the two-times-\(\lfloor(j+2)/2\rfloor\)
budget and every primitive denominator are paid.

* At \(n=1\), if \(\tau\ge5\), then each of \(L_1,\dots,L_4\)
  has its minimal rank. The original two-seed subflags
  equal these monomial flags in these four degrees by
  inclusion and their own paid lower ranks. Neither
  \(L_2\) nor \(L_3\) is \(Y\)-invariant, since its
  outgoing gain of two exceeds the single next step.
  These are precisely the two clock escapes and
  original low flag equalities used by the
  [all-paid one-site exclusion](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site).
  That exclusion uses only these four low flags, the
  actual strictly reversed chronology and the paid
  low scalar moments. Thus \(\tau\le4\).
* At \(n=2,3\), put \(D_n=dK[Y]_{\le n-1}(y)\).
  This is an invariant rank-\(n\) subspace of \(L_n\),
  not merely a set of numerical pools. Indeed it is
  the direct sum of the actual signed fibre rows
  obtained by interpolation in the \(n\) distinct
  seed labels. Its outgoing gain of two already puts
  rank \(n+2\) in \(L_{n+1}\). Therefore
  \(\tau\le n+1\).

Consequently \(\dim L_4=5,\ \dim L_5=6,\ \dim L_6=7\).
Neither \(L_4\) nor \(L_5\) can be invariant by the
same outgoing inequality, so both actual one-rank
steps are their full \(Y\)-spans.

## 2. A single cyclic span with a bounded invariant part

For a finite-dimensional row space \(W\) with
\(\dim(W+YW)=\dim W+1\), define
\[
                 W_a=\{v:Y^i v\in W\ (0\le i\le a)\}.
\]
Here \(W_0=W\). The map \(Y\) induces injections
\(W_a/W_{a+1}\to W_{a-1}/W_a\) for \(a\ge1\).
Thus the first rank drop is one, all later drops
are zero or one, and the first equality makes that
space invariant. The final space \(U\) is the
largest invariant subspace of \(W\).
If there are \(r\) strict drops, take
\(h\in W_{r-1}\setminus U\); its first \(r\) marks
land successively in the \(r\) different one-rank
layers, producing \(W=U+hK[Y]_{\le r-1}(y)\).

Apply this to \(W=L_4\). The completed \(D_n\)
belongs to \(U\) by invariance. The paid outgoing
inequality from \(U\subseteq L_4\) gives \(k+3\le6\),
so \(n\le k\le3\). The two true \(Y\)-span
steps give the stated \(L_4,L_5,L_6\) identities.
No invariant-space assertion for any full flag
is made.

Since \(U\) is diagonal-invariant, it is the
direct sum of its subspaces in the true physical
clock fibres. In the ambient space modulo \(U\)
the clock still scales the fibre quotients by
their respective numerical labels. If the class
of \(h\) has \(q\) nonzero such components,
its first \(q\) marks are independent and span an
invariant \(q\)-space by Vandermonde. These
components do not identify different physical
stages. For \(q+k=5,6,7,8,9\), the whole invariant
space of that rank first fits in the actual flag
at index \(q+k-1\); if \(q+k<5\) it already fits
in \(L_4\), contrary to its rank-five cyclic
description. For indices \(7,8,9\) the
[reverse budget](../../lean/RKCert/ReviewedNative/ReverseFlag.lean)
and the terminal-zero condition give the exact
upper bounds
\[
               \dim L_7\le9,\qquad \dim L_8\le11,\qquad
               \dim L_9\le13.
\]
Here \(E_7,E_6,E_5\) have dimensions \(15,13,11\)
by [paid scalar separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean);
the [live terminal exclusion](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
puts \(e_t\) outside all three, so evaluation at
\(t\) really removes one dimension from their
annihilators. For ranks \(5,6,7,8,9\), the invariant
outgoing lower bounds in \(L_5,L_6,L_7,L_8,L_9\)
would be \(8,9,11,12,14\), respectively, exceeding
\(6,7,9,11,13\). Hence \(q+k\ge10\).
The rank-\(k\) invariant \(U\) occupies at most
\(k\) numerical fibres, so at least \(q-k\ge10-2k\)
components are outside its numerical support.

## 3. Original weighted products, without a pooled fit assumption

For \(w\in F_5\), the row \(dw\) is in \(E_8^\perp=L_6\)
by the true product and the \(d\)-budget \(5+8+3=16\).
It is supported on the physical seed sites, whose
labels are among those of \(U\). Write \(dw=u+hQ(y)\).
Every nonzero \(h\)-component at a clock outside
\(U\) makes \(Q\) vanish at that clock, since \(u\)
and \(dw\) are both zero there. There are at least
\(10-2k>6-k\) such distinct clocks, so \(Q=0\)
and \(dw\in U\). In particular if \(n=3\), or more
generally \(n=k\), then \(U=D_n\) and \(F_5\)
is uniform on each physical nonzero-\(d\) fibre.

For \(w\in F_j,\ 0\le j\le7\), each actually marked
row \(bY^a w\), \(0\le a\le 7-j\), is in \(E_8^\perp\):
the [pure rooted product law](../../lean/RKCert/ReviewedNative/GradedProducts.lean)
pays \(j+a+8+1\le16\). Write its modulo-\(U\)
fit \(hQ_a(y)\) of degree at most \(6-k\). The
successive comparisons \(Q_{a+1}=YQ_a\) are exact
because their differences have degree at most \(7-k\)
on the \(q\ge10-k\) distinct quotient components.
Hence \(\deg Q_0\le6-k-(7-j)=j-1-k\), unless it
vanishes. This last fit uses \(bw\), not \(ybw\),
and no division by a pooled signed weight.
