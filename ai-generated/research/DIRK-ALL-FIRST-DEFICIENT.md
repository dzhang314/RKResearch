# The first-deficient interval: use the preceding plateau

**Independently audited written proof; not Lean-certified.** Fix
\(g=k-1\ge2\), \(m=2g^2+5g-1\), \(N=m+1=2k^2+k-3\).
Work with the [two-slack bank](DIRK-SUPPORTED-TWO-SLACK.md)
over a field of characteristic zero or greater than \(2m\).
We exclude the remaining allocation, in which the first central
plateau has internal split \((g-1,g-1)\).

The preceding plateau is saturated. After discarding its single
possible primitive-invisible error, it forces two degrees of growth.
The final plateau has already spent those two degrees. The only
escape would be a transfer confined to the discarded error line
through the earlier plateau. The shared scalar transfer proof shows that such a line
cannot accommodate the independent actual columns.

## The terminal transfer

Both slack units are spent at level \(g\). At the start of level
\(g+1\) the anchored flag has \(\kappa=g^2+2g-1\) and
\(s-d_a=g\). Thus \(d_a-\kappa_a\le1\) by
\(\dim(S\cap E)=s-(g+1)\le\kappa_a\), so the primitive reads
all \(g\) errors. The physical prefix there has length
\(b=g^2+3g-1\), followed by a full block \(J\) ending at
\(\ell=b+2g=m-g^2\).

Write \(P\) for a full annihilator of the errors \(W\) on these
\(\ell\) rows, \(T=PX,\ D=PB\); subscripts indicate shorter
prefixes, with the same notation for the restricted errors.
By the [full block argument](DIRK-HIGHER-GAIN.md),
\(\ker D\) is the supported column kernel of \(B_J\), invariant
under the clock. Its zero-clock part \(H=\ker D\cap\ker T\)
has \(h\le\lfloor g/2\rfloor\), since at most \(g\) zero clocks
exist and the fibers in \(J\) are even. At and after \(b\),
the primitive detects \(W\), so \(P_i\) is injective on the
generic pencil kernel \(\ker(T_i-nD_i)\) and at infinity.

The [common entrance](DIRK-TWO-SLACK-TRANSFER.md#common-entrance)
gives a nonzero rational transfer with full column rank \(r\),
\[
             P R(n+1)G(n)=T R(n)=n D R(n),                 \tag{1}
\]
with \(G\) invertible. Normalize \(R\) through \(b\) so it
is regular and full rank at infinity. The generic chain's
last-state projection is the shifted moving complement,
as every transition on that complement is invertible.

Every nonzero constant row combination of \(R\) has growth degree
at least \(-(m-1)\). Indeed the chain has generic nullity \(r\);
a maximal minor with all constant shift rows uses
\(\ell+tg-h-r\le m-1\) primitive rows. Such minors, for one
fixed independent row selection, give Plücker coordinates for
the kernel and hence for its last-state projection. Taking a row
minor of maximal growth through \(b\) as normalizing identity
expresses the entries of \(R\) with a common denominator of
degree at most \(m-1\).

### Two leading terms

Write \(G=G_0+G_1/n+O(n^{-2})\). It is regular at infinity
by the normalization and injectivity of \(P_b\) on \(\ker D_b\).
The full \(J\) gives
\(R_J=n^2 U+nV+O(1)\), with \(U\) of rank \(r\) on proper rows.
Indeed the [block pencil](DIRK-HIGHER-GAIN.md#the-two-intervals-force-at-least-three-degrees)
multiplied by \(B_J\) has degree-one right side of leading rank
\(r\) by injectivity modulo \(\operatorname{im}B_J\).
The original equation gives degree two and leading rank \(r\)
on proper rows, using clock preservation. The clock transfer on
these rows makes \(G_0\) similar to the clock restriction on this
leading plane, hence invertible and diagonalizable. The zero rows
stay regular by their shift equation since the error is regular
through \(b\).

Writing \(C=X_J,\ L=B_J\), we have
\[
 LU=0,\quad LV=CU,\quad UG_0=CU,\quad
 U(G_1+2G_0)+VG_0-CV=0 .
\]
For each eigenspace \(E_\xi\) of \(G_0\), the last equation
on the \(\xi\)-fiber gives \((G_1)_{\xi\xi}=-2\xi I\).
The constant term of \(E(n)=R(n+1)G(n)-XR(n)\in W\) cannot
vanish on a nonzero eigenvector \(z\in E_\xi\): on that fiber,
\[
                     (L E_{0,J})z=-\xi LVz\ne0 .             \tag{2}
\]
Indeed multiply the shift expansion by \(L\). The constant
terms from the regular part of \(LR_J\) cancel on matching
labels; the remainder there is \(LV(G_0+G_1)z\).

An immediate consequence will exclude the earlier block. No
nonzero constant row combination \(f\) of \(R\) of growth degree
\(d\le0\) can satisfy
\[
                   f(n+1)G(n)-x f(n)=O(n^{d-2}).            \tag{3}
\]
Its leading row \(l\) has \(lG_0=xl\), so \(x\ne0\).
At the next order restricting to \(E_x\) gives
\((d-2)xl=0\). But \(-(m-1)\le d\le0\) and the characteristic
is zero or greater than \(2m\).

## Shorten the preceding block

Level \(g-1\) has \(\kappa\) from \((g-1)^2\) to \(g^2-1\)
and split \((g-1,g-1)\). At \(g=2\) this is the saturated
level one, \(\kappa=1\) to \(3\), split \((1,1)\).
The shortening below then gives a head of length two and
a block of length two with one arrow. Let \(A,C\) now denote the physical
prefixes at its start and end, \(K=C\setminus A\).
The count \(\dim(S\cap E)=d_a\le\kappa_a\) gives
\(L_a\subset C_{\rm flag}\) and likewise \(L_c\subset C_{\rm flag}\),
using the notation of the [anchored flag](ANCHORED-CHRONOLOGICAL-RANK.md).
Thus their physical restrictions are the row spaces of \(D_A,D_C\),
and the primitive reads precisely \(g-1\) error dimensions at
both cuts. Write \(u=\dim W_A,\ v=\dim W_C\), so
\[
       g-1\le u\le v\le g,\quad
       |A|=(g-1)^2+u,\quad |C|=g^2-1+v .
\]

If \(v=g\), let \(w\in W\) span the kernel of the map
\(W\to D_C W_C\); in particular \(Bw\in W\) through \(C\).
If \(u=g\), \(w\) is nonzero on \(A\); if \(u=g-1\), it
vanishes there because \(D_A\) reads every visible error.
When \(v=g-1\) no quotient is needed, and \(w\) is omitted.

For \(u=v\) the physical block \(K\) has length \(2(g-1)\),
so is full, square zero of rank \(g-1\), commuting with its clock.
When \(u=g-1,\ v=g\), quotienting \(K\) by \(w_K\) restores
those same properties. To see this, in the notation of the
[anchored fiber proof](ANCHORED-CHRONOLOGICAL-RANK.md#how-much-can-repeated-clocks-cost),
\(U|_K=V|_K\) has dimension \(g-1\), is clock invariant,
and belongs to the left kernel of \(B_K\).
It annihilates \(w_K\) since the physical \(L_c\) rows are
\(D_C\) rows and \(w\) vanishes earlier. Each clock-supported
basis row \(\lambda_K\) of this space has a same-clock preimage
under right multiplication by \(B_K\) also annihilating \(w_K\).
Indeed choose \(\lambda\in L_c\cap E_{\rm flag}\) with that
restriction. Then \(\mu=\lambda T_{\rm flag}\in R_{\rm flag}\)
annihilates \(W\). The off-clock part of \(\mu|_K\) belongs to
\(V|_K\) by the anchored fiber proof, so dropping it preserves
both the image and annihilation of \(w_K\).

These \(g-1\) rows and their preimages are independent by
multiplication by \(B_K\). Thus they span the \(2(g-1)\)-dimensional
annihilator of \(w_K\) and give a clock-homogeneous basis in
which right multiplication is \(g-1\) length-two arrows.
In particular \(X_K,B_K\) descend to the quotient by \(w_K\)
with the asserted properties.

If \(u=v=g\) we need one correction for \(X\).
The \(g\)-dimensional \(\ker D_C\) projects onto just the
line of \(w_A\): it contains the \(g-1\) independent supported
directions of \(\ker B_K\) as well as \(w_C\).
Thus the leading restriction of \(R\) to \(A\) lies in this
line. It cannot vanish on any nonzero eigenvector of \(G_0\)
by (2) and visibility through \(A\). The leading shift on such
an eigenvector therefore gives \(X_Aw_A\in W_A\).
Let \(x\in W\) lift it and write \(\delta=X_Cw_C-x_C\),
supported on \(K\). In fact \(B_K\delta_K=0\). For
\(\lambda\in L_c\cap E_{\rm flag}\) the anchored commutator
gives \(\lambda X\in L_c\); all its physical rows annihilate
\(w_C\). Hence \(\lambda\delta=0\). These restrictions
\(\lambda|_K\) span the row image of \(B_K\) by the plateau
decomposition \(L_c=L_a+(L_c\cap E_{\rm flag})\) and full-block
equality.

In either \(v=g\) case eliminate \(w\) on its first nonzero
pivot row and delete that row. For \(v=g-1\) do nothing.
The shortened head has length \(g(g-1)\) with \(g-1\) visible
errors, and the shortened block has length \(2(g-1)\).
Write primes for the projection, using zero insertion before
applying the matrices. Then \(B'\) is triangular, \(X'\)
diagonal. On the block \(L=B'_K\) is square zero with image
equal to kernel, and commutes with \(X'_K\).

The projected primitive on both prefixes is well defined modulo
\(W'\) since \(Bw\) belongs to \(W\) there. More explicitly
\(P'B'\) after projection identifies with \(PB\) up to invertible
row operations, since \(P'\) after projection annihilates
exactly \(W\) at either cut. Thus the head primitive kernel
has dimension \(g-1\), and the end primitive kernel consists
of the \(g-1\) supported kernel directions of \(L\).
Write \(Y\) for the projection of \(R\). The equations become
\[
 Y(n+1)G-nB'Y\in W',\qquad
 Y(n+1)G-X'Y-\delta l\in W',
\]
where \(\delta=0\) except possibly for \(u=v=g\), and then
\(l\) is the row removed as coefficient of \(w\). It has
nonzero constant term by the leading restriction proved above.

## The correction cannot supply a leading shift

Use \(A'\) for the shortened head and \(K\) for the shortened
block. Let \(F\) lift errors on \(A'\) to \(K\), and put
\(A_* = B'[K,A']-F B'_{A'}\). On the head primitive kernel,
\(A_*\) is injective modulo \(\operatorname{im}L\): otherwise
a nonzero head kernel vector would extend to the end primitive
kernel, which is supported on \(K\).

If \(Y_{A'}\ne0\), let \(a\le0\) be its growth degree. Its leading
matrix is columnwise in the head primitive kernel. The exact
block equations, writing a plus for shift, are
\[
 \begin{split}
 Y_{K,+}G &= nL Y_K+ n A_*Y_{A'}+ F Y_{A',+}G,\\
 Y_{K,+}G-X'_K Y_K&=F(Y_{A',+}G-X'_{A'}Y_{A'})+\delta_K l .
 \end{split}
\]
Multiplying the first by \(L\) proves that \(LY_K\) has
degree \(a+1\) with nonzero leading matrix \(M\), since
\(L A_*\) is injective on the head primitive kernel and \(G_0\)
invertible. The same equation then gives degree \(a+2\) for
\(Y_K\), with leading matrix \(Z\) satisfying \(ZG_0=M\).
Multiplying the second equation by \(L\), using \(L\delta_K=0\)
and clock commutation, gives \(MG_0=X'_K M\).
Hence \(ZG_0=X'_K Z\). The entire left side of the second
equation has degree at most \(a+1\le-1\), since \(Y_K\) is
regular. It follows that \(\delta=0\): in the only correction
case \(l\) has nonzero constant term.

Now a row of \(Y_K\) attaining \(a+2\) has clock error of
degree at most \(a\), contrary to (3). Thus \(Y_{A'}=0\).
The first block equation and \(L^2=0\) give \(Y_K=0\) as
well. In summary \(R\) through \(C\) is either zero
(\(v=g-1\)) or a multiple of the lost error \(w_C\)
(\(v=g\)).

## The earlier error line

There is now a prefix \(F\subseteq\{1,\ldots,b\}\) seeing all
\(g\) errors with
\[
           R_F=w_F s(n),\qquad X_F w_F,\ B_F w_F\in W_F .
\]
For \(v=g\) take \(F=C\); the clock condition follows directly
from the shift on this line. If \(v=g-1\) extend \(C\) to the
first prefix where all errors are visible, taking \(w\) spanning
the prior invisible error line. Until its last row the transfer
remains zero: both errors vanish there and a first nonzero exact
row is impossible by (1), triangularity and invertibility of \(G\).
At the new row \(w_F\) is supported on the last axis, giving
the assertions. In either case \(s\ne0\), since otherwise the
errors would vanish everywhere and no first nonzero row could
exist.

The [first-deficient numerator argument](DIRK-TWO-SLACK-TRANSFER.md#discharging-the-numerator-hypothesis)
uses the first nonzero adjusted row to reduce this rational
transfer to a scalar line with numerator dividing \(n\).
The full \(J\) has already supplied its two-degree gap, so
the [same sample obstruction](DIRK-TWO-SLACK-TRANSFER.md#the-shared-scalar-obstruction)
applies. There is no further cubic classification.

[Earlier expanded proof](https://github.com/dzhang314/RKResearch/blob/0fb4f1030ad4203bb286282fedb5dfc6b2157e37/ai-generated/research/DIRK-ALL-FIRST-DEFICIENT.md).

## Consequence for the uniform stage count

The two-slack continuation covers the other allocations at the same
threshold. The same argument includes the grade-eighteen
entrance for the third gain. This gives \(d_1=3\), \(d_2=6\), and \(d_k=2k^2+k-3\) for every \(k\ge3\)
in the [balanced count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).
For each improved layer \(k\ge5\), the new count adds one stage at order
\(2d_k\) and two at every higher order. In particular:

| Order | Previous floor | New floor |
| ---: | ---: | ---: |
| 104 | 353 | 354 |
| 105 | 358 | 360 |
| 128 | 484 | 486 |
| 256 | 1,344 | 1,350 |

The [exact replay](dirk-higher-rank-count.py) checks the counting
arithmetic, not the rank proof. The characteristic requirement of each
local application follows from \(p\ge 2N\) and invertibility of \(p!\).
The cleared tall condition forces that invertibility; reduction modulo
a maximal ideal therefore gives the same bound over any nonzero
commutative unital ring, without changing the number of stages. Only
linear word conditions are needed. The [general Lean theorem](../lean/RKCert/ReviewedNative/Chronological/DIRKWordThirdGainClosed.lean)
certifies this count for every word order at least twelve, including
1,350 stages at order 256.
