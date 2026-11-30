# An actual low backward multiplier closes the regular two-internal ERK12 chart

**Result.** A real strict explicit eighteen-stage tableau of ordinary
order at least twelve, exactly two internal zero output weights, and
\(f_6=7\) cannot have both
\[
              \dim(F_5\cap\ker B)=1,\qquad
              \operatorname{Ann}(E_6)\text{ non-clock-invariant}.
\]
This is independent of \(f_4\) and excludes the literal 4/5
same-clock split, including unequal living and ghost amplitudes.
It shortens the earlier full-quartic exclusion and makes no
global distinct-clock assumption. The exact two-zero charts
with \(f_6=6\), invariant \(W\), or larger grade-five ghost room
are not all settled.

We also give a dimension restriction for the noninvariant
two-dimensional grade-five ghost room: its live grade-five
coefficient space is necessarily \(pP_2\) with \(\deg p\le1\),
so it cannot have the full five-dimensional clock spread
allowed by the first placement packet.

## 1. Real equality flags and the fixed two-ended marker

Use the
[two-ghost placement theorem](../erk12-eighteen-two-ghost-placement/README.md).
Grade is tree size minus one; \(b\) is the output row,
\(B=\operatorname{diag}(b)\), \(C=\operatorname{diag}(c)\),
and \(Y=I-C\). Here \(G=\ker B\) is the two-internal-ghost
coordinate space. At \(f_6=7\) the full \(W=\operatorname{Ann}(E_6)\)
equals the genuine \(L_5\), with
\[
    bA=bY,\quad c_{18}=1,\qquad
    L_j=hP_{j-2}(c)\ (2\le j\le5),\quad h=2bYA-bY^2 .
\]
Both \(b\) and \(h\) are zero at the ghosts, their entire axes
belong to \(F_6\), and \(w_i=h_i/b_i\) on living rows.
Take the numerical \(w\) to be zero on the ghosts.
Noninvariance gives at least five active numerical labels of
the row \(h\) and forbids any nonzero localized row in \(W\).

First we allow the slightly more general premises
\[
                    F_6=G+wP_4(c),\qquad
                    F_3\text{ has a nonzero living read}.      \tag{1}
\]
In particular the first premise holds in the stated
one-ghost-direction chart. Since all true pure reads vanish
at the literal origin, \(w_1=0\). Also \(w_{18}=0\) by the
actual \(h\)-formula and the strict last column. Thus both
\(e_1,e_{18}\in E_6\); all \(F_6\) vanishes at both physical
endpoints. Their anchored scalar models are therefore
\((X-1)D,XD\), where \(D=L_6'/42\) is the fixed degree-five
Lobatto factor normalized at 1. Both endpoint weights
normalize to \(1/42\). This uses true grade-six pairs, not
markers at all numerical peers with these clocks.

Write \(N\) for the distinct \(w\)-active living labels.
In the one-ghost-direction case \(N\ge11\) already.
For the general premises (1), the same bound follows
directly from the two orders of head pools. The first
moments \(b C^j w\) vanish for \(0\le j\le9\) by
\(h\in L_2\). For the squares use the **genuine grade-six**
\(wP_4(c)\) in (1) tested by \(h C^j,\ 0\le j\le3\).
It gives all square moments \(b C^k w^2=0,\ 0\le k\le7\),
by distributing \(k\) between those two powers.
On an actual living fibre the \(E_6\) reads are spanned
by \(1,w\), by (1). If \(N\le8\) both pools vanish
label by label; each nonzero localized \(h\) piece
would annihilate \(E_6\), impossible.
If \(N=9\) or 10, the first pools still vanish, and
the square pools have a nonzero numerator of degree
at most \(N-9\le1\) over the head hull derivative
(otherwise the same localization contradiction).
The actual terminal model \(XD\) equals \(wQ_R\)
on heads for \(\deg Q_R\le4\), with sign absorbed.
Pairing this identity at each head label with \(h\)
makes \(Q_R\) times that label's square pool zero.
At least eight such pools are nonzero, so \(Q_R=0\);
this would put \(N>6\) distinct labels in \(Z(XD)\).
Consequently \(N\ge11\).

Name the pure head coefficients of the actual endpoint
axes \(Q_L,Q_R\in P_4\), consistently with their
signs in the pure remainders. The literal relation
\((I-C)e_{18}+Ce_1=0\) has cancelling scalar models.
On the living head it gives the polynomial identity
\((1-X)Q_R+XQ_L=0\) by \(N\ge11\).
So \(Q_R=XQ,\ Q_L=(X-1)Q\), \(\deg Q\le3\).
Subtract the two true pairs, absorbing a sign.
The exact result is
\[
       D(c_i)=w_i Q(c_i)\text{ on every living head},\qquad
       D(c_i)=0\text{ at every living nonendpoint dormant}.
                                                               \tag{2}
\]
Neither conclusion asserts that a ghost clock is a root,
or that a head cannot share its numerical clock with a dormant.

## 2. A genuine marked product forces a polynomial on the head

The key observation does not use a square or a forward
correction of the later ghost. For any actual numerical
pair with value \(z\in E_3\), the literal product of
\(z\) with any vector of \(E_6\) belongs to \(E_9\).
Hence
\[
               (h\odot z)\,E_6=0.
\]
The grade of \(h\) is exactly the affordable backward
two, and the total numerical test grade is \(3+6=9\).
Since the full annihilator is \(W=hP_3(c)\), there is a
scalar polynomial \(S\) of degree at most three with
\[
                  h_i z_i=h_i S(c_i)\quad\text{at every row}.
                                                               \tag{3}
\]
Thus all actual \(E_3\) reads are polynomial on the
effective head. Repeated numerical labels do not affect
this paid transfer: divide only by the actual nonzero
\(h_i\) at the indicated row, never by a pooled score.
The companion small Lean module checks this abstract
multiplication/annihilator transfer. It does not assert
that its tableau-grade hypotheses are machine-proved here.

Choose a true \(v\in F_3\) with nonzero living read, as in
(1). Its living \(F_5\) representation is contained in
\(wP_3\) because \(BF_5\subset W\), whether or not equality
holds. The two genuine clock shifts of \(v\) in \(F_5\)
then force \(v=wR(c)\) on all living rows with \(R\)
nonzero of degree at most one. Indeed polynomial comparison
of each shift has degree at most four on \(N\ge11\) active
labels. Equation (3) also gives \(v=P(c)\) on the head,
with \(P\ne0,\ \deg P\le3\). Comparing with (2) yields
\[
                            R D=P Q                             \tag{4}
\]
as an exact polynomial identity of degree at most six.

There are only the following actual fits. If \(R\) is
constant, or affine and coprime to \(P\), (4) gives \(P\mid D\);
the fitted head is \(wR=P\), including all its true reads.
Otherwise \(R\mid P\). Write \(P=R U\), \(\deg U\le2\),
so (4) gives \(D=UQ\). Off the root \(\rho\) of \(R\),
the head fits \(w=U\). If the fit holds on every actual
head we use it, with \(U\mid D\).
If any head at \(\rho\) disagrees, (2) and \(D=UQ\)
force \(Q(\rho)=0\). The fixed \(D\) is squarefree
and \(U(\rho)\ne0\) in this event. Thus \(RU=P\mid D\),
and the original fit \(wR=P\) is valid on all heads,
including the actual effective pole where both sides are
zero. This is a rowwise guard, not a claim that \(R\)
is invertible on the head.

## 3. Exact living reverse primitive forces the obstruction

In every case we obtained \(wL=P_*\) at every actual
living head, with \(0\ne P_*\mid D,\ \deg P_*\le3\) and
\(\deg L\le1\). Use the original living weighted transpose
\(T=B_L^{-1}A_{LL}^{\mathsf T}B_L\) in strict reversed
physical order. It is not claimed to have ordinary
order twelve. The true low rules from the placement
theorem give its scalar primitive plus \(w\)-error
through input degree four, and advance \(w\) times a
quadratic to \(w\) times a cubic, exactly from \(L_5\).
Consequently
\[
                 Y\big(P_*(1-Y)-wL(1-Y)\big)
\]
has its exact scalar primitive at all living dormant
receivers. The actual grade requirements are scalar
degree at most four and head multiplier degree at most
two. This input is zero at every head and at the actual
reverse origin. It has nonzero read \(P_*(0)\) at the
actual reverse terminal. Thus it has a first nonzero
dormant read in the physical reverse chronology.
By (2) the clock there is a fixed omitted \(D\)-root
in reverse \(Y\), or the literal last 1; the omitted
guard follows from the nonzero scalar read there.
Strictness makes its advance zero at that row, forcing
\(J[Y P_*(1-Y)](y)=0\). This is the already verified
[fixed omitted-factor primitive](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate),
including endpoint 1. In degree zero the same statement
is just the nonzero primitive of a nonzero multiple of
\(Y\) at a nonzero clock. This contradiction proves that
the two general premises (1) cannot both hold.

To discharge (1) in the regular one-direction branch,
the placement theorem supplies \(F_6=G+wP_4(c)\)
and \(d\) ghost-supported with \(d_2\ne0\).
Take \(v=A(d/d_2)\). If both ghost defect reads
are nonzero they have equal amplitudes and \(g\ne3\);
otherwise the only dirty ghost is stage 2.
In both cases the genuine \(d_3=0\) and
\(c_2 A_{32}=c_3^2/2\) show \(v_3=A_{32}\ne0\)
by origin nonduplication. If physical 3 is the silent
ghost, a ghost-only \(v\) would lie on the sole line of
\(d\) in \(F_5\), whereas \(v_2=0,\ v_3\ne0\).
Thus it has a nonzero living read even at that placement.
This finishes the whole branch, irrespective of the
previous finer classification of the 4/5 same-clock split.

## 4. The larger grade-five ghost room has only the small clock spread

For this section assume \(f_6=7\), \(W\) noninvariant and
\(\dim(F_5\cap G)=2\). The two ghosts are internal and
\(G\subset F_5\). The living \(F_5\) fits \(wS\) with
a three-dimensional \(S\subset P_3\), since \(BF_5\subset W\).
The living grade-four coefficients form a subspace
\(S_4\subset P_2\) by their true first clock shift into
\(wS\); degree comparisons here need only the five
distinct \(W\) marks. Thus \(S_4+XS_4\subset S\).
If \(\dim S_4=3\), \(S_4=P_2\) and this is impossible.
If \(F_3\) has a nonzero living read, it and its next
clock mark are independent on the living head (a nonzero
polynomial coefficient of degree at most one cannot be
supported on one of the five or more labels), giving
\(\dim S_4\ge2\). Otherwise \(F_3=G\) by \(f_3\ge2\).
Its genuine invariant rank two through grade three makes
the outgoing Hermite gain at least two, so \(f_4\ge4\)
and again the living projection has rank at least two.
Thus \(\dim S_4=2,\ S_4+XS_4=S\). The polynomial
rank-one clock-escape lemma gives
\(S_4=pP_1\), \(S=pP_2\) for a nonzero \(p\) of degree
at most one. In fact no nonzero finite polynomial space
can be invariant under multiplication by \(X\), so this
is the ordinary length-two chain. Hence
\(\dim(S+XS)=4\), not five.

An additional \(F_6\) direction outside \(G+wpP_3\)
and any \(F_3=G\) alternative still require separate
analysis in this larger ghost-room chart. In particular
this packet is not a claim of the unrestricted order-twelve
nineteen-stage floor.
