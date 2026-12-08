# Two polynomial-row exits for the remaining multiclock core

**Theorem.** Retain the original real width-19 aligned ordinary ERK12
full-spread two-escape multiclock chart and its
[core cubic structure](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md).
Use the true invariant \(d\)-line, escaping \(v=Ad\), pure
fifth head \(w=A((C-c_3I)v)\), and genuine row products
\[
 Bv=hP_1(c),\quad h\odot v=hG_3(c)+\lambda\sigma,\quad
 Bw=hS_3(c)+\mu\sigma
\]
of that theorem. Suppose the two complementary coefficients
vanish: \(\lambda=\mu=0\).
Then the following further exact statements hold.

1. If \(Bv\ne0\), write \(g\) for the number of distinct fixed
   Lobatto labels (the seven nodes \(0,1,Z(D_5)\)) that are
   roots of the true \(G_3\). Necessarily \(g\ge2\).
   If \(H\) counts physical \(h\)-active positions and \(N\)
   counts distinct numerical labels with nonzero pooled \(h\),
   then
   \[
   13-\deg G_3+\deg P_1\ \le N\le H\le10+g,\qquad N\ge11 .
   \]
   In particular the degree-two \(G_3\) with a genuinely
   affine \(P_1\) has exactly twelve singleton active rows,
   five honest fixed rows, and just two other raw quiet rows.
   If \(P_1\) is a nonzero **constant**, then \(G_3\) is
   necessarily cubic, and all three of its roots are fixed.
2. If \(Bv=0\), the simultaneous nonzero products
   \(h\odot v=hG_3\ne0\) and \(Bw=hS_3\ne0\) are **impossible**.

This retains the cases with one of the complementary
coefficients nonzero, the remaining quadratic/cubic
\(Bv\ne0\) branches, and other possible zero products when
\(Bv=0\). It is not the unrestricted stage exclusion; the
real ERK12 interval remains **19--20**.
The proof uses written exact dimension/moment arguments
and compact fixed-root arithmetic, not a new Lean-native
certificate.

Use true rooted grade equal to size minus one.
Here \(F(X)=XD_5(X)\),
\(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\),
and the genuine marker and square from the core theorem are
\[
 F(c)-e_{19}=a_0 d+v M_3(c)+w N_1(c),\qquad
 v^2=vR_3(c)+wQ_1(c).
\]
The fixed seven-node Lobatto rule \(\omega\) has all positive
weights and exact scalar moments through eleven, as in the
[fixed cardinal rule](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#3-original-honest-scalar-axes-and-the-three-linear-residuals).
An *honest* coordinate below means all true \(F_6\) reads
vanish, equivalently \(d=v=w=0\), not merely \(d=0\).
A row is *active* when its individual \(h_i\ne0\).
All fibre-local ranks are full since \(K=0\).

## 1. Ordinary fixed-weight subtraction and a sharp enough row budget

Suppose \(Bv\ne0\). The core theorem proves the nonzero fixed
divisor identity \(FP_1=G_3(M_3P_1+S_3N_1)\) and at least
eleven nonzero \(h\)-pools. At any active coordinate,
\(v_i=G_3(c_i)\) and \(b_i G_3(c_i)=h_iP_1(c_i)\).
At a silent living coordinate (\(h_i=0,b_i\ne0\)), all
\(d,v,w\) vanish from the three true diagonal products and
\(Bd=0\). It is honest, hence its nonterminal clock is a
root of \(F\) by the marker; literal terminal is at 1.

The scalar moments through degree eight of the row
\(bG_3(c)-hP_1(c)\) equal those of \(G_3(X)dX\):
the ordinary part has total scalar degree at most eleven,
and the second adjoint moments vanish through degree nine.
The row is supported precisely among the silent honest
living sites (zero entries allowed), all fixed labels.
Compare with the fixed scalar Lobatto rule, which also
integrates \(G_3(X)X^j\) for \(0\le j\le8\).
The resulting seven-site Vandermonde gives, at every
fixed label \(a\) with \(G_3(a)\ne0\),
\[
       \sum_{i:\ c_i=a,\ h_i=0} b_i=\omega_a>0 .
\]
Two such living honest peers on a clock would have equal
local \(1,d,v,w\) features, violating full local rank.
Thus every one of the \(7-g\) fixed nonroot labels requires
one distinct physical silent honest row with its fixed weight.

There are two additional mandatory raw quiet nonorigin
rows, separate from these and from all active rows.
One is literal stage 2 with \(d_2\ne0\).
The first-five theorem gives \(c_4=c_5\),
\(v_4\ne v_5,\ v_4\ne0,\ w_5\ne0\); both are nonhonest.
They cannot both be active, which would force equal \(v=G_3\)
there. At least one is \(h\)-silent and therefore raw
by the same diagonal products. It is different from stage 2.
Consequently
\[
                    H+(7-g)+2\le19,\qquad H\le10+g.           \tag{1}
\]
As \(N\ge11\), at least one fixed root is necessary.
If \(g=1\), (1) forces \(N=H=11\), so the active rows
are all at distinct clocks with individually nonzero pools.
The exact scalar moment difference between the full ordinary
rule and the fixed Lobatto rule is supported on these at most
eleven active labels and the one fixed root of \(G_3\).
Indeed every silent living fixed nonroot weight has just
been matched, and raw rows contribute zero ordinary weight.
The twelve zero moments through eleven force this difference
to vanish by Vandermonde.

But the actual nonzero affine \(P_1\) can miss at most one
active label; at least ten actual active singleton rows
have \(P_1(c_i)\ne0\), hence \(v_i=G_3(c_i)\ne0\) and
\(b_i\ne0\). Their clocks are outside the fixed root of \(G_3\).
The moment difference there is the nonzero active \(b_i\)
(the honest fixed contribution, if present, already matches).
This contradiction proves \(g\ge2\), regardless of individual
ordinary coefficient signs.

For the sharper degree budget define the two rational rows
\[
 {\cal H}(X)=\sum_i\frac{h_i}{X-c_i},\qquad
 {\cal B}(X)=\sum_i\frac{b_i}{X-c_i}
                 -\sum_{a\text{ fixed}}\frac{\omega_a}{X-a}.
\]
The original row products and just-proved fixed silent
weights match residues in
\[
                       G_3(X){\cal B}(X)=P_1(X){\cal H}(X).
                                                                    \tag{2}
\]
Indeed the residues of the two sides are respectively
\(G_3(a)(b_{\rm pool}-\omega_a)\) and \(P_1(a)h_{\rm pool}\)
(with \(\omega_a=0\) off the fixed set). Silent living
contributions cancel after multiplication by \(G_3\),
and each active contribution obeys the true product.
Both sides decay at infinity, so their polynomial difference
after all residues have matched is zero.
The actual ordinary moment difference through eleven gives
\({\cal B}=O(X^{-13})\), hence \({\cal H}\) by (2) decays at least as
\(X^{-(13-\deg G_3+\deg P_1)}\).
Since it is a nonzero rational function with \(N\) distinct
simple poles, its decay order is at most \(N\).
This proves the displayed degree and row bounds. If
\(\deg G_3=2,\deg P_1=1\), one has \(g=2\), and all
inequalities force \(H=N=12\). Then the five fixed
nonroot honest rows and the two extra raw quiet rows in
(1) use the remaining seven physical coordinates.
No repeated active label or other physical row is possible
in this particular case.

## 2. A constant \(P_1\) cannot use a quadratic \(G_3\)

Suppose \(P_1\) is a nonzero constant. By §1, \(G_3\)
has degree at least two, and all its roots are distinct
fixed roots of \(F\) by the fixed divisor identity.
Assume its degree is two. Use reflected variable \(Y=1-c\)
and \(\beta=bY=bA\). At every active coordinate
\[
           \frac{\beta}{h}=\frac{L Y}{P(Y)},\qquad L\ne0,
\]
where \(P(X)=(X-\alpha)(X-\gamma)\) is monic quadratic.
Its roots are two distinct nonzero numbers in
\(Z(D_5)\cup\{1\}\) (the additional reflected 1 is the
ordinary origin). All active coordinates are living and
have nonzero \(v=G_3\) and the exact read \(w=G_3S_3/P_1\);
in particular two active peers at the same clock would
have identical local features, so all active clocks are
distinct. Every quiet scored row in the paid reverse
comparison is genuine honest living at a fixed clock,
at most one per label.

These are exactly the original comparison hypotheses of
sections 1--3 of the
[rank-four living quadratic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md)
after its initial census, except the denominator may
include the reflected origin root 1. In those sections
the genuine lower row flags are \(L_3=hP_1(Y)\),
\(L_4=hP_2(Y)\), \(W=hP_3(Y)+\mathbb R\sigma\) in
polynomial-space notation; these hold here. The paid matched
inlet and the affine primitive \(VA\) force first reverse
four rows \(t,u,p,\text{quiet }p\). Its nonzero matched
accessory makes the actual \(V(AY-YA-A^2)=0\).
The cubic zero polynomial on new active clocks is
\(LX^2(X-p)+4P(X)Q_{\rm cal}(X)\), nonzero because the
two denominator roots are nonzero and not the active \(p\).
The three distinct roots \(t,u,a\) force the next quiet
match at \(a\). Thus \(p,a\) are distinct fixed interior
roots, neither a denominator root. The fact that these
matches cannot be the reflected origin follows from
literal physical order: origin is last in reverse order,
whereas at least eleven active clocks exist. Reflected
zero is never scored.

The exact elimination of the three paid ratios in that
proof depends only on the general monic quadratic
\(P=X^2-\mathsf S X+\mathsf R\). It gives a contradiction
whenever the three scalar factors
\[
\begin{split}
 3p^2-4p\mathsf S+6\mathsf R,\qquad
 ap^2-ap\mathsf S+2a\mathsf R-p\mathsf R,\qquad
 \mathsf R(p-a)(p^2-2p\mathsf S+4\mathsf R)
\end{split}
\]
are nonzero. The original exact polynomial elimination
does not use interior-specific signs and divides only by
the proven distinct and nonzero inlet guards.
We now check the enlarged finite set that includes a
possible denominator root 1. At split prime 113 the
five simple roots of \(D_5\) reduce to \(7,21,57,93,107\).
Among all 15 unordered pairs from those roots and 1,
and all ordered distinct other two *interior* roots
\(p,a\), there are 120 tuples. The products of the
three displayed factors over all those tuples reduce
to \(103,102,99\), all nonzero.
The leading coefficient of \(D_5\) is a unit, its full
split reduction is squarefree, and none of the five
interior reductions equals 1. The products therefore
certify every characteristic-zero tuple. The degree-two
case is impossible. This proves the stated constant
\(P_1\) consequence without an ordinary weight sign
or no-repeat premise beyond the derived active census.

## 3. The two simultaneously nonzero products when \(Bv=0\)

Now \(Bv=0\) and both \(G_3,S_3\) are nonzero in the
true row products. An active coordinate has \(v_i=G_3(c_i)\).
If \(G_3(c_i)\ne0\), then \(b_i=0\) and
\(Bw=hS_3(c)\) forces \(S_3(c_i)=0\).
Thus all active labels are among the roots of the two
polynomials of degree at most three, at most six labels.

Their individual \(h\)-pools are all zero by the ten
scalar zero moments and Vandermonde. Every active fibre
therefore has at least two active peers. At active peers
with that clock \(d=0\), \(v=G_3(c)\) is constant, so the
local \(E_6\) features are \(1,w\). The local full rank
permits at most two such peers, and forces different
\(w\)-reads. Their two \(h\)-reads are opposite nonzero
values, so their pooled \(h\odot w\) is nonzero at every
active label. The true total grade \(2+5+j\le11\)
gives zero moments of \(h\odot w\) through degree four,
requiring at least six nonzero pools. Hence exactly six
active labels occur: \(G_3\) and \(S_3\) both have degree
three with three distinct real roots each, disjoint,
and exactly two active physical peers at each label.

At a \(G_3\)-root the two active reads are living:
\(h_i S_3(c_i)\ne0\) implies \(b_i w_i\ne0\), and \(v_i=0\).
At an \(S_3\)-root both are raw with \(v_i\ne0\).
At all six pairs the square and marker differences give
\(Q_1(c)=N_1(c)=0\) because their \(w\)-reads differ, their
\(v\)-reads agree, \(d=0\), and neither peer is the
literal \(h\)-silent terminal. These affine polynomials
are therefore zero identically:
\[
              v^2=vR_3(c),\qquad F(c)-e_{19}=a_0 d+vM_3(c).
\]
All living sites have \(d=v=0\) and hence are on fixed
Lobatto labels. Their ordinary weight pools coincide
with the positive fixed rule by Vandermonde and the
exact scalar moments.
At each of the three living active \(G_3\)-root pairs
there is no third living peer: on all such living peers
\(d=v=0\), so local rank is at most two. Their clocks
cannot be zero, for the physical origin is a third
\(d=v=w=0\) read there (the two living active reads
have \(w\ne0\)). Nor can they be one, since literal
terminal alone has \(F(c)=1\) among living rows.
Thus all three \(G_3\)-roots are fixed interior roots.
Every other living label is \(h\)-silent and honest
(\(Bw=0\) there, with \(b_i\ne0\)); it has one literal
living row by full local rank and positive fixed pool.
The living zero must be the literal origin, since a
second honest zero read at its clock would contradict
local rank. These observations retain every possible
raw clock and ordinary sign.

## 4. The reverse paid chronology in this cubic-pair case

Use reflected \(Y\), true \(\beta=bY\), and the
[fibre-safe paid comparison](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#1-exact-lower-states-and-just-the-final-fourth-read).
Fold the equal-ratio raw active pairs at every \(S_3\)-root:
\(\beta/h=0\) on both. The documented strict copy-fold
preserves all cost-three states and their one final
advance, including the scalar moments with the pooled
amplitude (zero pooled \(h\) is explicitly permitted).
It retains the normalized nonzero active state on each
such label. The living active pairs at the three
\(G_3\)-roots cannot fold: their \(h\)-reads are opposite
and \(\beta\)-pool is a positive fixed ordinary pool
times a nonzero reflected clock. Equal ratios would
give zero \(\beta\)-pool.

The necessity part of that comparison produces the
actual matched reverse inlet, with three distinct
active labels \(t,u,p\) followed by the quiet score or
unequal-ratio contrast at \(p\). If a contrast is used,
the documented same-clock triangular change is only
in that comparison and commutes with \(Y\).
The first and second active ratios and the matched
active \(p\)-ratio are precisely
\[
 \frac{\beta_t}{h_t}=-\frac1t,\quad
 \frac{\beta_u}{h_u}=\frac{2t-p}{t(p-2u)},\quad
 \frac{\beta_p}{h_p}
           =\frac{3p^2-4p(u+t)+6ut}{tp(p-2u)}.               \tag{3}
\]
The denominator guards are the actual three-site
barycentric guards of that inlet; see the
[matched ratio calculation](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#1-the-fixed-living-quiet-labels-and-a-genuine-matched-reverse-inlet).

The first active \(t\) must be living by its nonzero
ratio. The matched clock \(p\) is fixed interior: an
unequal-ratio contrast is necessarily in a living pair,
whereas a distinct quiet score is a living fixed site.
The quiet score is nonunit and cannot be original
origin (last reverse position, with at least six active
labels, contrary to the three-successor inlet).
Hence \(t,p\) are distinct reflected roots of \(D_5\).
If the active \(u\) were raw, (3) would give \(p=2t\).
The fixed-root gate below excludes that equation for all
twenty ordered distinct interior pairs. Thus \(u\) is
living too. If the active \(p\) were raw, (3) would give
\(3p^2-4p(u+t)+6ut=0\), excluded for all sixty ordered
distinct fixed triples by the second gate. Therefore
\(t,u,p\) are the three actual distinct living active
labels, exhausting them. The match at \(p\) is their
living-pair contrast: no other living peer exists there.
The second actual living peers at \(t,u\) are still
retained, with genuinely different normalized ratios.

Use the calibrated true row and primitive from section
2 of the same [matched ratio calculation](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#2-a-second-matched-quiet-score-is-forced-before-any-further-active-clock):
\[
\begin{split}
 V&=(Y-p)[\beta(Y-p/2)+h(1-p/(2t))],\\
 VA&=(Y-p)[\beta Y(Y-p)/4+h Q_{\rm cal}(Y)],\\
 4t(p-2u)Q_{\rm cal}(X)
      &=tpu+[(t-p)(p-2u)-pu]X .
\end{split}                                                        \tag{4}
\]
This lower-state calculation uses only the true
\(L_3,L_4\) and the ratios (3), including the exact paid
fold and the matched clock contrast. Thus it also holds
here. The actual \(V=0\) on the first four retained
positions, so \(VA=0\) at the next. It cannot be one of
the second living peers at \(t,u\): there the different
\(\beta/h\) ratio and nonzero coefficient
\(Y(Y-p)^2/4\) in (4), compared to the earlier peer,
make \(VA/h\ne0\).
A quiet score off \(p\) also has nonzero \(VA\) by
(4) since its \(Y,\beta\) are nonzero, and there is no
third scored \(p\)-peer.

Hence the next retained position is a new raw active
label \(a\) among the three reflected \(S_3\)-roots.
Its ratio zero and actual \(VA=0\) give
\(Q_{\rm cal}(a)=0\). The affine polynomial is nonzero
because \(Q_{\rm cal}(t)=(t-p)/4\). Also \(a\ne0\) since
the displayed numerator at zero is \(tpu\ne0\).
Its actual \(V/h=(a-p)(1-p/(2t))\) is nonzero
(the distinct fixed \(p,t\) have \(p\ne2t\)).

As in the original comparison proof, the true
\(V(AY-YA-A^2)\) belongs to the paid fifth room.
Its complementary \(\sigma\) coefficient vanishes on
the matched contrast: \(D z=0\) for
\(D=AY-YA-A^2\), while the matched fourth defect
has nonzero \(\sigma z\) and \(hz=0\).
All relevant final reads are transferred by the paid
one-advance guarantee (the operands through cost three
copy). Its remaining \(h\)-multiplier of degree at most
three vanishes at the four distinct active labels
\(t,u,p,a\) by strictness. Thus it is zero on the
comparison. On the next retained position only \(a\)
among preceding rows has nonzero \(V\), while all
earlier \(VA=0\). The same commutator reads
\[
                             (Y-a)VA=0.
\]
It cannot be a second \(t,u\) living peer, by the
nonzero \(VA\) just found. Nor can it be a new raw
active label distinct from \(a\), since it would be
another zero of the nonzero affine \(Q_{\rm cal}\).
All raw repeats at \(a\) were already folded and there
is no new living active label. Thus it must be a quiet
score at clock \(a\). This next position exists because
two further distinct raw active labels remain.
Such a quiet score is a fixed living label. It is not
reflected zero (unscored) nor reflected origin (last
reverse position, while further active labels remain).
Hence \(a\) is a fourth distinct interior fixed root.

Finally the exact numerator in (4) would vanish for
the four distinct fixed interior roots \(t,u,p,a\).
This is excluded by the third fixed-root gate.

## 5. Exact finite fixed-root gates

At prime 113 all five simple roots of \(D_5\) are
\(7,21,57,93,107\), its leading coefficient is a unit.
The products, over the indicated complete ordered
distinct-root tuples, of
\[
              p-2t,\quad 3p^2-4p(u+t)+6ut,\quad
              tpu+[(t-p)(p-2u)-pu]a
\]
are respectively \(57,83,4\bmod113\), with 20,60,120
tuples checked. Since the reduction is fully split and
squarefree, every distinct characteristic-zero tuple
reduces to one of those distinct residue tuples after
extending a place of the splitting field. All three
expressions are therefore nonzero in characteristic
zero. No arbitrary tableau entry is reduced.

This contradicts the genuine paired-cubic chronology
in §4 and proves the second exclusion.
The compact attached replay checks both this complete
fixed-root enumeration and the denominator-with-origin
quadratic enumeration of §2.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
