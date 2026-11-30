# The untight minimum rank-two living core must also be the terminal pair

**Result.** Assume strict real width-eighteen ERK order twelve,
exactly two zero output weights, noninvariant \(f_6=6\), forward
\(r=2\), both true ghost axes in \(F_5\), and the minimum actual
backward rank \(\dim L_5=4\). Then its one-dimensional living
invariant core must be a uniform opposite pair containing physical
terminal, even if true \(E_8\) is not the clock comparison.
The terminal-pair chart itself remains open. Together with the
[minimum-rank ingress](../erk12-eighteen-two-ghost-f6six-minimum-r2-k2/README.md),
this removes all other \(r=2,k=2\) minimum-backward core geometries.
It is not an unrestricted stage bound.

Use grade equal to rooted size minus one. Write \(C=\mathrm{diag}(c)\),
\(Y=I-C\), \(B=\mathrm{diag}(b)\), \(G=\ker B\), and
\(h=2bYA-bY^2\). By the cited ingress we may assume
\(f_4=4\) and true \(E_8\) has rank sixteen, strictly exceeding
the comparison \(K=\mathcal E_8\) of rank fifteen.
Write the invariant core as \(U=G+\mathbb R u\), with
\(u\) at one numerical clock \(\theta\) and zero on both
ghost axes, and the head \(w\in F_4\), also zero on the
raw ghosts. We have \(F_3=G\) with physical ghosts 2 and 3,
\(F_5=U+wP_1\), \(F_6=U+wP_2\), and
\[
\begin{split}
 W&=\operatorname{Ann}(E_6)=\mathbb R Bu+hP_3,\\
 \operatorname{Ann}(E_7)&=\mathbb R Bu+hP_2,\\
 \operatorname{Ann}(K)&=\mathbb R Bu+hP_1,\\
 \operatorname{Ann}(L)&=\mathbb R Bu+\mathbb R h,
                      \qquad L=\mathcal E_9,\\
 \operatorname{Ann}(E_8)&=hP_1 .
\end{split}
\]
Here \(P_j\) denotes scalar polynomials through degree \(j\);
all products of stage columns are numerical entrywise products.
In particular
\[
             K=E_8\cap\ker(Bu),\qquad
             h\text{ uses at least five effective clocks}.
                                                        \tag{1}
\]
The actual \(bA=bY\) gives \(c_{18}=1,h_{18}=0\).
Neither true \(E_8=K\) nor reverse rooted order is assumed.

## 1. Actual local rank and the possible extra square

Let \(m\) be the number of **living physical** rows at
\(\theta\), including any other peers with zero \(u\).
On this fibre comparison \(L=P_9(c)+U+wP_5\) reads exactly
\(\langle 1,u,w\rangle\). Its only localized annihilator
is \(Bu\), because \(h\) is multiclock. Thus that local
rank is \(m-1\) and \(m\le4\).
Every other living fibre has full comparison read
rank in \(\langle 1,w\rangle\), hence at most two physical
peers, with different \(w\) if two. These are statements
about actual repeated clocks, not generic rank.

If both \(u^2\) and \(uw\) lie in \(L\), the local room
\(\langle 1,u,w\rangle\) is invariant under multiplication
by \(u\). Its unique local annihilator \(Bu\) is then an
eigenrow of that multiplier, so all **nonzero** \(u\)
amplitudes are equal. Conversely, if \(u\) is nonuniform,
at least one of the two genuine localized grade-eight
pures \(u^2,uw\) lies outside \(L\); it spans the extra
direction of actual \(E_8\) modulo \(K\).
Thus for a nonuniform core the actual numerical square
\(w^2\) is in \(K\) modulo a vector supported at \(\theta\).
The extra vector is an actual pure localized product,
which is zero at any row with \(u=0\).

There are at least six effective forward head labels
modulo \(U\): the three formal scalar comparison
relations in \(L=P_9(c)+U+wP_5\) have distinct leading
scalar degrees, so there is no pure head polynomial
identity of degree at most five. In particular at
least five of those labels are off \(\theta\).

## 2. Uniform cores

A uniform nonzero \(u\) is a multiple of a literal
indicator. Its support has at least two living rows
by the paid \(bu=0\) and at most three because its
local comparison reads on that support have rank
at most two (\(1,w\)); four supported rows would
give two localized annihilators.
If the support has three members, their actual \(w\)
values must be distinct. Indeed their ordinary pool is
zero and so is their \(bw\) pool by the true \(buw=0\).
Two values would make each amplitude pool zero, requiring
a forbidden singleton pool; one would give two local
annihilators. Consequently \((Bu)w^2\ne0\) on this triple
by the three-node Vandermonde matrix.

If terminal belongs to the triple, gauge \(w_{18}=0\).
The true \(Bw\in\operatorname{Ann}(E_7)\) then has no
\(Bu\) coefficient, since \(h_{18}=0\) and \((Bu)_{18}\ne0\).
Thus \(Bw=hR_2\) for a genuine polynomial of degree at
most two. Using the truly paid \(h(uw)=0\), and that
the whole \(u\) support is at \(\theta\), gives
\[
                 (Bu)w^2=(Bw)(uw)=R_2(\theta)h(uw)=0 ,
\]
contradiction.

If terminal is outside the triple's support, its literal
axis belongs to \(E_6\) by \(W\) and has the fixed
model \(F=XD_5\), where
\[
 D_5=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Moreover \(uw\in K\), since it is an actual grade-eight
pure and \(b u^2w=u_{\rm mask}\,buw=0\).
Its next clock shift is a scalar multiple of itself,
so both are genuinely terminal-zero grade-eight pures
in \(K\). The checked
[terminal-zero one-shift leakage](../erk12-eighteen-two-ghost-f6six-square-pole/README.md#2-a-terminal-zero-one-shift-leakage-lemma)
applies with the same fixed first relation
\((X-1)XD_5\), and the head degree for this \(r=2\)
case is four. It makes \(uw\in U+wP_4\) purely.
Localization and the at least five head labels off
\(\theta\) make its degree-four head coefficient zero.
Thus \(uw\in U\), forcing uniform \(w\) on the triple,
contradiction.

A uniform support is therefore a pair. Its actual
weights oppose, and \(buw=0\) lets us clear \(w\)
on the pair by its uniform indicator. Then \(w^2\in K\)
by (1). If terminal is outside, its literal marker
again has model \(XD_5\), and the same fixed square
and feature count of the
[minimum ingress](../erk12-eighteen-two-ghost-f6six-minimum-r2-k2/README.md#2-tight-grade-eight-forces-the-one-living-pair-to-contain-terminal)
now applies without true \(E_8=K\): it used only
\(w^2\in K\), the literal marker and the absence
of repeated offmask features. This is impossible.
All uniform cases therefore give precisely the claimed
terminal pair.

## 3. Nonuniform core, terminal inside its support

In this case \(\theta=1\). Again gauge \(w_{18}=0\);
as above \(Bw=hR_2\).
The true \(h\)-tests of \(u^2,uw\) give
\[
 (Bu)(uw)=R_2(1)h(u^2)=0,qquad
 (Bu)w^2=R_2(1)h(uw)=0.
\]
Thus \(uw,w^2\in K\) by (1), so on the actual
clock-one fibre multiplication by \(w\) preserves
\(\langle1,u,w\rangle\). Its annihilator \(Bu\) is a
\(w\)-eigenrow; because terminal is in its support,
\(w\) is zero on the entire \(u\) support.
This support needs at least three rows: with two
nonzero amplitudes the paid \(bu=bu^2=0\) would
make the amplitudes equal. It cannot have four,
since on the support comparison reads only
\(\langle1,u\rangle\), giving at least two localized
annihilators. So exactly three are supported and
their nonzero \(u\) amplitudes are distinct:
two nonzero values would each need zero ordinary
pool by \(bu=bu^2=0\), leaving a singleton.
There may be one other same-clock row with \(u=0\).

Since \(h_{18}=0\) and the actual \(hu,hu^2\) are
zero, the two remaining distinct nonzero amplitudes
force \(h=0\) individually at both other support rows.
The ordinary weight pool of the three rows is
nonzero by the Vandermonde test with \(1,u,u^2\).
Their full indicator \(\chi\) belongs to true \(E_6\):
it kills \(Bu\) by the ordinary pure mean, and it
kills every genuine \(h\)-mark.
Its true scalar model is proportional to \(XD_5\)
from its origin anchor and the five actual
\(1-X\)-marked ordinary moments. Comparing all three
distinct \(u\) reads where \(w=0\) gives the normalization
and removes the \(u\) component:
\[
                         (XD_5)(c)=\chi+g+wQ,quad
                           g\in G,\quad\deg Q\le2 .
\]
This is an actual pooled marker, not the literal
terminal axis. Its \(C-I\) mark gives the same fixed
first comparison relation. In the known square
\(w^2\in K\), reduce the scalar part to degree at
most six by the two comparison relations; the true
origin gives its zero at 0 and its three core
reads give zero at 1 and zero \(u\) coefficient.
The result is
\(w^2=H(c)+g_2+wT\), \(\deg T\le4\), with
\(H=\zeta X(1-X)D_4\) for the fixed adjacent Jacobi
\(D_4\).

The thirteen living features off the three supported
rows are all distinct: any offsupport local contrast
in \(L^\perp\) would contradict that its only localized
line is \(Bu\) on the support.
They obey \(XD_5=wQ\).
If \(Q=0\), six roots give at most twelve features.
If \(H\ne0\) and \(Q\ne0\), the degree-twelve square
eliminant is nonzero by the fixed \(D_4,D_5\)
coprimeness and again has capacity at most twelve,
with a shared root paying two multiplicities for
its at-most-two amplitudes.

If \(H=0\), offsupport all head values fit \(T\) on
their support. The true first head moments through
degree seven and distinct fits force at least nine
such labels, so \(XD_5=TQ\) as a polynomial identity.
Form the true grade-five input \(M(T-w)\) where
\(M=X\) if \(T(0)\ne0\), otherwise \(M=1\), clearing
both raw ghost axes. Its nominal scalar \(MT\) is
nonzero and has fixed omitted-root primitive
at every nonzero offsupport mismatch and at 1.
Choose a real \(u\) correction clearing the first
of the three physical support rows. The input
at a second support row cannot also be zero
because the support amplitudes differ and
\(T(1)\ne0\).
If the first remaining mismatch is offsupport,
strictness gives zero output where \(F_6\)
vanishes, impossible by the omitted-root gate.
If it is the second support read, the two exact
zero outputs at the first and second supported
rows have different \(u\) amplitudes and \(w=0\).
Comparison gives \(J[MT](1)=0\), equally impossible.
This excludes nonuniform terminal support.

## 4. Nonuniform core, literal terminal marker outside its support

Here \(e_{18}\in E_6\) and
\[
          F(c)=e_{18}+g+\alpha u+wQ(c),\qquad
            F=XD_5,\quad\deg Q\le2 .
\]
By section 1 the extra true \(E_8\) direction is
a local product at \(\theta\), zero at any \(u=0\)
row, in particular the actual terminal.
The square comparison away from \(\theta\) is
\(w^2=H+wT\), \(H=\zeta X(1-X)D_4\), \(\deg T\le4\):
write \(w^2\) as an element of \(K\) plus the extra
local product and remove the two fixed comparison
relations. The product and every other pure term
are terminal-zero, and the four ordinary moments
give the anchored Jacobi line.

If \(Q(\theta)\ne0\), change \(w\) by a multiple
of the actual \(u\) to absorb \(\alpha u\).
On all nonterminal \(\theta\)-peers its value is
now constant \(F(\theta)/Q(\theta)\). If the
terminal shares this numerical clock, it has
\(w=0\) and is still a distinct literal marker.
Thus the local square is in \(\langle1,u,w\rangle\),
so \(Bu\) kills it and \(w^2\in K\).
Comparing the distinct nonzero \(u\) amplitudes
at the core removes its \(u\) coefficient.
If \(\theta\ne1\), the three nonuniform supported
rows are all the actual \(\theta\)-peers:
the marker representation makes \(w\) affine in \(u\)
there, so local rank two gives \(m=3\).
If \(\theta=1\), there can be at most four peers
including terminal. In either case at least
thirteen distinct nonterminal features satisfy
the actual equation \(F=wQ\), counting the
uniform nonterminal core output as one feature.
The same degree-twelve count contradicts \(H\ne0\)
(and \(Q=0\) is not this subcase).
If \(H=0\), the at-least-nine first-pool fit gives
\(F=TQ\); every actual nonterminal core read
then also fits \(T\), including if that fit is zero.
The ordinary fixed omitted-factor primitive at
the first mismatch, correcting true ghost axes,
closes as before.

If \(Q(\theta)=0\) while \(\theta=1\), nonterminal
\(\theta\)-reads of the marker equation would
give \(1=\alpha u_i\) at distinct supported
amplitudes, impossible. Thus \(\theta\ne1\).
The distinct \(u\) amplitudes force
\(\alpha=0, F(\theta)=0\).
There are at least eleven distinct off-\(\theta\),
nonterminal living features (because \(m\le4\)).
If \(Q=0\), the other five fixed \(F\) roots
supply at most ten. Otherwise the square
eliminant \(F^2-FQT-HQ^2\) has degree at most
twelve and a double root at \(\theta\) which
is unavailable to these eleven features.
If nonzero it has capacity at most ten elsewhere,
including any shared roots with multiplicity.
Thus it is identically zero, forcing \(H=0\)
by the fixed adjacent \(D_4,D_5\) coprimeness
and \(\deg Q\le2\), and \(F=TQ\).
Here \(T\) is a quartic and \(Q\) is quadratic
since \(F\) has degree six.

Masking the core by \(X-\theta\) puts
\((X-\theta)(T-w)\) through grade five.
If its scalar factor is anchored at zero
(i.e. if \(\theta=0\) or \(T(0)=0\)), the true
fixed omitted primitive excludes it after
correcting both raw ghosts. Otherwise the
squarefree identity and \(\deg Q=2\) force the
sole exceptional case
\[
  \theta\in Z(D_5)\subset(0,1),qquad
  Q\propto X(X-\theta),\qquad T\propto D_5/(X-\theta).
                                                        \tag{2}
\]

## 5. The exceptional factor has an exact one-common-root forward exit

Under (2) every living stage off \(\theta\) fits \(w=T(c)\)
except the original origin and literal terminal.
Indeed \(F=TQ\) and \(F=wQ\) give the fit wherever
\(Q\ne0\), and the square \(w^2=wT\) offcore
allows only (0,T(0)) at numerical zero.
There is only one offcore living \(c=0,w=0\)
by the exact local comparison, the genuine origin.
The terminal may be accompanied by a fitted
head at the same clock. Every other offcore
feature uses a distinct numerical label.
There are at least ten such labels.

Use the genuine input grade five \(f(c)+wv(c)\),
clearing the two literal ghosts and making
a separate freely chosen actual \(u\) correction.
The scalar \(f\) is anchored with \(\deg f\le5\),
and \(v\in P_1\). Put \(\Pi=f+Tv\).
Every numerator in \(P_5\) occurs; the kernel
is \(f=-Tv, v\in XP_0\) because \(T(0)\ne0\),
and it freely changes \(f(\theta)\).
At every other fixed model node (the other
four \(D_5\) roots), the virtual scalar value
is exactly \(\Pi\) because \(T\) vanishes there.
At an ordinary reveal the numerical input
vanishes exactly if \(\Pi=0\).

The actual \(\theta\)-fibre of \(m=3\) or \(4\)
living peers has local room \(\langle1,u,w\rangle\)
of rank \(m-1\), hence \(m-2\) quotient constraints
after a genuine \(u\) correction. There are one
or two causal reveals. On each physical prefix
consider allowed pairs \((F_0,V_0)\) for which
\(F_0+V_0w\) can be cleared there by a multiple
of \(u\). These form nested rooms, with a
drop of at most one per row. In fact a newly
seen nonzero \(u\) may determine a hitherto
free correction, while after that each new
row adds at most one equation in the remaining
pair. Let \(\lambda\) be the first nonzero quotient
read, supported on the physical prefix through
that reveal, killing actual \(u\).

The true localized grade-five test \(X(T-w)\)
after ghost clearance is zero at ordinary
fitted features and original origin; its only
other possible noncore read is literal terminal.
Its fixed primitive \(J[XT](\theta)\ne0\).
Before the first reveal a genuine \(u\) correction
clears the entire prefix at \(\theta\).
At the reveal its strict advance is zero there
and on earlier rows. If \(\lambda w=0\), then
\(\lambda1\ne0\), and the actual grade-six
scalar primitive could not be canceled.
So \(\lambda w\ne0\). If
\(\lambda(T(\theta)-w)=0\), the same input can
be cleared up to the next reveal. For two
constraints, the two resulting zero quotient
outputs then force \(J[XT](\theta)=0\).
For one constraint, the entire physical core
would be clearable and the fixed terminal
primitive \(J[XT](1)\ne0\) would be forced zero.
Both are impossible. Thus the first reveal
ties \(f(\theta)\) to a finite nonzero constant
times \(\Pi(\theta)\); if a second reveal exists
it forces both zero. These deductions are
on actual physical predecessor windows.

The genuine output \(Jf\) has anchor zero,
and its new head coefficient is through
degree two, so its numerator is through
degree six. Thus these are exactly the
one-common-root forward spaces at cuts 4,5
from the
[central forward rule](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md#3-the-forward-only-central-model-rule-at-degree-six),
with the following explicit treatment of
ordinary labels coinciding with fixed model
nodes. For \(m_0\) reveals and \(v_0=1\)
or 0 according as \(\theta\) is unbegun
or begun, the input room is
\(zP_{6-m_0-v_0}\) plus its possible free
\(e_\theta\), by the same hull-degree count.
The multiplier may now vanish at previously
revealed ordinary fixed model nodes.

* If \(\theta\) is begun at cut 5, the
  input room is \(zP_1\) with no free node.
  Its support is nonempty: only four fixed
  ordinary model nodes can be lost and at
  least one of the five reveals was at
  \(\theta\). With missing support and at
  least three nonzero nodes use the fixed
  missing-node rigidity; with at most two
  nonzero nodes the room is the full
  coordinate space on its support, and
  no such space advances into the same
  support by the all-nonzero entries of
  \(\mathcal J\). If support is full,
  the same full-support and first-switch
  tests apply. They also forbid a new
  ordinary reveal at an interior model
  node by the rigidity for \(H(C-a)\)
  with \(a\) a model node.
* If \(\theta\) is unbegun at cut 5,
  slot 5 was ordinary and cut 4 has
  \(zP_1+\mathbb R e_\theta\).
  An already missing other node is
  impossible because \(\mathcal J e_\theta\)
  has nonzero read there. Otherwise the
  one-free rigidity applies, even if
  the new ordinary label is a different
  model node.

All cases contradict the paid original forward
flags. This rules out (2) and completes the
nonuniform exit. The only remaining aligned
minimum \(r=2,k=2\) support, tight or untight,
is a literal opposite pair at clock one
containing terminal. The mathematical proof
retains repeated actual clocks and covers
uniform and nonuniform amplitudes separately.
The companion module checks the new three-row
moment elimination and root-capacity arithmetic.
