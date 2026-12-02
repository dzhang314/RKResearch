# The rank-sixteen two-head tail must miss the quadratic clock refund

**Result.** Keep the original protected real strict width-nineteen
ordinary ERK12 \((r,q)=(2,3)\) nonneutral full-spread flags and
actual nonzero linear marker \(Q(X)=\lambda X\) of the
[rank-sixteen tail](../erk12-nineteen-two-head-linear-sixteenth-redundancy/README.md).
Assume \(\dim E_8=16\). The two original redundant reads of
\(\mathcal H=K^\perp\) are \(j\in\{16,17\}\) and 18.
Let \(m\) be the other position of \(\{16,17\}\),
the last retained nonterminal detector. Let \(\bar b\)
be the original ordinary row folded through the causal
local comparison, not through a shortened tableau.
If \(\bar b_mY_m\ne0\) (automatic for \(j=16\)), then
\[
       b_jY_j(Y_j-Y_m)
            +\frac{h_j}{Y_{18}}(Y_{18}-Y_m)\ne0,\qquad
                         h=2bYA-bY^2 .                           \tag{1}
\]
This is an original-coordinate condition including numerical
zero and repeated clocks. For example, it excludes both
omitted clocks equal to \(c_m\), or \(c_{18}=c_m\) with
\(b_j=0\) or \(c_j=1\). If \(h_j=0\), then necessarily
\(b_j\ne0\) and \(c_j\notin\{c_m,1\}\) under the same
measured-score premise. A generic nonzero value of (1)
and the unscored or unit last detector for \(j=17\) are
outside the exclusion.

Use true grade equal to rooted size minus one,
\(C=\operatorname{diag}(A\mathbf1)\), \(Y=I-C\),
\(B=\operatorname{diag}(b)\), and \(d=Ac-c^2/2\).
Write \(m\)'s numerical clock as \(a=c_m\).
Let \(I=\{j,18\}\). The normalized causal comparison
rows \(r_i\in K\) have identity reads on \(I\), with
each row filled from earlier retained indices on
its own clock. This holds for both placements by the
same normalization used in the rank-sixteen tail:
if \(r_{18}\) also reads \(j\), subtract that
coefficient times \(r_j\), necessarily at the same clock.
Put \(R=\sum_{i\in I}e_i r_i\), \(P=I_{\rm mat}-R\).
Then \(P\) is the projection onto \(\mathcal H\)
along the coordinate plane on \(I\), commutes with \(C\),
and \(\bar b=bP\).
Here \(s\) is the genuine dual head normalized by
\(K\) to have zero reads at \(j,18\); it vanishes also
at \(T=19\), since \(e_T\in E_6\).
The actual rooms are
\[
                 \operatorname{Ann}(E_8)=K+\mathbb R s,\qquad
                 L_4=K+sP_1(C),\qquad E_9=\ker h .
\]

## 1. Genuine first-residual moments and the literal-peer proof

Because \(r_iE_8=0\), \(r_iA\in L_4\).
Its genuine advance on the local carrier has the form
\[
    r_iAP=\bigl(\alpha_i s+\beta_i s(C-aI_{\rm mat})\bigr)P .
                                                                    \tag{2}
\]
For a genuine grade-nine unary \(x=Au\), \(u\) of grade eight,
\(Pu=u\) and \(su=0\), giving exactly
\[
             Rx=t_x\boldsymbol\beta,\qquad
     t_x=s(C-aI_{\rm mat})u,\qquad
     \boldsymbol\beta=\sum_{i\in I}\beta_i e_i .
\]
Every nontrivial rooted product through grade nine already
lies in \(\mathcal H\): both positive-grade factors lie
in \(E_8\), and one of them has grade at most four, hence
is constant on each actual local comparison block.
The block assertion, including a possibly affine zero
group, is from the rank-sixteen tail. Each row of \(K\)
is supported in the direct sum of these blocks and kills
the other factor on its block. A degree-zero factor is
the constant. Thus some such unary has nonzero residual,
or \(E_9\subset\mathcal H\), contrary to their ranks.
In particular \(\boldsymbol\beta\ne0\).
Applying the original \(h\) to \(Rx=x-Px\) gives
\(h_j\beta_j+h_{18}\beta_{18}=0\).
Since \(h_{18}=-b_{18}Y_{18}^2\ne0\), it follows that
\(\beta_j\ne0\). These statements are already about
the original, possibly nonliteral, comparison.

The low-degree auxiliary moment is also paid in the
original tableau. Real order twelve and the true
pure \(d\) of grade two give \(Bd\in \mathbb R h\),
because \(2+9=11\) and \(E_9=\ker h\).
Applying it to the same \(Rx\) gives
\[
                            \sum_{i\in I}b_i d_i\beta_i=0 .
\]
Also \(d_m=0\). To see this choose the original detector
column \(z\in\mathcal H\) at \(m\), cleared on the prior
prefix. It is in its one actual block: away from zero it
is a nonterminal clean indicator, and at zero the
preceding constant and pure reads clear the other
constant blocks, leaving the single varying block.
It has no terminal read and its only nonzero retained
read is at \(m\). The true through-four profiles are
constant on each such block; in particular
\(d\odot z=d_m z\). But \(Bd\in K\), so
\(0=b(d\odot z)=d_m \bar b_m z_m\).
The measured score and \(z_m\ne0\) give \(d_m=0\).
The literal terminal also has \(d_T=0\).
Thus both receiving quadratic-defect coefficients in
the two-level refund are zero, as is the old one.

First suppose both normalized comparison rows are
literal earlier same-clock differences through \(E_8\).
Then all hypotheses of the
[actual two-level helper](../erk-two-late-comparisons-two-level-refund/README.md)
with \(k=8\) are paid except the clock-square test:
the last retained \(m\) is scored and nonunit,
\(h\) kills genuine \(E_9\) and \(\mathcal H\),
\(sE_8=sCE_7=0\) by the actual rooms,
(2) is the correct supported advance, and the
degree-two test was proved above.
If \(\sum_{i\in I}b_i\beta_i(c_i-a)(c_i-1)=0\),
the helper preserves all genuine elementary weights
through order \(8+4=12\) with exactly one fewer
stage. This contradicts the
[real nineteen-stage floor](../erk12-eighteen-real-coverage-join/PROOF.md).
The same-clock copy of the helper is taken from the
**folded** prototype, as in that theorem; no assumption
that an old incoming row omitted all deleted donors is
made. Because \(c_i-1=-Y_i\), the tested scalar is
\(\sum_i b_i\beta_iY_i(Y_i-Y_m)\).
Divide this nonzero sum by \(\beta_j\) and use
\(\beta_{18}/\beta_j=-h_j/h_{18}\) to obtain (1).

## 2. Normalizing genuine zero-clock affine peers

No nonzero clock needs a change: by the actual marker
with \(Q(c_i)\ne0\), its \(\mathcal H\) block consists
of constant reads on each indicator class. The two
omitted rows may have the same earlier retained peer.
At zero there is at most one variable \(w\)-block \(G_0\).
All other blocks have literal constant reads, and any
variable block has at most four physical members,
because it has feature rank two and all of \(K\) has
dimension two.

We explain the normalization without assuming that
the full \(E_9\) is affine on this block.
Let \(u\) denote \(w\) translated by its earliest
block value, only on \(G_0\). If the block has at
most two members, or if its first nonzero \(u\) is
its last member, the redundant members are already
literal. Otherwise choose the earliest stage \(i\),
the first earlier nonzero stage \(p\) with \(u_p\ne0\),
and the latest stage \(l>p\) of this block.
The retained indices include \(i,p\), since these
are the two independent local reads.
The coordinate \(l\) is one of the omissions.

The actual weighted first and second local
\(u\)-moments \(M_1,M_2\) are either both zero or both
nonzero. This follows from the same local calculation
as
[the earlier ninth-rank proof, §1](../erk12-nineteen-two-head-linear-ninth-rank-exit/README.md#1-the-zero-clock-group-split-and-both-actual-moment-cases),
which requires only the zero-block split now paid at
grade eight. In detail, variation implies \(M_0^*=sw^0\ne0\)
and \(S_0=s\mathbf1^0=(Q/F)(0)M_0^*\ne0\).
The true coupling \(Bw=sT(C)\bmod K\), paired with
\(\mathbf1^0,w^0\in\mathcal H\), gives the full-clock
first and second moments \(T(0)S_0,T(0)M_0^*\).
On a varying clean block the anchor is the genuine
zero \(w_1=0\); a constant dirty block has zero
ordinary mass and contributes neither moment.
On a varying dirty block all clean \(w\)-values are
zero, and \(B\mathbf1_{\rm dirty}\in K\) forces
zero dirty mass and first moment. Thus \(T(0)=0\)
and the second moment is zero as well. Translated
moments are then also zero. This argument retains
all individual signed weights.

If \(b_l\ne0\), let \(M=\sum_{G_0}b_i\). For \(M_1,M_2\)
nonzero put \(u'=M_2/M_1\), \(m'=M_1^2/M_2\);
if both are zero put \(u'=u_p,\ m'=0\).
For any \(\nu\ne0\) choose new weights
\(M-m'-\nu,m',\nu\) at \(i,p,l\), respectively,
with all other block weights zero. Use the lower
same-clock operator \(S\), the identity off rows
\(p,l\), given by
\[
 S_{p:}=e_i^{\mathsf T}+(u'/u_p)(e_p^{\mathsf T}-e_i^{\mathsf T}),
 \qquad
 S_{l:}=\frac{b_{G_0}-(M-m'-\nu)e_i^{\mathsf T}-m'S_{p:}}{\nu}.
\]
It fixes the constant and has nonzero diagonal
\(u'/u_p,\ b_l/\nu\); it makes new \(u\)-reads
\(u',0\) at \(p,l\). The weighted moments through
degree two are exactly preserved.
If \(b_l=0\), instead change only its row by a
lower affine mixture of itself and earlier \(i,p\)
with diagonal one, taking its new \(u\)-read to
zero. For example its row is
\(e_l^{\mathsf T}-(u_l/u_p)(e_p^{\mathsf T}-e_i^{\mathsf T})\).
This preserves the weights and the whole quadratic
moment because \(l\) is originally raw.
If the block has four peers with two distinct
earlier values before \(l\), it consumes both
redundancies and \(l=18\), so the protected \(b_{18}\)
rules out this latter raw case there.

In the four-peer case the remaining omitted
coordinate besides \(l\) is now raw. If it
precedes \(p\), it already reads \(u=0\) by
firstness of \(p\). Otherwise apply the same
single-row raw change to it, with earlier
retained \(i,p\) of now distinct reads \(0,u'\).
Thus each omitted row of the variable block
becomes a literal match to retained \(i\) on the
transformed \(\mathcal H\).
Each operator is invertible lower triangular,
fixes the constant, and commutes with the
unchanged clock matrix \(C\).

For each such operation the actual tableau
is \(A'=SAS^{-1},\ b'=bS^{-1}\).
It is strict and aligned. True rooted vectors
transport exactly through grade nine: each
nontrivial split has one factor of grade at
most four and therefore constant on this
block; every unary step conjugates exactly.
Through grades ten and eleven the only
other root-product splits are
\((5,5),(5,6),(6,5)\). Both old factors
are affine on the block since \(E_6\subset
\mathcal H\), so their new product error is a
scalar multiple of \((Su)^2-S(u^2)\), extended
by zero off the block. Its actual new output
read is zero by the preserved quadratic moments,
and the same is true after a clock mark, since
the error is supported at one numerical clock.
Its one possible unary advance has zero score
by the actual alignment. The other inheritance
of a grade-ten error at grade eleven is a
product with a grade-one clock. A degree-zero
factor passes the error unchanged. This
exhausts all genuine additions through grade
eleven and preserves full ordinary order twelve.
In particular no equality of grade-ten or
grade-eleven stage vectors is needed.

The transported numerical flags through nine,
true \(F_5,F_6\), and actual backward ranks give
\(K'=KS^{-1}\), \(\mathcal H'=S\mathcal H\).
Every compensated local product of an actual
\(F_6\) feature and \(\mathcal H\) feature has
the same old weighted read, again by quadratic
moments on the affine block. Thus the
nonneutrality condition is preserved as well.
The marker transports directly since \(S\)
fixes the original constant and terminal axis
and commutes with \(C\). Physical independent
reveal positions are preserved by invertibility
on every original prefix. If physical18 is
adjusted its new weight is \(\nu\ne0\), so
protection is retained. No adjustment touches
the unit terminal.

## 3. The tested cancellation is genuinely original

Let \(V_I=\langle e_j,e_{18}\rangle\) be the
omitted plane. Each operation above maps it to
itself: the adjusted retained row \(p\) reads
only retained \(i,p\), and every other adjusted
row is omitted. The optional raw amendment
also reads only itself and earlier retained
peers. When both omitted rows are in the same
zero block, \(S\) need not preserve their
individual axes. The transformed projector is
nonetheless exactly \(P'=SPS^{-1}\) by its
image and kernel, and the measured physical
clock \(a\) is unchanged. The new \(s'=sS^{-1}\)
is still normalized on \(V_I\); strictness and
the unchanged terminal give its zero terminal
read. Viewed as a column in (2), the genuine
slope transforms as \(\boldsymbol\beta'=S\boldsymbol\beta\)
by \(R'A'P'=S R A P S^{-1}\) and \(SC=CS\).
Therefore the unscaled square condition is invariant:
\[
 b'(C-aI_{\rm mat})(C-I_{\rm mat})\boldsymbol\beta'
        =b(C-aI_{\rm mat})(C-I_{\rm mat})\boldsymbol\beta .
\]
The shifted \(d\) condition can be paid again
directly on the true transformed \(E_9\) just
as in §1. Also \(b'P'=(bP)S^{-1}\).
On retained coordinates \(S\) induces an
invertible lower triangular change; its last
nonterminal coefficient in the transformed
ordinary row is a nonzero rescaling of
\(\bar b_m\), since the unit terminal is fixed
and does not mix with that row. Thus the
folded score premise remains genuine.
The literal-peer conclusion of §1 applies
after the normalization, proves the displayed
original sum nonzero, and gives (1) in the
original normalized causal coordinates.
It does not assert that the individual
omitted scores were unchanged.

This is written exact algebra and actual rooted-order
transport. There is no native Lean or new unrestricted
stage bound claim.
