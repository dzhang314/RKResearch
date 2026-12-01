# A scalar-adapted Radau capture excludes the zero-living localized ERK12 quotient

**Result.** At strict real width nineteen and ordinary rooted order
twelve, suppose \(f_5=5,f_6=6\), nonzero \(\ell=bA-b(I-C)\) with
exactly two distinct numerical active labels, and full actual
\(\dim L_5=6\). In the **localized** backward case
\(\dim L_2=2,\dim L_3=4\) and \(W/K=\mathbb R\bar\sigma+zP_2\),
no such tableau exists if the actual componentwise row \(bw\)
belongs to \(M=K+\mathbb R\sigma\). This is the zero living
multiplier condition. The forward head length is arbitrary;
no genuine low constant head, quadratic defect membership
in \(U\), or number of head clocks is assumed.
The cyclic backward case and minimum fifth rank are not
treated. The unrestricted real interval stays **19–21**.

Use true grade equal to rooted size minus one, original \(C\),
\(Y=I-C\), and \(J\) primitive from reflected zero. From the
[full two-label dispatch](../erk12-nineteen-minimal-sixth-two-label-cyclic-quotient-r2/README.md#1-exact-scope-in-the-true-full-backward-flag)
and its
[actual localized lift](../erk12-nineteen-minimal-sixth-two-label-localized-quotient-r2/README.md#1-the-localized-surplus-is-a-genuine-rank-three-invariant-room)
we have genuine \(K=L_2=\ell P_1(Y)\) of rank two, invariant
\(M=K+\mathbb R\sigma\subset L_3\) of rank three, and actual
\(\sigma\) supported on one reflected clock \(\eta\).
For a genuine \(\rho\in L_3\),
\[
 L_3=M+\mathbb R\rho,\quad L_4=M+\rho P_1(Y),\quad
 W=L_5=M+\rho P_2(Y)=\operatorname{Ann}(E_6).
\]
The quotient \(W/M=zP_2\) is noninvariant, so \(z\) has at
least four active labels and no nonzero localized row in its
polynomial room. Thus the actual local \(E_6\) image on
each original clock equals that of \(M^\perp\).

The
[forward one-head geometry](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker)
is
\[
 F_5=U+wP_{r-1}(C),\qquad F_6=U+wP_r(C),\qquad
 CU\subset U,\quad \dim U=5-r,\quad r\ge2 .
\]
There are at least \(r+2\) effective head labels, so
every actual one-clock \(F_6\) pure belongs to \(U\).
In particular \(bU=0\); rank restrictions or coordinate changes
below never give extra genuine grades to \(w\).

## 1. Adapt the scalar remainder by a causal linear basis

On any original numerical clock fibre \(a\), use the actual
local \(M^\perp\) image
\[
                U_a+\mathbb R w_a+\mathbb R \mathbf1_a .
\]
Original clock localization keeps \(M^\perp\) invariant;
in particular the literal numerical indicator
\(\mathbf1_a\in M^\perp\), since \(M\) is invariant and kills
the original constant. It follows from \(bw\in M\) that
\(b\,w_a=(bw)\mathbf1_a=0\). Thus the actual ordinary row
on this local image kills \(V_a=U_a+\mathbb R w_a\).
If its constant \(\mathbf1_a\) already belongs to \(V_a\),
there is no scalar remainder and no ordinary score there.
Otherwise there is exactly one scalar remainder, with the
constant nonzero modulo \(V_a\).

Start with the exact original earliest independent coordinate
restriction \(\pi_0\) on \(M^\perp\) and its causal same-clock
reconstruction \(S_0\). Choose an invertible same-clock lower
triangular \(L\) on those retained rows in two steps. First
choose the earliest independent coordinate reads of \(U_a\)
as pivots; subtract from every later dependent \(U_a\) read
the exact linear combination of its earlier pivots. This
makes the genuine \(U\) equal a span of coordinate axes.
Then, only among the remaining indices of a fibre, if the
numerical \(w_a\) modulo \(U_a\) is nonzero, choose its
first nonzero row as the head pivot, subtracting its
multiples at later remaining rows. If not, no head pivot
is taken. This preserves the \(U\) axes and makes \(V_a\)
a coordinate subspace. At the sole remaining scalar row
if one exists, scale the transported constant to one:
its read is nonzero because \(\mathbf1_a\notin V_a\).
At a fibre where \(\mathbf1_a\in V_a\) no such row exists;
there is never more than one scalar row. The choices
are lower triangular in actual **physical** retained order,
also when earlier raw rows or the head pivot are at an
equal clock.

Write \(\pi=L\pi_0,\ S=S_0L^{-1},\ N_*=\pi AS,\ v=bS,\ z=\rho S\).
The \(i\)-th lift \(S e_i\) is still supported no earlier
than its original representative: the lower \(L^{-1}\)
uses only that or later retained indices, and \(S_0\)
reconstructs each of them no earlier than its own index.
The \(i\)-th read \(\pi\) uses only that or earlier original
coordinates, by lower \(L\) and the choice of \(\pi_0\).
In particular \(N_*\) is strict, and \(S\pi=S_0\pi_0\)
preserves every original chronological prefix condition:
vanishing of all its earlier actual rows is equivalent
to vanishing of the corresponding earlier transformed reads.
The maps commute with the clock; no pointwise product
is transported through an arbitrary \(L\).

On a true raw \(U\) axis both \(v,z\) vanish.
The other numerical head axis at a fibre, if present,
has \(v=0\) by the original \(bV_a=0\), and has \(z\ne0\):
otherwise its lift is a genuine one-clock \(E_6\) column
with zero \(b\) and origin reads, hence an actual pure in
\(U\), contradicting its independence modulo \(U\).
A scalar axis with \(v=z=0\) is likewise impossible
unless it is the literal first-origin axis. Every axis
other than that one starts later than physical 1 and
has zero origin read, so the same true model-separation
argument applies. The literal origin is a scalar axis:
all actual \(U,w\) vanish at literal row 1, so its
earliest original nonzero constant cannot be a \(U\)
or head pivot. There is no other scalar axis at its
numerical clock. The head and raw axes always have
zero \(v\); only scalar axes can score. Two distinct
scored scalar axes never have the same clock. On every
scored axis the transported constant is one, so the
ordinary moments of \(v\) on its scalar clock values
are exactly the original ones. The arbitrary transported
constant values on unscored axes do not enter them.

## 2. Genuine unit refunds at z-silent scalar scores

The exact primitive identity
\[
 \Delta(Q)=vQ(\bar Y)N_*-v(JQ)(\bar Y)
           =\ell_Q S-(\tau Q(Y))AS,\qquad
 \tau=b-bS\pi\in M ,
\]
is unchanged. Here \(\ell_Q\in L_{1+\deg Q}\) is
the original weighted primitive residual. Thus the
first four scalar discrepancies belong to \(zP_1\)
and the fifth to \(zP_2\) as in the
[seven-head proof](../erk12-nineteen-minimal-sixth-two-label-r3-seven-head-radau/README.md#2-chronological-adapted-linear-basis-and-the-protected-three-scores).
The four-dimensional polynomial input bank on \(P_3\)
has residual functional rank two: the first nonzero
reflected score has a nonzero primitive after testing
\(Y\) (earlier donors have only zero clock), and at the
first next distinct nonzero score the actual polynomial
\((Y^2(Y-t)^2)'\) kills the first functional and all prior
donors at \(0,t\), but its primitive is nonzero.
Existence of these distinct nonzero reflected scores
follows from the original real scalar squared-hull test.
Consequently the functional at any row is zero exactly
when its \(z\)-read is zero.

Here are the extra unit guards, since z-silent scalar
scores are now allowed. Before first scored row all
reverse strict donors have \(v=0\), so any prior raw
is silent in \(z\). If the first score has reflected
clock zero, its functional is zero, giving \(z=0\).
Otherwise its nonzero clock \(t\) yields the direction
\(J_t\). Before a second score at a different clock
a raw with nonzero functional would add the full
\(E_t:Q\mapsto Q(t)\) direction; this is impossible by
\((Y^2(Y-t)^2)'\) at the first later different nonzero
score (which has only \(0,t\) donors). If the second
score is unit, its functional is also a multiple of
\(E_t\), so it must be zero. With distinct nonzero
first two scores \(t,u\), the directions
\(J_t,\ aE_t-v_u J_u\) are independent and have zero
intersection with the \(E_t,E_u\) span. This uses the
same true double-Hermite degree-four proof on \(P_3\).
Thus any intervening raw before the third score is
\(z\)-silent, and a unit third score is \(z\)-silent.
The possible z-silent unscored origin cannot occur in
any of these late reverse prefixes: it is retained
ordinal 1 and there are at least six nonzero score
labels. All other \(v=z=0\) rows are genuine \(U\) axes.

For any one of these first-three unit candidates \(i\),
the true lift \(T=S e_i\) is now actually \(E_6\):
its \(zP_2\) reads all vanish at its single unit clock.
It has nonzero ordinary read and is anchored away from
the literal origin. Its true scalar model is proportional
to \(XD\) by the unit ordinary moments (the
[anchored unit-marker model](../erk12-nineteen-six-pure-unit-marker/README.md#1-the-precise-delayed-comparison)).
Let \(m\) count retained coordinates strictly later
than its physical representative. There are \(k\le2\)
nonunit scored axes among them and precisely \(m-k\)
other axes that are genuine late \(U\). The original
prefix before its representative has \(15-m\)
independent local \(E_6\) reads: each fibre's exact
local image is \(M^\perp\), so its restricted rank
is exactly the number of earliest independent physical
coordinates retained in this prefix on that fibre.
Our lower change preserves each such prefix rank.
Refunding the restricted \(U\) cost at most
\(5-r-(m-k)\) and the original anchor at most one
gives at least \(9+r-k\ge6+r\) effective original
prefix reveals. The known
[true delayed unit-marker exclusion](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker)
then forbids this unit. It uses only actual lower
flags and true physical original reveals, not a
reduced tableau with full ordinary order.

Thus the first three scored reverse clocks \(t,u,x\)
are distinct and nonzero. The first two have nonzero
\(z\) by their nonzero functionals, and the third has
\(z_x\ne0\) by the **fifth** primitive:
test \((Y-t)^2(Y-u)^2\) of degree four, which kills
all its strict score donors but has nonzero real
oriented primitive at \(x\ne0\). All other axes in
that late prefix are \(U\). The dense size-six rank
refund in the seven-head proof now applies unchanged:
the true \(E_6\) restriction kernel before \(x\)
consists exactly of the late \(U\) axes (the three
remaining scored coefficients killed by \(zP_2\)
Vandermonde), so the actual dense decoder forces no
lost \(F_5\) dimension. The final three retained
ordinals are therefore \(x,u,t\), respectively
14,15,16.

## 3. The same physical sigma and signed-row bounds are now earned

The
[actual grade-nine gap/sigma timing proof](../erk12-nineteen-minimal-sixth-two-label-r3-seven-head-radau/README.md#3-the-actual-grade-nine-gap-is-confined-to-one-original-clock)
uses precisely the original \(M,K,L_j\) stated here,
the exact causal \(S,\pi\) above, and the three protected
retained scores. It has no further head-shape premise.
For explicit scope, \(E_7=S\ker(zP_1),E_8=S\ker z\)
by actual clocks and dimensions. The defect
of reconstruction of any true \(E_9\) vector is supported
only on literal omitted coordinates at \(\eta\),
one-dimensional by its necessary \(K\)-annihilation.
The true grade-nine mixed operator \(AY-YA-A^2\)
on a genuine grade-seven three-score barycentric input
has nonzero kept \(u\)-read by original strictness.
Its paid \(b,bY\) force a nonzero original ordinary
gap read, so its paid \(b(Y-t)(Y-u)\) gives \(\eta=t\)
or \(u\). The genuine two quadratic primitives with
vanishing \(\sigma\) correction exclude \(\eta=t\)
by the exact nonzero \(t^2u(t-u)^3/6\) determinant.
Thus \(\eta=u\), the genuine \(\sigma AS\) has
nonzero affine slope, and no nonzero \(M\) row is
supported through \(u\): the \(KAS\ne0\) case has
only the late line \(\ell\) as kernel; the \(KAS=0\)
case uses \(K A\bmod K\) nonzero in \(\mathbb R\sigma\)
and the true \(A^2S\) slope. Both are unchanged by the
new lower basis since row lifts remain causal.
Therefore \(u,x\) are literal original 15,14,
and all original omissions are later than 15.

With \(Q_0=(Y-t)(Y-u)\), the actual
\(g=bQ_0-(b-bS\pi)Q_0=(vQ_0(\bar Y))\pi\)
has difference from \(bQ_0\) in \(K=L_2\) and literal
support through 14. The actual
\(gA^k-b(J^k Q_0)(Y)\in L_{k+2}\) for \(k\le3\).
Thus all scalar calibrations from the
[protected signed-row proof](../erk12-nineteen-minimal-sixth-two-label-r3-seven-head-radau/README.md#4-original-signed-row-exact-dual-zeros-and-protected-capture)
continue unchanged: \(H=JQ_0\), nonzero common
\(\varepsilon=v_iH(y_i)/z_i\) for \(t,u,x\),
mixed law \((t^2-6tu+u^2)x+2tu(t+u)=0\), and the
two actual row formulas
\[
 \begin{aligned}
 gA^2 S &= v(J^2Q_0)(\bar Y)-\varepsilon z I_2(\bar Y),\\
 gA^3 S &= v(J^3Q_0)(\bar Y)-\varepsilon z I_3(\bar Y).
 \end{aligned}
\]
They involve only actual \(L_4,L_5\), original
strict support and the affine and quadratic interpolants
of the stated ratios. The exact factors, guards
\(I_2(0)\ne0\) and protected nonzero \(H\) are
the same checked scalar identities.

## 4. Dual-zero descent, including further unit silence

Start testing at literal physical 13. Both actual
\(gA^2,gA^3\) have zero adapted read there by their
causal left supports and the causal support of \(S\).
If some already tested stages \(j=i+1,\ldots,13\)
were raw \(U\) axes, their genuine \(A S e_j\) lie in
\(F_6\). Their retained support is only later skipped
axes and the three protected \(x,u,t\), which are
all separated by the true pure \(bP_2(Y)\) tests
because their individual \(v\)'s are nonzero.
Thus the three protected reads of these advances
are zero, and \(g A S e_j=0\), as \(g=(vQ_0)\pi\)
weights neither raw \(U\) nor other later protected
positions. Recover literal \((gA)_j=0\) successively
from upper to lower \(j\) among those later rows:
\(gA\) begins supported through 13, all physical rows
through 15 are retained, and each \(S e_j\) is
supported no earlier than \(j\) with nonzero diagonal.
Hence \(gA\) is literally supported through \(i\),
earning both true dual zeros at \(i\).
Since there are at most \(5-r\le3\) raw axes,
some nonraw test occurs at \(i\ge10\).
The possible unscored scalar origin is not here.

At this nonraw \(i\), if \(z_i=0\) then
\(v_i\ne0\). The two genuine scalar primitives
\(J^2Q_0,J^3Q_0\) vanish at its reflected clock \(y\).
If \(y=0\), its actual lift \(T=S e_i\) is a unit
\(E_6\) marker of nonzero ordinary read. Let
\(m=13-i\) be the number of skipped raw axes,
all independent actual \(U\) supported later.
The early true effective reveal count is at least
\[
             (i-1)-(5-r-m)-1=6+r .
\]
Here all \(i-1\) earlier original positions are retained,
their sum of local ranks is exactly measured (no
localized \(W/M\) row), the cost of restricted \(U\)
is at most \(5-r-m\), and the anchor costs at most one.
Thus the same original unit-marker exclusion applies.
If \(y\ne0\), solving the two vanished primitives gives
\(t+u=4y/5,\ tu=y^2/10\); the actual mixed law then
gives \(x=y\) (its coefficient becomes \(-4y^2/25\)).
But a second scored scalar at \(x\) is impossible.

So \(z_i\ne0\). The exact dual-zero factor forces
\(y\in\{0,t,u,x\}\), with zero excluded by \(I_2(0)\ne0\).
At \(t,u\) their two primitives cannot both vanish.
At \(t,u,x\), if either primitive is nonzero then an
actual zero equation forces \(v_i/z_i=\varepsilon/H(y)\ne0\),
another impossible second scored scalar.
The only case is \(y=x\) with both primitives zero,
so \(t+u=4x/5,\ tu=x^2/10\). Its score is zero
by scalar uniqueness, and
\[
               T_x=S(e_i-(z_i/z_x)e_x)
\]
is a true \(E_6\) marker at the single original clock
\(1-x\) with nonzero \(b\)-read.
The protected \(x\) is not at original clock zero:
there the unique possible scored scalar coordinate is
literal ordinal 1. Therefore \(T_x\) has zero origin
read as well, and the normalized anchored model is
\(F_x=XK_5(X,1-x)\).

At either protected \(t,u\), the actual original
\(T_x\) vanishes by different clocks. Its model relation
therefore gives \(F_x(1-t)\mathbf1_{1-t}\in V_{1-t}\)
and \(F_x(1-u)\mathbf1_{1-u}\in V_{1-u}\).
Both protected positions score, so the constants are
not in their respective \(V_a\), **even if the
actual \(w\) read is nonzero at a scalar representative
before adaptation**. Consequently both model values
are zero. This contradicts the exact
[anchored Radau reproducer gate](../erk12-nineteen-minimal-sixth-three-label-literal-radau/README.md#3-the-actual-scalar-model-and-the-two-protected-node-exit).
No actual head square or distinct full head clock list
was needed.

Thus the whole stated original \(bw\in M\) localized
quotient is excluded. The separate forward-rank
corollary must earn that row membership; no claim is
made for the cyclic quotient or minimum fifth rank.
The only scalar replays are the already checked clock
law, dual-zero factor and reproducer, rerunnable via
the previous seven-head packet. The new
[stock helper](ZeroLivingScalarAdaptation.lean)
checks the precise unit refunds, skip limits and true
grade boundaries on the same four releases.
