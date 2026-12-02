# A literal 20-stage two-old-pair, eleven-site real control

This changes both the old signed bank and the scalar site count.
Keep a guarded dense-five continuous \(F_8\) and its two genuine
silent endpoint fusions, but use only two signed old pairs,
at \(0,a\). Put two genuinely **rough** scalar copies at \(p\),
with one clean \(s\) stage between them. On the eleven distinct
physical scalar clock labels there are twelve actual scalar rows.
The extra live label changes the weighted annihilator geometry.
The construction has \(8+4+12-2-2=20\) actual strict primal rows.
It is a verified **ordinary order-ten** control, with a genuine
size-eleven failure. It does not improve the real order-twelve
stage bound.

## Actual low old ingress and true rank

In local \(p=1\) units take \(a=1/4,\ s=1/2\).
The actual first \(p_1\) row on \(0,a\) is \((-5,6)\).
Its true \(d=Lc-c^2/2\) equals \(1\).
The separate clean \(s\) row on \(0,a,p_1\) is
\((1/24,4/9,1/72)\); it pays the complete true cubic frame.
The real pooled \(p\) row on \(0,a,p_1,s\) is
\[
                       (5/6,-16/9,-1/18,2).
\]
It pays the actual \(1,c,c^2,d\) moments \(1,1/2,1/3,0\).
The second physical \(p_2\) then has row
\((20/3,-86/9,-1/9,4)\) on these four earlier stages.
Its own \(d\) is \(-1\).
Thus both copies have actual rough quadratic defects and the
weighted scalar \(p\) is genuinely cubic-clean only after
the half-mass pooling.

Let \(P(y)\) denote the actual size-three pure-input primitive
excess on \(c^3\), and \(D(y)\) its actual dirty-input primitive
on \(Cd\). Their true values at the pooled \(p\) and at \(s\) are
\[
                      (-1/12,-1/24),\qquad
                         (1/192,1/96).
\]
The determinant is \(-1/1536\).
The new actual old six coordinates \(0,a,p_1,p_2,t,r\) have
true cubic rank six: four distinct supported decoder sites
\(0,\ell_p,t,r\), and two actual \(d,Cd\) vectors on the
two dirty clock labels \(a,p\).
There is no nominal extra latent \(\mu\) in the complete old
cubic span. The verifier computes all true old and scalar
length-at-most-three words, not just the clock powers.

## Eleven-node completion and real causal taps

Use physical \(p=.2,\ s=.1,\ a=.05,\ u=.16,\ t=.8,\ r=.9\),
another label \(.95\), both endpoints, and the two roots of
\[
               X^2-\frac{233036872919}{239437872124}X
                        +\frac{737438999361}{3292270741705}.
\]
The last roots are near \(.373403636,.599862919\);
the exact real quadratic field, distinctness and all actual
nonzero weights are checked.
For eleven distinct nodes the only extra monic nodal condition
to attain degree eleven is \(\int_0^1N=0\).
It is paid exactly, and every moment through degree eleven
is checked separately.

For \(g_i\) the true cofactor integral at the physical scalar
label \(Y_i\), let \(R_i=1/g_i\).
On the first two live sites the actual \(g_iD_i/(1-Y_i)\)
determine an affine function \(B(y)\) in local units \(Y_i=p y_i\).
Its root \(\zeta\) yields a true physical common root
\(\xi=p\zeta\) of both action profiles, distinct from all
actual labels including 1.
Use the target physical factors
\[
 g_iD_i=(1-Y_i)B(y_i),\qquad
 g_i(P_i-2D_i)=\tfrac{27}{10}(y_i-1)B(y_i).
\]
The real \(u\) row has just the unshared \(s\) innovation,
not a future scalar coordinate.
On its actual older four old coordinates the linear cubic
identities imply
\[
             P_u-2D_u=-u^2(u-1)^2/4
\]
in local units. This is obtained by eliminating its actual
\(u\gets s\) coefficient between the two old cubic reads.
The monic quadratic above is determined by \(\int N=0\)
and the resulting linear cofactor gate at \(u\), and both
are verified exactly.
Every later true scalar row can use the two distinct earlier
\(s,u\) rows. Their action coefficient determinant is
\((a/2)s(s-1)u(u-1)(u-s)\), giving both real target actions
while paying the original four cubic moments.
No later high condition is inferred
from these low rows.

## Two actual mixed-normalization channels

On nine live nonendpoints the actual primitive annihilator
of \(\lambda KP_4\), \(K=X(X-1)\), is \(N_{\rm pay}=RP_3\).
The true two-dimensional old action space is
\(R(Y-\xi)P_1\), not the previous full affine \(RP_1\).
The mixed original leaf is the actual \(X=1-Y\).
The product of this leaf with the two action profiles gives
\(R(1-Y)(Y-\xi)P_1\).
The dirty profile is already in that same subspace.
Thus these mixed and zero-decoder dirty tests leave two
possible polynomial-part evaluations, at \(1,\xi\).
The checker independently solves both exact covectors that
kill the evaluated \(YP_4\) and restrict to those evaluations
on \(N_{\rm pay}\). They are linearly independent even on
the actual last two scalar columns.
This establishes that the former one-channel terminal
rank mechanism does not follow from the mixed/zero-defect
tests here. It does **not** assume these two channels
survive the independent highest pure-unary test.

## Primal folds and exact ordinary order

Use the original two identical signed old reverse banks
at \(0,a\). Adding each normalized matched scalar column
to the positive old and subtracting it from the negative
old gives the two genuine signed-column identities.
The two scalar endpoint columns are silent and their
actual rows merge with the two truthful forward endpoints.
The verifier transposes the original normalized rows,
checks all four same-row fusions exactly, and counts
twenty distinct strict primal rows.
Independent leaf-graft and size-partition recursions
verify all **1,205** original elementary weights
through order ten.
The original size-eleven tree
~~~text
[[][][][][[][][][][]]]
~~~
has a strictly negative normalized defect in the exact
real field. Nothing above claims order eleven or twelve.

## Replay

Python 3 and SymPy with python-flint. Set RK_RESEARCH_DIR
to the canonical research tree if this packet is isolated.
The guarded dense-five head dependency is hash-pinned.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B control.py | cmp - verify.log
SYMPY_GROUND_TYPES=flint python3 -B partitions.py | cmp - partitions.log
sha256sum -c MANIFEST.sha256
~~~
