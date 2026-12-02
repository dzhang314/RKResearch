# The true nonzero raw helper self is incompatible with this late-helper flag

This is the **separate nonzero-self case** for the
[zero-self signed moment
rigidity](../dirk14-raw-helper-fresh-before-zero-self-rigidity/README.md).
It keeps the very same old \(8+12\) fold, support,
literal chronology, actual low laws and genuine
\(W_9\) nontrap vertical used there. In particular
the first seven reversed physical rows are
\(0,1,r,u,1,z,w\), the second \(r\) is still
future, and \(w\) is the sole, nonzero-\(H\) raw
zero-weight helper. This result does **not** assert
anything about a first \(r\) with no earned
\(W_9\) vertical, or a different old or new topology.

Let \(\mathcal M=N^\top\), \(X=\eta Y\), \(\eta\ne0\),
and keep the original \(H=\eta^{-1}\mathcal M G-G/2\).
We do not set \(\mathcal M_{ww}\) to zero. Its true
contribution to the marked first row will be the
very pivot in the proof.

## The additive self term and what it does not affect

Use \(y=u,1,z\), their three true effective heights
\(h_y\ne0\) (with the signed trap's actual effective
height \(h_t/2\)), their monic numerical hull
\(\phi\), and \(f=Y\phi\).
Let \(p_z\in P_4\) be the actual interpolant
on \(0,r,u,1,z\); on the actual active columns its
height representative is \(p_z(Y)-3h_tg\).
The \(W_8\) transported \(V=e_r-e_{r'}\) and actual
degree-five scalar hull still give the original
primitive ratios \(Jf/h\) and \(J(Yf)/h\)
of degree at most two, zero at \(w\): their
inputs at the raw helper are zero
(the helper weight is zero and the vertical uses
only the two \(r\) columns).
The true \((Y-w)H\) input has zero helper entry
regardless of \(\mathcal M_{ww}\), so its
representative \(k=(Y-w)p_z-e(Y-r)f\) gives
the same original ratio \(Jk/h\) of degree at
most two, with zero at \(w\).
Here \(e=[Y^4]p_z\); the real trap term of this
input is still \(-3h_t(1-w)g\).
All these positions and grades are exactly as
proved in the zero-self leaf.

The first marked affine ratio \(Q\), from the
actual \(\mathcal M H\in W_9\), changes at the helper.
After subtracting the affine \(\mathcal T(p_z)-3h_t\)
define \(S\in P_1\). On the settled proper sites
\(S(y)=Jp_z(y)/h_y\). The earlier active weighted
donor functional at \(w\) has the same value
\(\mathcal T_w(p_z)-3h_t\); the additional actual
raw input from its self is \(\mathcal M_{ww}H_w\).
Dividing that raw output by the nonzero
\(\eta H_w\) gives the **original** identity
\[
                       S(w)=\mathcal M_{ww}/\eta .
\]
We have not divided by the zero weight or
discarded this additive self term.

## The independent composed moment

Define the same finite functional as in the
zero-self proof,
\(L(F)=\sum_y F(y)/[h_y(y-w)\phi'(y)]\),
and \(B=L\circ J\) on \(P_5\), where \(J\)
is the primitive of zero constant.
The actual unaffected primitive comparisons
give \(B(f)=B(Yf)=B(k)=0\).
Thus \(B\) still descends to evaluation on the
four original scalar sites \(0,u,1,z\):
its kernel includes precisely the needed
subspace \(fP_1\), and any degree-at-most-five
input may be reduced by \(f\) to those four
evaluations. Write this evaluation representation
as \(B(g)=\ell_0 g(0)+\sum_y \ell_y g(y)\).
From the identity for \(k\),
\[
                       B((Y-w)p_z)=0 .
\]

We do not assume \(B(p_z)=0\) here. Instead the
original affine \(S\) gives
\[
 L((Y-w)Jp_z)=\sum_y \frac{S(y)}{\phi'(y)}=0
\]
by the leading-cardinal test on the three actual
proper labels. The zero-constant integration
identity
\[
 J((Y-w)p_z)=(Y-w)Jp_z-J(Jp_z)
\]
then proves \(B(Jp_z)=0\).
In this composition the input **to \(B\)** is
\(Jp_z\in P_5\), so the already proved evaluation
factorization applies. The outer polynomial
\(J(Jp_z)\) need not itself be in \(P_5\);
it is evaluated by \(L\) on the output side.
Also \((Y-w)p_z\in P_5\). Both these inputs
vanish at \(0\); no origin coefficient is lost.

Set \(A=\sum_y\ell_y h_y\),
\(C=\sum_y\ell_y y h_y\), and write \(S(Y)=aY+b\).
Evaluating those two original equations gives
\[
                       C-wA=0,\qquad aC+bA=0.
\]
Their determinant, up to sign, is \(S(w)\),
the actual nonzero \(\mathcal M_{ww}/\eta\).
Thus \(A=C=0\), exactly the two definite
moment equations of the zero-self proof,
obtained here without silently setting the
helper self to zero.

## Conclusion and scope

The fully checked signed three-site recurrence
and all its resonances from the separate proof
now apply unchanged. They use only these last
two equations, \(B(f)=B(Yf)=0\), and the real,
separated, live support. They recover
\(h_y=\tau y f'(y)\) for one nonzero \(\tau\),
the same symmetric cubic and original helper
clock \(w\), and therefore the actual
\(p_z=\tau(Yf)'+\alpha f\).
At the settled sites \(Jp_z/h=\alpha Jf/h\).
The latter is the recovered affine ratio
with root \(w\), so \(S(w)=0\).
This contradicts the original nonzero-self
output exactly.

Together with the zero-self rigidity and the
separate [affine eighth
cap](../dirk14-raw-helper-fresh-before-affine-eighth-cap/README.md),
both raw self cases are now covered **under the
stated chronological and \(W_9\) vertical
hypotheses**. No unconditional general real
twenty-stage restriction is claimed. In
particular a grade-nine-flat first \(r\)
whose vertical is not otherwise earned is
not handled by this dispatch.

Requires Python 3 and SymPy; no source imports.
The prior recurrence replay remains independent.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
