# True rank-three shared old decoder with a real 20-stage ordinary-eleven tableau

Retain the eight distinct real, positive scalar masses and
the actual \(F_9\) of the
[20-stage shared-endpoint entrance](../erk12-f9-shared-endpoint-entrance).
There are four signed old pairs, a shared truthful scalar
\(A\) at reverse \(p\), an altered shared rough scalar \(B\)
at reverse \(1\), and only the reverse-zero scalar stage
folds forward. The literal count remains
\(9+8+8-4-1=20\).
Here a new actual old covector changes live quartic values.
Unlike the entrance this is a real ordinary method of
**exact order eleven**. It does not improve the real
order-twelve stage bound.

## Raising the true old fourth rank

Keep the first five actual old rows \(0,a,b,p,p\) of the
previous construction. In old-horizon units \(p=1\)
write
\[
 d=Lc-c^2/2,\qquad
 L(c^2)-c^3/3=d\,E(c),\qquad Ld=d\,J(c).
\]
The affine polynomials \(E,J\) follow from actual reads at
the first two nonzero old rows. The verifier checks the
resulting true old words throughout the combined bank.
Let \(q\) be the quadratic interpolant of the three actual
\(L(Cd)/d\) ratios at the distinct dirty rows \(a/p,b/p,1\).
At the actual new \(B\) (clock \(w=1/p\) in these units),
choose \(d_B=1\) in old-horizon units, prescribe
\[
 L_Bc=w^2/2+1,\quad
 L_B(c^2)=w^3/3+E(w),\quad
 L_Bd=J(w),\quad L_B(Cd)=q(w),\quad L_B\mathbf1=w .
\]
These five independent actual rows determine the five
causal taps uniquely. There is no positive/negative pair at
\(B\). After scaling back, the six-coordinate basis
\(1,c,c^2,c^3,d,Cd\) is full, the real \(D_R\) is truly
cubic on all old words through length three, and \(A\)
keeps its original truthful quartic value and literal
\(I_pD_R\) row.

With actual old deficits \(\sigma=w-D_R W\), the 16
original degree-four words now have span of dimension
**three**. Their leading-clock subspace \(V_C\) has
dimension **two** and \(V_C+YV_C\) has dimension **four**.
In the one-dimensional quotient \(V/V_C\), the primitive
word \(LW_3\) is exactly the multiple given by the
nominal cubic coefficient of \(W_3\) of the genuine
\(L Y^3\) deficit. These claims are checked on the
original six-coordinate words, not on nominal old shapes.

## A real additional action and the actual ordinary-eleven solve

On the six distinct live nonendpoint sites \(x_i=1-y_i\)
in reverse chronological order, put
\(K=X(X-1)(2X-1)\). Let \(z\) be the nonzero
one-dimensional linear profile with \(z_A=0\) and
\(z\perp\lambda K\mathbb R[X]_{\le3}\).
Its exact barycentric entries on the other five sites are
proportional to
\[
 1/[\lambda_i K(x_i)\prod_{j\ne i,A}(x_i-x_j)].
\]
Normalize the first such entry to \(1/50\).
Add a literal old covector \(z_i (D_R)_3\) to each
later receiving row, where \((D_R)_3\) extracts
the degree-three coefficient. This annihilates
all actual inputs through word length two,
but it changes the actual live \(L Y^3\) value
at its first affected receiver by \(1/50\).
It is not a change of old coordinates.

After this choice, solve for the chronological scalar
innovation taps. At degree four the actual primitive
type \(W=L W_3\) has live value error
\(z m(W)\), where \(m(W)=[Y^3]w_3\);
leading-clock words have \(m(W)=0\).
The 16 real fourth inputs give the affine equations
\[
 \sum_i\lambda_i h(x_i)
   \left(-I_{y_i}\sigma+
       \sum_{j<i}\Gamma_{ij}
               [\sigma(y_j)+z_jm(W)]\right)=0,
 \qquad h\in H .
\]
Here \(H=K\langle1,(2X-1)^2\rangle\) is the actual
size-six span. The remaining direct primitive term
\(z_i(D_R)_3 W\) is paid by \(z\perp\lambda U\).
The original size-six unary parent differs from
\(I_X h\) by an element of the true \(U=K\mathbb
R[X]_{\le3}\), so its pairing with the live word
error is likewise paid. The length-three prime size-seven
terms are paid by the same \(z\)-annihilation.
The verifier finds exact rank six on the ten strictly
causal taps and tests the affine equations on **all
16** original fourth words plus both genuine H reads.
It then rebuilds the actual reverse rows and checks
these same payments without the rank reduction.

The signed transpose and all four old reciprocal
column corrections are checked on the actual coefficients.
The reverse-zero scalar outgoing column is zero;
it really folds forward. The rough \(B\) column is
live, so this does not fold the other endpoint.
After adding actual columns and weights across all five
prescribed fusions, the 20 survivors are strict and
pairwise distinct.

## Exact rooted census and replay

The full leaf-graft check uses the resulting literal
primal tableau, not the reduced equations. It checks
**all 3,047 original rooted equalities through eleven**.
The first failed tree of size twelve is
~~~text
[[][][][][][[][][][][]]]
~~~
with normalized error exactly nonzero in the
degree-eight real field (approximately \(0.0005872638527117\)).
This is an independently reproducible positive
order-eleven stage layout, not a numerical estimate
or an order-twelve assertion.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B old.py | cmp - old.log
SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~

Use Python 3 and SymPy. Set RK_RESEARCH_DIR for
scratch replay; the two reused entrance source
files are pinned by exact content checksums.
