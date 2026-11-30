# Closing the remaining zero-weight cases of the fixed affine first-Beta architecture

Use the first eight strict physical rows of the
[fixed affine head](../erk12-beta-thirteen-paid-dormant/README.md)
at any nonzero real scale \(e\), then eleven ordinary rows.
Assume:

- The origin, \(e\), and all eleven ordinary clocks are distinct.
- The three initial rough-row weights are zero; the
  equal-clock family has a nondegenerate real
  \(2\times2\) parameter moment block.
- Each scalar row, **including any unpaid ordinary row**, has
  the pointwise nominal rooted values through size four.

Then **no true first-Beta row through eleven exists for any
real origin or ordinary weights**, including zero weights.
This packet treats a dead origin and the case of a live origin
with two or more dead ordinary weights. The separately proved
[one-dead](../erk12-beta-first-dead-closure/README.md) and
[all-live](../erk12-beta-signed-family-closure/README.md) cases
complete the live-origin cases. It does not cover a degenerate
family block, repeated ordinary clocks, nonzero early rough
weights, or a different head. No terminal-live \(\Theta\)
assumption and no high rational ansatz is used. The real ordinary
order-twelve upper remains 21.

## The paid dimension and the first dead position

Write \(\mathcal V_n\) for the actual rooted stage span through
size \(n\), \(C\) for diagonal clock multiplication, and \(p\) for
the proposed first-Beta row. Root-leaf addition is \(C\).
The normalized pure bushes \(C^j\) have payout
\(\ell_1 X^j\), where \(\ell_1 f=\int_0^1(1-X)f(X)\,dX\).
The origin and simple ordinary coordinates enter the bilinear
form with their scalar weights. On the four actual family rows
of clock \(e\), the low errors are affine in
\(u=(1-t)/(1-3)\), with virtual input \(B\) at \(u=0\).
Use the constant and slope coordinates there, with block
\[
                 \begin{pmatrix}\mu_0&\mu_1\\
                                   \mu_1&\mu_2\end{pmatrix}.
\]
By “paid” below we mean the vector on this nondegenerate
quotient: discard all unpaid ordinary and rough directions,
but keep both family coordinates.

Let \(E\) be the paid size-five primitive error space and \(D\)
the paid size-six primitive errors. The actual flat identities
make \(\mathcal W=E+CE+D\) totally isotropic and orthogonal
to the positive six-dimensional pure space of polynomials of
degree at most five. The inclusions and degree budgets are
exactly those in the first two sections of the
[one-dead proof](../erk12-beta-first-dead-closure/README.md#actual-dead-transmitter-and-weighted-shape-reduction):
single-child tests, mixed pairs of children of sizes four and
five with zero or one added leaf, and quadratic tests with two
children of size five.

There is a nonzero actual family slope in \(E\).
If \(\dim(E+CE)=1\), its generator is a \(C\)-eigenvector
supported only in that slope at clock \(e\); its linear and
square tests force \(\mu_1=\mu_2=0\), impossible.
Thus \(\dim(E+CE)\ge2\). All these vectors have zero family
intercept, while a size-five child bush contributes the actual
nonzero intercept \(B C^4-e^5/5=e^5/210\) to \(D\).
So \(\dim\mathcal W\ge3\).
For \(m\) dead ordinary weights and \(\eta=1\) if the origin
weight is zero (else \(\eta=0\)), the paid dimension is
\(14-m-\eta\). A positive six-space with a three-dimensional
totally isotropic subspace in its orthogonal complement requires
\(14-m-\eta\ge6+2\cdot3\). This closes \(m+\eta\ge3\).

Now take a live origin and \(m=2\). Equality forces
\(\dim\mathcal W=3\) and \(\dim(E+CE)=2\).
If \(E\) had dimension two it would be \(C\)-invariant and
would have a nonzero projection to some paid simple ordinary
coordinate (its family projection is a single slope and the
origin errors vanish). Spectral interpolation would produce
a paid coordinate unit in \(E\), contrary to the linear payout
zero. Thus \(E=\langle h\rangle\) with actual family value
\(h_eu,\ h_e\ne0\).
In particular the literal payouts are
\[
  p(hC^j)=0\quad(j\le6),\qquad
  p(h^2C^j)=0\quad(j\le2),\qquad
  p(D_t C^j)=0\quad(j\le5),\qquad
  p(hD_t C^j)=0\quad(j\le1).
\]
Here \(D_t(e,u)=a_t+b_tu\), with some \(a_t\ne0\).

The old-zero actual relation through size four has nominal
\(f_4=X(X-e)(X-e/2)\), and \(I f_4=X^2(X-e)^2/4\)
for \(I f(X)=\int_0^X f\). At the first new clock \(x\),
its primitive read is zero by strictness, so its error is
\(-I f_4(x)\ne0\); at the family its error is zero.
Thus \(x\) must be dead as in the one-dead proof. Call the
other dead clock \(d\); it need not be adjacent to \(x\).

## A paid Christoffel line and physical dormant coordinates

All low error shape functionals on the scalar rows, including
at \(x,d\), factor through the fixed old-plus-nominal
size-through-four data. Indeed every physical row after the
first eight is nominal through size four, so a primitive read
of a linear combination of through-four shapes depends only
on the first eight values and the nominal four coefficients.
That data has rank six; its through-three restriction has
rank four. Each primitive error vanishes on the through-three
shapes. The actual slope at \(e\) and the actual error at \(x\)
are independent by the \(f_4\) test and form a basis of this
two-dimensional shape-functional space. The fixed
[exact shape-rank check](../erk12-beta-thirteen-paid-dormant/head13.py)
then isolates each of the first three rough axes in actual
\(\mathcal V_5\): the corresponding three literal combinations
have zero nominal data and zero for both these error
functionals, hence zero at every scalar row including \(d\).

Apply this also to \(A f_4-I f_4(C)\) interpreted on its
actual shape combination and remove the three old rough
axes. It is zero on the entire paid layout and gives a
nonzero raw vector supported on \(x,d\), with \(x\) component
nonzero. If its \(d\) value is nonzero, two leaf multiples
of degree zero and one separate both physical units by
size six because \(x\ne d\). Otherwise \(e_x\) alone is
already in \(\mathcal V_5\). This argument does not assume the
first live row can read \(x\) directly, and remains valid if
\(x=e/2\).

Independently, the true origin mass is forced:
\(p_0=q_0=\ell_1 J/J(0)\), where \(J\) is the monic
degree-five factor of the left-Radau nodal \(XJ\).
The away-origin paid space is nondegenerate of dimension
eleven. Its pure six-dimensional Gram is
\[
          \ell_1(fg)-p_0 f(0)g(0),\qquad \deg f,\deg g\le5 .
\]
The five-space \(f(0)=0\) is positive and is orthogonal
to \(J\); \(\ell_1 J^2=q_0J(0)^2\).
Since \(J(0)\ne0\), if \(p_0\ne q_0\) that pure
six-space is nondegenerate, leaving only five dimensions
for the orthogonal totally isotropic \(\mathcal W\),
impossible. Thus \(p_0=q_0\).
The nonzero radical line is \(J^\sharp\), which is
\(J(C)\) on the away-origin layout and zero at the origin.
After removing the positive five-space and a hyperbolic
pair with one direction \(J^\sharp\), the remaining
nondegenerate space has dimension four. A three-dimensional
totally isotropic subspace orthogonal to \(J^\sharp\)
must therefore contain \(J^\sharp\). This proves
\(J^\sharp\in\mathcal W\) on the paid layout.

Lift it by the actual size-at-most-six generators of
\(\mathcal W\), subtract the physical pure \(J(C)\), and
remove already isolated rough and dead coordinates. This
produces \(-J(0)e_0\) if there is no residual \(d\)
coordinate. If there is a residual \(d\) coefficient,
a further leaf multiplication isolates \(e_d\) by
size seven because \(c_d\ne0\), and now \(e_0\) as well.
We are left with precisely two branches:

1. Both dead units and the origin unit are present by size seven.
2. The first dead unit \(e_x\) is present by size five; the
   origin unit is present by size six; \(d\) can be retained
   in the ten remaining ordinary coordinates with its weight zero.

## Nine paid ordinary coordinates when both units separate

Let \(S_9\) be the genuine physical \(\mathcal V_9\) subspace
supported solely on the nine paid ordinary coordinates.
It is not full. If it were, apply the first-Beta identities
\(pA=p(1-C)/2\) and
\(pCA=p[(1-C)/2-(1-C)^2/3]\) on the two column units at the
last two live ordinary rows. Strictness at the last forces
clock one, and the equality of the two left reads at its
predecessor forces that distinct clock to be one also.
Intervening dead rows contribute neither to \(pA\) nor to \(pCA\).

After dividing by \(C-e\), \(S_9\) contains the pure degree-seven
polynomials, since their pure lifts vanish on the family and the
other coordinates can be removed by size seven. This is an
eight-dimensional subspace; lack of fullness makes it the entire
normalized \(S_9\).
For an actual error \(h\) use \((C-e)C^j h\) with \(j\le3\);
for any \(D_t\) use \((C-e)C^j D_t\) with \(j\le2\).
Remove all unpaid and origin axes as above.
The unique constant-numerator barycentric annihilator of
the eight pure modes gives precise polynomial models on
the nine paid ordinary sites:
\[
                   h=H(C),\quad\deg H\le4,\qquad
                   D_t=G_t(C),\quad \deg G_t\le5 .
\]
The bounds follow from the four or three vanishing
barycentric moments, respectively, on nine distinct sites.

The true scalar functional off the origin is
\(\nu=\ell_1-q_0\operatorname{ev}_0\) through degree ten.
Its five positive nonzero Radau sites are the roots of \(J\).
The tests \(p[h(C-e)f]=0\) for \(\deg f\le4\) now say
\(\nu[H(X)(X-e)f]=0\). The factor \(X-e\) makes the actual
family match the scalar term there. Isolating each of the
five scalar atoms shows \(e\) is one of them; otherwise
\(H=0\), leaving only the impossible paid pure slope.
Also \(H(e)\ne0\) and \(H\) kills the other four sites.
Let \(q_e>0\) be the Radau mass at \(e\). The true linear
and square \(h\) tests say, for \(v=\mu_0-q_e\),
\[
                        vH(e)=\mu_1h_e,\qquad
                        vH(e)^2=\mu_2h_e^2 .
\]
Nondegeneracy gives \(v\ne0\) and the quadratic family block
is exactly the two-phase rule of mass \(q_e\) at \(u=0\)
and mass \(v\) at \(\delta=H(e)/h_e\).
Thus the nine ordinary weights and the added virtual
matching weight \(v\) at \(e\) reproduce the four remaining
Radau sites through degree ten.

For any actual \(D_t\), the mixed test \(p hD_t=0\)
has polynomial part \(H G_t\) of degree at most nine,
which is killed by the four sites. The difference is
\(vH(e)[D_t(e,\delta)-G_t(e)]\); hence it is zero.
Now \(p D_t C^j=0\) for \(0\le j\le4\) has polynomial
part \(G_tX^j\) in that same four-site measure, plus the
\(e\) atom \(q_e a_t\).
Five-site Vandermonde gives \(q_e a_t=0\) for every
child, contradicting the literal nonzero intercept.

## Retaining the second dead coordinate in the ten-site proof

In the other branch the genuine \(e_x\) and rough units are
available by size five. Work on the ten raw ordinary sites
after \(x\), not on their nine-dimensional paid projection.
The proof beginning at
[the late-only degree bound](../erk12-beta-first-dead-closure/README.md#the-late-only-degree-bound)
applies with **one zero simple weight** at \(d\). Its early
transfer identity for \(A e_x\) is not needed here. For clarity,
the changes to the late proof are as follows.

1. The lack of fullness of \(S_9\) only uses the last two
   live columns, as above. The closures under \(C\), the
   normalization \(X(X-e)\), and all ten-point barycentric
   degrees use raw distinct sites, including \(d\).
   Therefore they give the same \(Uh=XV\) with
   \(\deg U\le2,\deg V\le5\). If \(V=0\), there are at most
   two live ordinary \(h\)-coordinates outside the family
   and their vanishing still follows from linear Vandermonde;
   the impossible pure-slope contradiction is unchanged.
2. In the large-degree branch the spaces \(S_7,S_8,S_9\)
   still have dimensions \(7,8,9\) and the top vectors
   \(v,w\) have **physical** supports on four and three
   consecutive late rows. The exact equations
   \(Av=k(C-a)v\), \(Aw=l(C-b)w\) and the Fubini recurrence
   are unchanged; every vector has at most one zero-weight
   coordinate in its physical support. Tests which force
   all weighted entries to zero or all live supporting
   clocks to equal one still contradict, because \(v\)
   has at least three live supporting clocks, \(w\) at
   least two, with nonzero physical values at each. The
   \(t\ne1\) density ratio uses no nonzero-weight premise
   on an individual site.
3. At an exceptional ordinary contact, or at a physical
   pole, the true atom argument forces \(p_c h(c)=0\),
   not necessarily \(h(c)=0\) at the dead \(d\).
   This is all that is used for weighted comparison:
   the contact matter in the mixed equations is killed,
   the other weights at the family remain nondegenerate,
   and the linear atom comparison still isolates \(e\).
   The construction of physical contact units is independent
   of weights and remains valid, including if the pole is
   at \(d\). The noncontact relation \(QFD_t=XB_*\) is
   obtained on actual physical sites with the same bounds.
4. Both no-contact divisions by \(F^2\), including the
   exceptional reference atom at \(F(e)=0\), use only the
   true scalar and mixed moments. A zero simple weight
   changes none of those comparisons. The rank calculation
   and any cancellation of \(X-e\) use it only as a nonzero
   coordinate divisor at the ten distinct sites. For \(F=X\),
   the true origin unit needed by that proof is available
   from the Christoffel lift in the present branch; if that
   lift had contained a residual \(d\) coefficient the
   preceding nine-site proof would already apply.

These observations account for the late proof's entire
dependence on individual nonzero simple weights. The
nonzero literal family intercept therefore gives the same
contradiction in all ten-site cases. No restriction on the
position of the second dead row was used.


## Dead origin

For \(p_0=0\) the paid dimension is \(13-m\), so \(m\ge2\)
has already been excluded. If \(m=0\) or \(1\),
the same paid dimension bound gives \(\dim\mathcal W\le3\).
The nonzero intercept and the \(C\)-spectral argument above
again make \(E\) a single slope mode, so the literal \(f_4\)
at \(x\) forces \(x\) to be dead. In particular \(m=0\) is
impossible.

For \(m=1\) the sole dead ordinary coordinate is \(x\).
Its physical unit and the rough units are in size five by
the same two-shape calculation, since there is no second
ordinary dead coordinate to remove.
Apply the [one-dead late-only proof](../erk12-beta-first-dead-closure/README.md#the-late-only-degree-bound)
to the ten live ordinary rows. The early extraction and this
part of the proof do not require a weighted origin slot:
\(h,D_t\) vanish at the physical origin regardless of its
weight, the pure normalizing \(X(X-e)\) kills it, and the
divided scalar comparison retains the atom \(q_0-p_0\) at
zero when \(F(0)\ne0\). That atom is killed by the factor
\(X\) in the true \(D_t\) comparison. The large-degree,
contact, exceptional pole and \(F(0)\ne0\) branches
therefore close unchanged. In the remaining \(F=X\) branch,
the first scalar comparison gives \(p_0=q_0>0\) before
any use of a physical origin unit. This directly
contradicts the dead origin. No assumption on the number
of nonzero individual weights within the family was made
beyond its moment-block determinant.

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The checker replays the fixed-head shape identities and the
rational Christoffel, degree and Fubini identities used in
the proof. The preceding case argument, not a numerical
sample or a collection of finite residues, proves the
obstruction.
