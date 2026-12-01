# Exact real 20-stage order eleven with dependent cubic actions and an independent latent quartic

Retain the literal \(F_8\) at parameter three and
the positive ten-site scalar rule of the
[seven-old entrance](../erk12-f8-four-shared-latent-ten).
Use three old signed pairs at \(0,a,b\), and four
actual paid scalar old observations \(p,p,t,r\)
following them. The two raw \(p\) copies are
quadratic-rough; their actual weighted average
is truly cubic. The clean \(t,r\) observations
along with origin and that average interpolate
the old cubic \(D_R\). Both scalar endpoints
truly fold forward. The exact count is
\(8+6+11-3-2=20\).
This is a literal ordinary method of
**exact order eleven**. It is not an ordinary
order-twelve upper bound.

Unlike the
[independent-action order-eleven method](../erk12-f8-four-shared-latent-eleven),
the two old primitive differences
\(M_p=\ell_p L-I_pD_R\) and
\(M_t=L_t-I_tD_R\) are proportional on
all genuine cubic words. Their exact
ratio is \(\nu=-1817401/217503\).
The full old covectors are nevertheless
linearly independent: \(M_t-\nu M_p\)
is a **nonzero** multiple of the true
old cubic-annihilating \(\mu\).
Thus the rank loss is on actual cubic
words, not a nominal loss of an entire
physical row or a suppressed high tap.

## Genuine cubic and fourth frames

Use the same fixed first five old
observations as the prior rank-three
forward comparison, with two originally
opposite \(d=Lc-c^2/2\) defects at \(p\).
The genuine causal \(t\) row pays its four
lower reads and the original two cubic
primitive discrepancies in the ratio
just stated. The actual seventh \(r\)
row pays the first four lower reads
and the two prescribed scalar profiles
on the original \(c^3,Cd\) inputs.
Its six-earlier-row solve is
invertible, and the full seven-old
cubic frame has actual rank six.

The actual fourth-excess span \(V\)
now has rank **two**, rather than three.
The leading-clock part is still rank
one. The joint original map
\(W\mapsto(\sigma_W,\mu(W))\) has
rank **three**, with \(\mu(c^4)=1\).
So a genuine zero-deficit primitive
input still drives the new independent
quartic transmission. The replay checks
these ranks on all original words,
as well as the actual \(M_t-\nu M_p\)
comparison in the full old coordinates.

## Actual affine and literal checks

The strictly lower independent scalar
innovation starts only on the five
remaining live labels. The direct cubic
action uses the two exact \(Z_1,Z_2\)
profiles that annihilate the actual
\(\lambda X(X-1)P_5\) tests. Their
cubic restrictions now combine to
the single actual nonzero profile
\(Z_1+\nu Z_2\); the independent
\(\mu\)-weighted action is kept
in the actual physical columns.
The true \(H\)-weighted next
primitive equations have rank **nine**
on fifteen unknowns (ten innovation
taps and five later true latent taps).
An exact solve pays all original
16 inputs on the entire true reverse
matrix. No assumption of independent
size-twelve paired rows is made.

All actual normalized negative-old
columns and both scalar endpoint
columns obey the five true primal
fusion identities. Their outgoing
weights and columns are added only
across genuinely equal rows.
All 20 remaining strict primal rows
are pairwise different, including
the two rough \(p\) copies and both
separate shared \(t,r\).

The independent exact literal
leaf-graft recursion checks all
**3,047 original rooted conditions**
through eleven. The first failed
size-twelve tree is
~~~text
[[][][][][][[][][][][]]]
~~~
and its normalized error is exactly
nonzero in the real quadratic field
(approximately \(0.0001664211018492\)).
This is an exact positive comparison,
not a residual tolerance or an
unrestricted stage bound.

## Replay

Use Python 3 and SymPy. Set
RK_RESEARCH_DIR for isolated scratch;
the root utilities and earlier exact
F8/old source files are pinned.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B ingress.py | cmp - ingress.log
SYMPY_GROUND_TYPES=flint python3 -B physical11.py | cmp - physical11.log
sha256sum -c MANIFEST.sha256
~~~
