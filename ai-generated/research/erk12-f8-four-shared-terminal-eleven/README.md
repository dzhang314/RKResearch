# Last shared old observation: literal real width 20, exact ordinary order 11

This changes the actual chronology of the
[dependent seven-old tableau](../erk12-f8-four-shared-dependent-eleven).
The canonical truthful dense-five F8 head,
three old signed pairs, exact positive scalar
quadrature, rough \(p,p\) and clean shared \(t,r\)
are retained. But \(r=37/50\) is now the
**last live reverse receiver**, after all five
unshared scalar rows; those rows have zero
physical coefficient at the future old \(r\)
column. The actual \(r\) row is allowed to read
them and has a genuine nonzero tap from at
least one. This is not just reordering a fixed
tableau. Both silent scalar endpoints, three
old signed fusions, and two literal forward
endpoint fusions are kept. The total is
**20 strict, pairwise distinct physical stages**.

## Causal reconstruction with the true latent old input

From the source exact quadratic-field literal
old bank, cubic rank on all seven original
old columns is six with unique true annihilator
\(\mu\), normalized on \(c^4\); the six
predecessors of \(r\) have full cubic rank,
verified here by \(\mu_r\ne0\).
Use the actual distinct old cubic payment
profiles \(Z_p,Z_t\) and full old covectors
\(M_p,M_t\). They agree up to a scalar on
true cubics only; both actual quartic
contributions are retained.
Let \(q_r\) be the actual \(r\) cardinal in
the old decoder \(D_R\). At row \(i\)
the original base old covector
\(B_i=I_{y_i}D_R+Z_p(i)M_p+Z_t(i)M_t\)
is replaced by the exact
\[
                 B_i-\frac{(B_i)_r}{\mu_r}\mu .
\]
Each allowed earlier unshared input \(j\)
has the actual causal vector
\[
               e_j-\mathrm{ev}_{y_j}D_R+
                          \frac{q_r(y_j)}{\mu_r}\mu .
\]
Both physical \(r\) coefficients are
identically zero. The compensated old part
is strictly supported before \(r\); the independent
scalar tap \(e_j\) is earlier than the recipient
in the actual order. All true values at the
old seven coordinates through length four
are rechecked, not assumed from the old schedule.
In particular, raw primitive terms into \(r\)
read truly cubic earlier scalar rows and the
compensation kills all actual old cubic inputs.

The original three size-six forward source
covectors \(H\) impose affine length-four
conditions on all sixteen genuine old
fourth inputs. On the five unshared and
last shared \(r\) rows there are 15 earlier
independent taps. The exact system here has
rank **nine**, with the same augmented
rank, and the exact coefficients satisfy
its full original residual. The explicit raw
\(L,Y\) word replay rechecks every lower
value and all those true \(H\) payments,
independently of the solve matrix. It verifies
the nonzero tap into last live \(r\).

The signed transpose builds 25 raw primal
rows. The three actual normalized signed
columns match and both scalar endpoints really
are silent, so after adding affected columns
and output weights all five **literal** fusions
are checked entrywise. The survivors are 20
strict, pairwise distinct primal rows.
The last reverse \(r\) appears at literal
primal row index 8 (zero-based).

## Full rooted exact check

A literal leaf-graft census over the exact
real quadratic field verifies all **3,047
ordinary rooted conditions through size 11**.
The independent partition checker builds
the trees by nondecreasing multisets of
direct child IDs and verifies the same
3,047 equalities.
The explicit size-12 tree
~~~text
[[][][][][][[][][][][]]]
~~~
fails exactly, with normalized defect about
\(0.0006418519159151\).
No order-twelve upper-bound claim follows;
the purpose is a positive exact, physically
different entrance for the genuinely terminal
shared-stage boundary.

## Replay

Python 3/SymPy. Set RK_RESEARCH_DIR to the
canonical research tree if working in scratch;
the exact dependent entrance should be adjacent
or set RK_DEPENDENT_PACKET to that frozen directory.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B terminal.py | cmp - physical.log
SYMPY_GROUND_TYPES=flint python3 -B partitions.py | cmp - partitions.log
sha256sum -c MANIFEST.sha256
~~~
