# High prime forward sources force actual reverse low truth

Keep the fixed rational \(F_9,D_F\) used in the
[published real order-twelve witness](../erk12-twenty-one-real):
true forward source decoding through rooted size five,
and literal evaluation and primitive at
\(X=0,1/2,1\). Use a real signed-transpose scalar splice
with that forward attachment \((I-TE)D_F\), scalar
exactness through degree eleven, and any old signed
pairs whose incoming reverse rows agree exactly.
Their actual word responses then cancel with their
equal-opposite weights. This includes the
[shared-endpoint splice](../erk12-f9-shared-endpoint-entrance)
but requires no specified old clock order or low true
decoder. Conclusions are necessary for ordinary
order twelve, not stage upper bounds.

## Direct cancellation at a literal forward contact

For an original tree \(\tau\), write
\(g_\tau=|\tau|X^{|\tau|-1}/\tau!\) and
\(\rho_\tau=g_\tau-D_F\Phi_{\tau,F}\).
Every initial large subtree of size at least six
whose children all have size at most five will be
called **prime** here, i.e. first on the high-child
path. Its actual \(\rho_\tau\) is zero at each of
the literal forward contacts, because all its
child integrals are exactly paid there.

A genuine root of size at most twelve permits at
most one chain of subtrees of size at least six:
two disjoint such subtrees would require at least
one more common ancestor, giving size thirteen.
Follow that high-child chain from its first source
\(\tau_0\) through its ancestors \(\tau_j\)
below the final desired root. Let \(P_j(X)\) be the
product of the true nominal antiderivatives of the
other children at its immediate next parent.
They are all small (size at most five).
At a literal forward contact \(s\) the actual
forward parent satisfies
\[
 \rho_{\tau_{j+1}}(s)=P_j(s)I_s\rho_{\tau_j}.
\]
Indeed its actual forward stage evaluates that
literal \(I_sD_F\) on the one high child and its
exact values on every small sibling.

The source decomposition of the actual signed
transpose uses the scalar contribution
\[
 \lambda_i\bigl[
    \rho_{\tau_j}(x_i)(L W_j)_i
   -(I_{x_i}\rho_{\tau_j})(W_j)_i\bigr],
\]
as in the original exact-order proof. At \(x_i=s\)
the consecutive reverse contexts obey
\((W_j)_i=P_j(s)(L W_{j+1})_i\), literally.
Thus the adjacent two terms cancel immediately
at each such contact, even if its actual scalar
row receives, transmits, or has very rough words.
The first source vanishes there, and the last
root-side context consists only of clock factors,
so its value is true independent of that row.
Subtracting the analogous nominal combination,
every contact's **direct** contribution to a
rooted error through twelve disappears. No
assertion is made that it cannot affect the
other scalar rows through its outgoing taps.
This works for each raw scalar slot, including
a genuine repeated contact.

## Exact ranks of all original prime sources

Set \(K=X(X-1)(2X-1)\). For each size-six
through size-ten prime group the checker reads
every original rooted shape on the actual
rational forward rows. The exact ranks of the
cumulative true discrepancy spans are:

| Largest prime size | New actual shapes | Cumulative rank | Exact span |
|---:|---:|---:|---|
| 6 | 20 | 2 | \(K\langle1,(2X-1)^2\rangle\) |
| 7 | 28 | 4 | \(K P_3\) |
| 8 | 47 | 5 | \(K P_4\) |
| 9 | 83 | 6 | \(K P_5\) |
| 10 | 142 | 7 | \(K P_6\) |

Here \(P_j\) denotes real polynomials through
degree \(j\). Each claimed dimension is exact,
and the program also checks membership by
genuine evaluations at all three contacts,
degree, and adjoining the displayed basis.
The size-six span is already the original
F9 rank-two calculation.

## Consequences on distinct or pooled live labels

Use distinct effective labels \(x\notin\{0,1/2,1\}\);
these are the \(K\)-live labels. With a repeated label,
regard truth as the weighted aggregate of its original
scalar values: for each actual reverse word \(W\)
subtract the nominal word value times its aggregate
mass. Then the necessary moment equation is about
the **weighted original error**, not equality of
the individual values or sequential rows.

Suppose live values through length \(d\) are
truthful in that sense. Use a prime source of size
\(m\le11-d\) with an arbitrary actual length-\(d\)
outside rooted context. Other forward sources in
the treated tree have smaller contexts and true
value and primitive by the established grades.
The literal-contact error telescopes as above.
Thus the actual next primitive error is
orthogonal to the tested prime span, on the
live labels. A reverse clock prefix is already
true, and \(Y=1-X\) is obtained by lower actual
rooted contexts, so this covers all words of
length \(d+1\). This proof uses actual trees of
grade \(m+d+1\), not any independent nominal
source combinations assumed before their
rooted relations.

The ranks for \(d=1,2,3,4,5\) are respectively
\(7,6,5,4,2\). In particular, with at most six
distinct live scalar labels and an actual
quartic-true live observation \(A\), all live
words through length four are forced true:
length one is the actual clock; the first two
Vandermonde ranks force lengths two and three;
length four has at most five remaining live
errors after the true \(A\), and rank five
kills all. With seven distinct live labels and
the same \(A\), words through length three
are forced true and the actual length-four
error is confined to a single line with
its \(A\)-coordinate zero. These conclusions
have no positivity or interior-abscissa premise.

## Replay

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~

The exact rational checker uses the pinned original F9
source program; set RK_RESEARCH_DIR when needed in scratch.
