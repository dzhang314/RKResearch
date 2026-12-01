# The singular zero-mean reverse span in the quartic ERK12 splice

Keep the genuine forward source ranks, physical signed folds,
strict scalar chronology, old endpoint primitive identities
and actual combined length-four/clock-prefixed excess span
\(B_5\) of the
[quartic-source F8/R6 obstruction](../erk12-twenty-f8-r6-quartic/README.md).
There are still eight distinct live real degree-eleven scalar
sites including the endpoints. Replace the conventional true
fourth-word excess span by the rank-two **whole zero-mean**
subspace of \(B_4=Y(Y-1)\mathbb R[Y]_{\le2}\).
This is a distinct signed branch, with potentially exterior
sites. It also cannot yield ordinary order twelve.

The proof uses the already proved actual rooted gates for
these hypotheses, specializes their common primitive ratio
on the singular branch, then checks an exhaustive real
degree-26 elimination. It does not require a designated
old mixed clock or assume existence of a reverse bank with
the antecedent. Meanful rank-two spans not covered by the
other packets remain open.

## The singular branch is forced, not divided away

Let \(S(Y)=Y^2(Y-1)^2\) and let \(l\) be the first nonendpoint
reverse scalar clock. The zero-mean span has basis
\(S'\) and \((YS)'\). The genuine paired size-five/unary-parent
condition of the preceding proof is
\[
 u_0\int_0^1\sigma
    =Q_{\!I} I_l\sigma/G_5(1-l)\qquad(\sigma\in V).
\]
Here \(G_5\) is the degree-five monic orthogonal polynomial
for \(X(1-X)dX\), and \(Q_{\!I}\) is the sum of
\(\lambda_i G_5(x_i)^2\) over the six nonendpoint scalar sites.
The actual \(G_5\)-values are nonzero by live mesh
orthogonality. Both basis means vanish, while
\(I_l S'=S(l)\ne0\) by \(l\ne0,1\). Hence \(Q_{\!I}=0\).

For the reverse nonendpoint nodal polynomial
\(N(Y)=(Y-z)G_5(Y)+\epsilon G_4(Y)\), the same live
barycentric residual from the earlier proof gives
\[
 Q_{\!I}=G_5(1)q_*\,[1/N(0)+1/N(1)],\qquad q_*\ne0.
\]
Here the two endpoint denominators are nonzero,
since no nonendpoint node equals an endpoint.
Thus \(N(0)+N(1)=0\). By parity and the two
endpoint values of the orthogonal polynomials this is
\(G_5(1)+2\epsilon G_4(1)=0\), i.e.
\(\epsilon=-7/44\). The center \(z=1/2\) would
then give both endpoint collisions, so is excluded.
In particular it is not legitimate to discard this
case by a positive-weights argument; none is used.

## True second row and finite real exclusion

The first clock \(l\) is not an endpoint or a root
of \(G_5\), so also \(l\ne1/2\) and \(S'(l)\ne0\).
Let \(d=l+S(l)/S'(l)\). The true member
\(\sigma_*=(S(Y)(Y-d))'\) of the whole zero-mean
space is zero at \(l\). The actual centered
\(\delta(\sigma_*)\) profile on the six scalar
sites is a multiple of \(G_5\) by the full \(B_6\)
forward source sum and the paid \(V\)-tests.
At the second reverse site \(t\ne l\) its only
possible earlier interior tap from \(l\) is
therefore invisible to this particular
\(\sigma_*\). The exact second primitive gate
is
\[
 G_5(l)S(t)(t-d)-G_5(t)S(l)(l-d)=0 .
\]
Also \(N(t)=0\), with \(z=l-7G_4(l)/(44G_5(l))\)
because \(N(l)=0\). These expressions
are the original scalar chronological reads,
not decoupled nominal equalities on new sites.

Divide both polynomials in \(t\) by the guarded
factor \(t-l\) and clear denominators. The only
nonconstant factors in the resultant in \(t\) are
\(l^2,(l-1)^2,(2l-1)^4\), the fourth power of the
other factor of \(G_5(l)\), and one symmetric
irreducible degree-26 factor. All removed factors
are already excluded by the live mesh guards.
The code verifies the exact resultant factorization,
irreducibility and a six-root real Sturm count.

For each of the six isolated first clocks, six
distinct rational boxes exhaust the real roots
of \(N\) by the degree and strict outward endpoint
signs. Four of the other five node boxes are
rigorously incompatible with the second primitive
identity, so only one box is left as a possible
second clock. On the four remaining nodes the
previous actual third-last divided-slope test
has twelve distinct choices: four choices
of the third-last site and a choice of two
unordered last sites among the other three.
All **72** outward values of that true gate are
separated in magnitude by more than \(43/10000\).
The census includes the exterior sites and does
not assume positive actual masses. Thus none of
the genuine zero-mean rank-two fibres closes at
ordinary order twelve.

## Replay

From this directory, with the preceding quartic-source
packet installed as a sibling, run
**SYMPY_GROUND_TYPES=flint python3 -B certificate.py**
and **sha256sum -c MANIFEST.sha256**.
SymPy exact rational polynomial arithmetic and
python-flint Arb outward signs check every branch.
Decimal strings in the code specify rational bracket
centers only; the replay certifies their coverage.
No numerical fit or new real bound is claimed.
