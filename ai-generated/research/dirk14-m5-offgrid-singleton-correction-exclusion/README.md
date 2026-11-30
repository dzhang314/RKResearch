# Original real DIRK14 M5 off-grid overlap: singleton reverse correction is impossible

**Theorem.** Work in the original width-19 real ordinary
DIRK order-14 full-\(E_{11}\) \(M_5\) double gain, with
\((k,z)=(2,2)\), all numerical \(q\)-pools zero,
\(f_5=4,\ f_4=2,\ F_4\ne U_f\), and the actual forward second pure
axis overlapping the head at a clock \(\tau\) with \(G(\tau)\ne0\).
Use exactly the literal class quotient of the
[off-grid overlap theorem](../dirk14-m5-two-two-zero-pool-escaping-offgrid-overlap/README.md)
and its effective **nonzero inverse** correction clock set
\(\mathcal S\). The singleton case \(|\mathcal S|=1\) is
impossible. In particular the actual reflected cubic \(d=D_3\)
cannot be clock-local. The result also permits an inverse-zero
discarded correction; that correction is never read on our
anchored scalar inputs. It does not exclude two effective
nonzero clocks, overlap at a \(G\)-root, invariant \(F_4\),
or an unrestricted width-19 tableau.

## 1. Exact physical hypotheses and the only advances spent

Write \(Y=1-C\) in original reverse physical chronology,
\(N=A^{\mathsf T}\) with the indices reversed, \(\pi\) for literal
class sums, \(E\) for insertion at the **last reverse / first
forward** representative, \(Q=I-E\pi\), and \(N'= \pi N E\).
The prior theorem proves that \(N'\) is causal, \(Q\) commutes
with the clock, \(\operatorname{im}Q=U_r=M_4\), and
\(E_9=\operatorname{Ann}U_r\) is the actual 17-class algebra.
The retained ordinary vector \(\beta=\pi b\) is nonzero exactly
at the eight positive Lobatto clean classes. The literal
original terminal is the first reverse row, at \(y=0\), and
\(W=\pi q\) is zero there. The ordinary \(y=1\) clean is
retained at the literal first forward row, i.e. the last
reverse row. A pure mask or repeated clock does not add an
earlier ordinary class.

The six proper fixed clean clocks in retained **reverse**
chronological order are \(y_1,\ldots,y_6\), and \(a=y_1\).
Their labels are the six roots of
\[
 D(y)=1-27y+225y^2-825y^3+1485y^4-1287y^5+429y^6 .
\]
The grid is reflection-symmetric. In addition to the
off-grid \(\tau\) amplitudes (two separate \(W\)-live
classes of zero ordinary mass), exactly six of the seven
\(G\)-roots have \(q\)-support. The missing proper clean, if
one is missing, is last in this reverse order. Thus
\(W_i\ne0\) on the **first five** proper reverse clean classes.
Every \(W\)-live, \(\beta\)-zero retained row is at one of
\(y_1,\ldots,y_6,\ 1,\ u=a/2\). The prior theorem identifies
the singleton effective nonzero inverse clock
\(u=1-\tau=a/2\) outside the entire grid. The fixed half-knot
test is on **ordered** pairs of distinct proper labels and
thus rules out \(2b=a\) and \(2a=b\) for actual proper
reverse clocks as well. We never fold the two off-grid
amplitude classes into one head.

For \(p(0)=0,\ \deg p\le6\) the exact projected read is
\[
 N'(\beta p)=\beta Jp+ W\mathcal R[p],\qquad
 \mathcal R[p](y)=\sum_{j=4}^6 p_j R_j(y)-p(u)L(y),
 \quad \deg R_j\le j-3,\quad \deg L\le1,
 \tag{1}
\]
where \(Jp(y)=\int_0^y p(x)\,dx\).
To see this, the genuine errors for the powers \(y^j\)
before projection lie in \(M_{j+1}\); for \(j=1,2,3\) they
project to zero by the actual \(D_2,D_3,M_4\) flags,
and for \(j=4,5,6\) they project to \(W P_{j-3}\).
The last raw error is terminal-zero by the literal zero
reverse row, hence is in the genuine \(M_7^0\).
The missing correction is
\(\pi NQ(bp)=p(u)\pi N((Qb)|_u)=p(u)W L\),
since \(p(0)=0\), clocks commute with \(Q\), and only
\(u\) has effective nonzero inverse clock. Its output
is nonzero and lies in \(\pi M_5=W P_1\).
The one headed advance we use is simply
\[
                     N'W\in W P_2.                       \tag{2}
\]
It follows from genuine \(q\in M_5,\ Nq\in M_6\) and
\(N'W=\pi Nq-\pi NQq\): the last term is in
\(\pi M_5\). We do **not** assert a multiply/advance
cap for \(N'\) on \(Y^2 W L\); no \(\pi M_8^0\)
comparison or higher headed refund is used.

## 2. The true scalar prefixes fix one affine pencil

At the first five proper cleans put \(B_i=\beta_i/W_i\).
Scale the head representative \(q\) by a nonzero constant
so that \(B_1=1\); this merely rescales the coefficient
polynomials. For \(1\le i\le5,\ 0\le j\le5-i\), set
\[
 f_{ij}(y)=y^{j+1}\prod_{k=1}^i(y-y_k).
\]
The whole literal retained prefix through clean \(i\)
has \(\beta f_{ij}=0\): masks and heads have zero ordinary
mass, the literal reverse origin has inverse clock zero,
and the late ordinary \(y=1\) is not on this prefix.
Therefore (1) and causality give the **15** homogeneous
linear equations before \(B_1\) normalization,
\[
             B_i J f_{ij}(y_i)+\mathcal R[f_{ij}](y_i)=0 .
 \tag{3}
\]
For the certificate retain any true solution of (3) but
omit the row \((i,j)=(1,0)\) from elimination. With \(B_1=1\)
keep \(t=[y^3]R_6\) free. The fourteen remaining unknown
coefficients are ordered
\[
 B_2,B_3,B_4,B_5,\ L_0,L_1,\ R_{40},R_{41},\
 R_{50},R_{51},R_{52},\ R_{60},R_{61},R_{62}.
\]
The selected square system is nonsingular for every
ordered proper clock tuple. Cramer's rule therefore
expresses these unknowns as affine polynomials in \(t\)
with coefficients in the real splitting field of \(D\).
There is no assumption that \(t\) or any original
tableau entry is algebraic, nor that the omitted equation
is sufficient or redundant.

## 3. No headed retained row before the fifth proper clean

Let \(P_4(y)=y\prod_{k=1}^4(y-y_k)\).
At a \(W\)-live, \(\beta\)-zero retained row preceding
the fifth proper clean, both \(\beta P_4\) and
\(\beta Y P_4\) vanish throughout its actual prefix.
If its clock \(\rho\) is one of \(y_1,\ldots,y_4\),
the same \(\beta P_4\) vanishes through that clock's
ordinary clean too, wherever the clean is in this
chronology, because \(P_4\) already roots all four
proper labels. Comparing (1) at these two rows
would give \(B_i J P_4(y_i)=0\).
Here \(B_i\ne0\) and the published anchored primitive
gate proves \(JP_4(y_i)\ne0\) (degree five, three
other proper labels). This decides all repeated
first-four clocks without reducing a possibly zero
unknown ratio.

At any of the four other candidate clocks
\(\rho\in\{y_5,y_6,1,u\}\), the two required values
\(\mathcal R[P_4](\rho)\) and
\(\mathcal R[YP_4](\rho)\) are affine in \(t\) by (3).
Their constant/linear determinant is nonzero in
all 720 proper clock assignments. Thus they have
no simultaneous real zero. This proves the exact
claimed **retained reverse** cut. A head can share
the ordinary clock just treated, but it cannot
be the very same physical class, and a discarded
raw row is not a retained head representative.

## 4. Final quadratic fit using only the first five clean reads

For \(1\le j\le i\le5\) let \(P_{ij}\) be the
anchored Lagrange polynomial on \(0,y_1,\ldots,y_i\):
its value is 1 at \(y_j\) and 0 at every other
listed node. (Degree at most \(i\).) The genuine
scalar input with polynomial
\[
       p_i(y)=\sum_{j=1}^i P_{ij}(y)/B_j(t)
\]
agrees with \(W\) on every retained row up through
clean \(i\). All \(W\)-only rows are after the cut
just proved, all inactive rows have zero on both
inputs, and the literal reverse origin has \(W=0\)
and \(p_i(0)=0\). No later raw stage is being
interpolated: \(N'\) is genuinely causal in these
chosen physical representative indices.
Thus by (1),
\[
     V_i := (N'W)_i/W_i =
             B_i Jp_i(y_i)+\mathcal R[p_i](y_i).
 \tag{4}
\]
For \(m\ge i\) this has the polynomial numerator
\[
 S_i^{(m)}=\sum_{j=1}^i
   \Big[B_i J P_{ij}(y_i)+\mathcal R[P_{ij}](y_i)\Big]
                 \prod_{1\le k\le m,\ k\ne j} B_k(t),
 \qquad \deg S_i^{(m)}\le m,
\]
after multiplication by \(\prod_{k=1}^m B_k(t)\).
These are all true nonzero denominators at the
hypothetical \(t\).

By (2), the fifth and fourth clean samples in (4),
together with the first three, must be values of one
quadratic. Use the two four-point highest divided
differences on \(I=\{1,2,3,4\}\) and \(I=\{1,2,3,5\}\):
\[
 C_I(t)=\sum_{i\in I}
       \frac{S_i^{(\max I)}(t)}{\prod_{j\in I,\ j\ne i}(y_i-y_j)}=0 .
 \tag{5}
\]
They have degrees at most four and five respectively.
The replay verifies exact nonzero Sylvester determinants
for all 720 ordered proper tuples. Hence the two
equations in (5) cannot have a common real value \(t\).
This proves the theorem with no additional claim on
the multiclock case.

## 5. Independent original physical chronology (not needed in (5))

In the same singleton setting, the nonzero \(H=W L=\pi
N((Qb)|_u)\) has \(H_a/\beta_a=2a/3\), by subtracting
\(a\) times the \(p=y\) equation at the first proper
clean from the \(p=y^2\) equation and using \(u=a/2\).
In particular the map \(U_r\to\mathbb R^{17}\),
\(g\mapsto\pi N g\), has rank one and kernel exactly
\(\mathbb R d\) (since \(Nd\in M_4=U_r\)).
The first actual raw row with \(b_i y_i\ne0\) is
the first nonzero row of \(d\): earlier ones are
zero by causality and there the exact linear read
gives \(N_{ii}=y_i/2\) and \(d_i=b_i y_i^3/6\ne0\).
It is strictly before the representative index of
the first retained proper clean \(a\). Indeed there
is some ordinary nonzero entry in that class no later
than its representative. If the first proper
ordinary entry were that representative itself, the
\(d\)-sum on its class would be nonzero (all earlier
\(d\)'s are zero), contradicting \(d\in U_r\).

The restriction map from \(U_r\) to the raw prefix
through that representative is injective. A vector
with zero restriction has \(\pi N\)-value zero
at the \(a\)-class by actual raw causality through
every row in that class; since the rank-one image
is detected there, the vector is in \(\mathbb R d\),
and \(d\) has a nonzero raw entry already on the prefix.
If a discarded raw row were later than this cut,
its own class representative would also be later,
and their raw difference would contradict injectivity.
Thus **both discarded reverse raw rows** occur strictly
before the retained representative of the \(a\)-class;
this permits one of them to be an earlier raw row
of that very class, and is not a claim about its
earliest raw occurrence.

In particular both reverse axes cannot lie at the
off-grid overlap clock. If they did, all non-\(u\)
classes would be singletons and only weights at
\(0,u\) could exist before the representative of
\(a\). The raw exact \(D_2\) read then gives
\(d_i=(u^3/6)b_i\) on every \(u\)-row before this
cut, since \(bY^2=u\,bY\) on the prefix. Also
\(b|_u\in U_r\) since both off-grid amplitude class
pools and any overlapping h-only class pool are zero.
Injectivity yields \(d=(u^3/6)b|_u\) globally, contrary
to the nonzero projected advance of \(b|_u= (Qb)|_u\).
The finite proof covers also the other node-local
case, with the second duplicate at a different raw
clock.

## 6. Exact replay and finite-to-real audit

```sh
bash replay.sh
lean -j1 M5OffGridSingleton.lean
sha256sum -c SHA256SUMS
```

The exact certificate uses primes 202751 and
202987. At each place the fixed integral \(D\)
splits into six distinct nonzero roots, none 1;
all 720 permutations are checked. Each possible
real root tuple specializes to one such permutation:
work in the splitting field and choose a prime over
\(p\) after adjoining the roots to \(\mathbb Z_{(p)}\)
(the leading coefficient 429 is a unit). Simplicity
of the six split roots makes their images distinct.
All denominators used in the primitive, interpolation,
and divided difference are units; the selected
14-by-14 matrix determinant is checked to be a unit
at each tuple before specializing its rational affine
solution. The head determinants and the two fixed
degree (4,5) Sylvester determinants are checked
nonzero after this specialization, so are nonzero
in the real splitting field. In particular the
unrestricted real parameter \(t\) is **not**
reduced at a prime. Exact integer Bareiss on
chosen residue representatives, modular Gaussian
arithmetic, and optional FLINT agree. The stdlib
replay also checks all lower-degree input/primitive
degrees and the four head-geometric guards by direct
affine formulas. The stock Lean source checks
the divided-difference identity, affine incompatibility,
and auxiliary raw/scalar cleared identities; it does
not claim a native proof of the full tableau chronology
or of this finite determinant certificate.
