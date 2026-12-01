# Sharing two actual old observations with scalar receivers: exact real 20-stage order ten

This is a different physical allocation from the
[shared rough midpoint](../erk12-f9-shared-old-midpoint).
Use the existing truly dense-five nine-row \(F_9\), just
**four** signed old pairs, and eight distinct scalar
receivers. A scalar row \(A\) at reverse clock \(p\)
is itself the actual truthful old fifth row. A separate
paid scalar row \(B\) at reverse clock \(1\) is the
actual old sixth decoder observation and is genuinely
rough. Only the reverse-zero scalar endpoint folds
into the forward tableau. The other endpoint has a
nonzero incoming primal row and is retained. The checked
literal count is \(9+8+8-4-1=20\).
This is ordinary order **exactly ten**, not an
improvement of the unrestricted real order-twelve
stage interval. The broader guarded order-twelve
obstruction is [separate](../erk12-f9-shared-endpoint-high-veto).

## The true scalar mesh and actual old observations

Use these eight scalar abscissae in reverse coordinate:
\[
 0,\ (1-t)/2,\ 1/4,\ (1-s)/2,\ (1+s)/2,\ 3/4,\ (1+t)/2,\ 1,
 \qquad
 s^2=(225-2\sqrt{11559})/627,\quad
 t^2=(225+2\sqrt{11559})/627.
\]
Both outer square roots are positive. Exactly
\(0<s<1/2<t<1\). The eight cardinal masses are
strictly positive and the 12 original moments
through degree eleven are verified in the degree-eight
real field. For example the two nonrational pairs
have masses
\(240061/1708210\ \pm\
216369\sqrt{11559}/2632693252\), both positive
by \(\sqrt{11559}<108\). Individual signed old
pair weights are of course not all positive.

Let \((a,b,p)=((1-t)/2,1/4,(1+s)/2)\).
Use the strictly causal six-row function from the
[published order-twelve witness](../erk12-twenty-one-real),
scaled from old horizon one to \(p\), with
distinct first-four clocks \(0,a,b,p\), actual
ordinary-four output as row five at \(p\), and
actual last mixed row at reverse \(1\).
The first four rows are the signed pairs;
row five is the scalar \(A\), row six the scalar
\(B\). Their true basis \(1,c,c^2,c^3,d,Cd\),
\(d=Lc-c^2/2\), is full, and the first four
dual coordinates are the genuine cubic \(D_R\).
All old words through length three are checked.
The original \(A\) datum is true through length
four and its actual incoming row is \(I_pD_R\),
where \(I_yf=\int_0^y f\). In contrast \(B\) has
literal nonzero \(d_B\). Its actual reconstruction
column is a nonzero multiple of \(Y(Y-p)(Y-p/2)\);
its integrated value is a nonzero multiple of
\(y^2(y-p)^2/4\). Thus \(B\) really transmits to
all five following nonendpoint scalar rows. It is
not an extra signed donor, a silent scalar copy,
or a formal coordinate assumed without a physical row.

## Actual signed transpose and folds

Use old positive/negative identical incoming rows
supported wholly on the chronological positive old
block, with weights \(1,-1\). The scalar order is
\(A,B,a,b,(1-s)/2,3/4,(1+t)/2,0\). After their
fixed rows \(A,B\), each scalar row uses \(I_yD_R\)
on the six actual old and shared scalar coordinates.
For **each** coefficient \(v\) at a scalar column
with an old match, add \(v/\lambda\) on the old
positive and \(-v/\lambda\) on its negative copy,
where \(\lambda\) is its scalar mass. In particular
the shared \(A\) coefficient is compensated even
though it is a base reconstruction tap, not an
additional innovation. The equal actual reverse
profiles of the signed pair make this addition
identically invisible there. The normalized
negative-old outgoing column becomes exactly the
matched scalar outgoing column.

Now transpose in the signed weights, reverse the
row order, and attach the actual forward primitive
difference \((I-TE)D_F\), where \(T\) is the
signed transpose. Equal normalized columns with
equal clocks give identical primal rows at each
of the four prescribed old fusions. The scalar
reverse-zero column has no outgoing entry and
its primal attachment is exactly \(I_1D_F\),
the literal endpoint row of \(F_9\). This is the
fifth exact row fusion. At reverse-one, the nonzero
outgoing \(B\) profile makes the primal-zero row
different from the original forward origin.
The checker adds physical columns and weights across
all five equalities, verifies the actual strict rows
and their pairwise inequality, and finds both shared
receivers retained with actual distinct live weights.

## Genuine rooted checks

On the whole original reverse matrix both old
copies are identical on actual words; the local
six-coordinate data exactly match the canonical
old data despite the fold correction. Each
nonendpoint scalar word is truthful through length
four. The special value at reverse \(1\) is not
asserted truthful: at primal zero, every forward
source and its primitive vanish there, so the
forward Fubini term at that site is zero even
with its actual rough word. At the other endpoint
the original scalar row is zero in reverse.
For total grade through ten, the largest reverse
context length used by a true forward source of
size at least six is three. Thus every live
word and its next primitive are truthful. Old
twins cancel in signed pairing, and the scalar
quadrature gives the exact Fubini equality.

Independently of that explanation the literal
tableau's leaf-graft recursion tests all **1,205**
original rooted conditions through size ten, in
exact field arithmetic. Its first failing
size-eleven tree is
~~~text
[[][][][][[][][][][]]]
~~~
and its normalized error is exactly nonzero
(numerically about \(0.00027002560421672\)).
The verifier also tests the independent true
first- and second-live primitive values of the
original \(Y^4\) and \(Y^2(LY-Y^2/2)\) fourth
inputs. These are exact ingress/rank facts, not
an assertion that the later adjoints are paid.

## Replay

Use Python 3 and SymPy. Set RK_RESEARCH_DIR to the
canonical research directory when replaying
from an isolated scratch copy; the two reused
source files are checksum-pinned.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B core.py | cmp - core.log
SYMPY_GROUND_TYPES=flint python3 -B physical.py | cmp - physical.log
sha256sum -c MANIFEST.sha256
~~~
