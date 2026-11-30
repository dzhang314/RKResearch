# Original real DIRK14 width 19: dispatcher for the four full-\(E_{11}\) gains

**Result and scope.** This is an original-tableau source map
and rank binding, **not** a complete width-19 exclusion.
The
[non-full exclusion](../dirk14-width-nineteen-nonfull-closure/README.md)
and the
[full-\(E_{11}\) original ingress](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md)
leave exactly the four necessary double-gain alternatives
listed below. This note derives the common chart interfaces
from the original real ordinary width-19 order-14 tableau,
then identifies exactly which established narrower packets
can be applied. The real interval remains **19–21**.

## 1. Origin and terminal marks, and all exact integer possibilities

The original tableau has \(C(2)\), \(c_1=a_{11}=0\)
(the whole first row is zero by triangularity), original
\(b_s\ne0\), original \(D_1=D_2=0\), \(c_s=1,\ Ae_s=0\),
and actual \(e_s\in E_7\). In particular
\[
 f_3=1,\quad f_6=5,\quad f_7=6,\quad e_6=12,\quad e_7=14.
\]
All are already proved at the original tableau, with
no same-clock normalization or modification. The
physical \(F_6\) is terminal-zero by its genuine
\(6+7=13\) pairing with \(e_s\). Its true \(F_7=
F_6+C F_6\) is also terminal-zero: both spaces are
noninvariant by the outgoing and incoming original
Hermite tests at their unit ranks. The actual terminal
does not lie in \(E_6\): a representative
\(e_s=P(c)+f,\ f\in F_6,\ \deg P\le6\) would satisfy
\(P(0)=0\) and the six \(x(1-x)\) moment tests, by
pairing against \(b(1-c)P_5\). Then \(P=0\) and
\(b_s\ne0\) contradict the constant pure test.

In true reverse chronology put \(Y=1-C\), \(N=A^{\mathsf T}\)
with index reversal and \(v=b\) reversed. The reflected
first row and clock are zero, \(v_1=b_s\ne0\), and
\(N v=Yv,\ N(Yv)=Y^2v/2\) throughout.
The spaces \(M_j=\operatorname{Ann}E_{13-j}\)
are terminal-zero for \(j\le6\), and \(M_7^0\) denotes
the corresponding subspace of \(M_7\) vanishing at the
literal terminal. Its annihilator is \(E_6+\mathbb R e_s\),
so \(\dim M_7^0=6\) (the full \(M_7\) has dimension seven).
The genuine \(D_3\) is nonzero: at the first true
nonzero \(Y_i v_i\), the two alleged linear/quadratic
primitive identities would need diagonal \(Y_i/2\)
and \(Y_i/3\). There is such a physical row by the
true scalar moments.

Four strict ordinary gains from \(e_7=14\) to \(e_{11}=19\)
spend exactly one extra direction. The complete list is:

| Actual double step | \((e_7,e_8,e_9,e_{10},e_{11})\) | \((\dim M_3,\dim M_4,\dim M_5,\dim M_6,\dim M_7^0)\) |
| --- | --- | --- |
| \(M_6\), \(E_7\to E_8\) | \(14,16,17,18,19\) | \(1,2,3,5,6\) |
| \(M_5\), \(E_8\to E_9\) | \(14,15,17,18,19\) | \(1,2,4,5,6\) |
| \(M_4\), \(E_9\to E_{10}\) | \(14,15,16,18,19\) | \(1,3,4,5,6\) |
| \(M_3\), \(E_{10}\to E_{11}\) | \(14,15,16,17,19\) | \(2,3,4,5,6\) |

Here and below \(d=D_3\) is the actual cubic adjoint,
not the chosen reverse head \(q\) unless proved.

## 2. The shared actual strips, not just rank counts

Write \(U_f\) for the largest \(C\)-invariant subspace
of \(F_6\), and \(U_r\) for the largest \(Y\)-invariant
subspace of \(M_6\), dimensions \(z,k\). All are **actual**
subspaces (no collapse of repeated clocks). The real
symmetric one-exit compression gives the forward bands
\[
 \begin{split}
  F_6&=U_f\oplus wP_{4-z}(c),&
  F_7&=U_f\oplus wP_{5-z}(c),\\
  Z_8:=F_7+CF_7&=U_f\oplus wP_{6-z}(c),&
  F_j&\subset U_f+wP_{j-2-z}(c)\quad(j\le6).
 \end{split}
\]
The head \(w\) can be chosen Euclidean orthogonal to the
core on every numeric clock; there are at least
\(7-z\) effective head labels by noninvariance of \(F_7\).
The last caps compare \(C F_j\subset F_{j+1}\)
backwards at the actual labels.

On the signed side the corresponding original
[reverse one-escape proof](../dirk14-m4-cubic-hiding/README.md),
§1 before it identifies actual lower \(M_4,M_5\), applies
unchanged: the last dimensions are \(5,6\), both spaces
are terminal-zero, \(N,Y\) advance their true signed
grades, and scalar integration by parts gives the actual
primitive errors. For clarity, the two noninvariance
arguments use these same common inputs. A clock with
nonzero pooled ordinary weight detects \(v\) modulo
any invariant \(W\) killing the sum, on some physical
prefix of that clock block. There are at least three
distinct nonzero such labels by exact scalar moments.
Choose the first three detections and use polynomial
\(y(y-a)(y-b)(y-u)T\), \(\deg T\le2\), matching all
coordinates of its weighted prefix by one member of
\(W\). The local choice at each still undetected block
is a linear multiple of one matching vector. If
\(W=M_6\) were invariant, the three rank-independent
primitive values would fit in \(M_7^0/W\) of dimension
one. If \(W=M_7^0\) were invariant, impose at most one
linear constraint on \(T\) to put that matching
member in \(M_6\), then the same primitive values
would all vanish; the map on \(P_2\) is injective
because the primitive would have four double roots,
degree at most seven. These tests also give \(k\le3\)
and \(z\le3\). The true last escape is therefore
exactly by \(Y\), and the symmetric compression gives
\[
  M_6=U_r\oplus qP_{4-k}(Y),\qquad
  M_7^0=U_r\oplus qP_{5-k}(Y),\qquad
  M_j\subset U_r+qP_{j-2-k}(Y)\ (3\le j\le6).
\]
There are at least \(7-k\) distinct raw \(q\)-labels,
and \(q\) is orthogonal to \(U_r\) on each one.
Degrees below zero denote a zero polynomial band.
The earlier caps follow by testing multiplication
by \(Y\) and comparing polynomials of degree below
the number of effective labels; they do not assume
any true lower saturation.

In fact \(z\le2\) is shared by all four alternatives:
at \(z=3\), \(F_4\subset U_f,\ F_5\subset U_f+w\).
The \(f_4=3\) possibility is invariant and forces
\(f_5\ge5\) by outgoing rank two. Otherwise \(f_4=2\).
The two grade-five cases \(F_5=U_f\) or \(U_f+w\)
are then excluded by the
[projected forward five-debut theorem](../dirk14-m4-forward-core-at-most-two/README.md),
§§1–3. Those two proofs use only the stated grades
through seven, positivity of the ordinary integral,
and true causal projection with its signed scalar
functional; no \(E_8\) or \(E_9\) shape from the
\(M_4\) chart enters those sections. The \(M_5\)
[cubic paper](../dirk14-m5-corefree-cubic-hiding/README.md)
also makes this grade-transfer audit before its
specific reverse hypothesis. We do not use that
paper's later core-free cubic conclusion on
any non-core-free case.

The literal terminal determines
\[
    e_s=G(c)+u_s+wS(c),\quad G=xD,\quad D=L_7'/56,
                          \quad \deg S\le5-z.
\]
Indeed its profile \(G\in P_7\) has \(G(0)=0,G(1)=1\),
and the \(b(1-c)P_5\) tests give precisely the fixed Jacobi
polynomial for \(x(1-x)\) after dividing by \(x\).
In particular \((C-I)G(c)\in Z_8\).
Thus \(P_7(c)\oplus Z_8\subset E_8\) is a genuine
15-dimensional space: any scalar overlap is
anchored at both ends and killed by the true
\(P_5\) moment tests, giving the fixed positive
\(x(1-x)\) Gram. Also \(P_8(c)\) is already inside
this subspace by reduction modulo \((x-1)G\).

For \(M_3,M_4,M_5\) the actual \(e_8=15\) makes
\(E_8=P_7(c)\oplus Z_8\). In these three charts
\(k\le2\): for \(M_3,M_4\), \(k=3\) would give
\(M_4=U_r\) invariant before a single gain, impossible
by the outgoing two-detector test. For \(M_5\) use the
separate [paid reverse three-core exclusion](../dirk14-m5-reverse-three-core-exclusion/README.md),
whose weighted grade-five bank precisely uses
\(M_5=U_r+q\) in this case, not \(U_r\) alone.
In these three charts \(\dim M_5=4\) now fills its
cap. The actual **numerical** clock-closure ladder is
\[
 \begin{split}
 B_j&=\sum_{i=0}^{j-8} C^i E_8
       =P_7(c)\oplus U_f\oplus wP_{j-2-z}(c),\\
 \operatorname{Ann}B_j&=U_r\oplus qP_{11-k-j}(c),
                                     \quad 8\le j\le12-k .
 \end{split}
\]
To see the dual equality, each successive inverse shift
intersects the previous head cap and reduces its degree
by one by comparing on the at least \(7-k\) labels;
the invariant core survives. For the primal equality,
reduce the new scalar clock product modulo the literal
\((x-1)G\) via its head/core expression, so only a
single next head power can enter. Dimensions obtained
from the annihilators force each sum direct.
In particular \(B_{12-k}=\operatorname{Ann}U_r\).
Its lower clock-generated head vectors have the actual
pure grades indicated by multiplying \(Z_8\); **no**
equality \(E_j=B_j\) at a double step or beyond is
claimed without the matching annihilator and grade.
These are exactly the low chart interfaces required
by the cited \(M_4,M_5\) analyses, now bound to the
original tableau when that gain occurs.

## 3. Disjoint disposition of the four original branches

### \(M_6\): common lower caps only

Here actual \(e_8=16\), so \(E_8\) has one direction
outside the 15-dimensional terminal strip just proved.
It can be represented by a genuine \(F_8\) vector,
because \(E_8=P_8(c)+F_8\) and \(P_8(c)\) is already
in the known strip. There is no proof that this
extra direction is terminal-zero. Likewise \(M_5\)
has dimension three, not the four of the \(M_4/M_5\)
transfer. Neither their \(E_8\) identification nor their
numerical \(B_j\) dimensions can be imported.

There is a short intrinsic split. \(M_4\) is not
invariant by the grade-four outgoing two-detector
test at its unit step, so \(M_5=M_4+Y M_4\).
If \(k=3\), the lower cap places \(M_4\subset U_r\),
hence \(M_5=U_r\) by equality of dimensions. Conversely
an invariant \(M_5\) would lie in \(U_r\) and force
\(k=3\). Thus \(k=3\) is exactly the invariant \(M_5\)
case. The separate \(M_5\)-double theorem which assumes
\(M_5=U_r+\mathbb Rq\) cannot be used to exclude it.
For \(d=D_3\), two distinct \(d\)-labels would make
\(M_4=dP_1\) invariant; this is impossible. Three labels
give \(M_5=dP_2=U_r\) and \(k=3\). Four or more
give \(M_5=dP_2\) noninvariant and \(k\le2\).
A node-local \(d\) remains a separate case.
For \(k=0\), specifically \(d=qL\) with a nonzero
affine factor, \(M_4=dP_1,\ M_5=dP_2\);
it is not the \(M_5\)-double chart with \(M_5=qP_3\).
**No whole \(M_6\) subcase beyond these intrinsic
rank/label exits is credited here.**

### \(M_5\): existing small cells now have an original binding

The true \(M_5=U_r+qP_{3-k}\), exact \(E_8\) strip
and the terminal/clock closure above are the
hypotheses of the
[corrected M5 release ledger](../dirk14-m5-release-ledger-08cddaba/README.md)
and [two-reverse/one-forward completion](../dirk14-m5-two-reverse-one-forward-complete/README.md).
They really apply when the original surplus is at
\(E_8\to E_9\); the earlier conditional endpoint
and strip premises need no additional hypotheses.
These sources account for the verified exits:
* \(k=0\) by the
  [core-free derivative and pole completion](../dirk14-m5-corefree-complete/README.md).
* \((k,z)=(1,0),(2,0)\) by the support inequality
  at zero pools and the actual ten-/nine-head
  class exits at nonzero pools.
* \((1,2)\) by the **corrected** invariant/escaping
  and saturated/unsaturated routes in the ledger,
  including for the unsaturated invisible case the
  [two four-label placements](../dirk14-m5-unsaturated-four-label-exclusion/README.md)
  and [zero-dirty placement](../dirk14-m5-unsaturated-no-head-through-sixth-exclusion/README.md).
  The old bad forward grade-eight primitive is
  historical, not an exclusion to invoke.
* \((2,1)\) by the input-pinned full conditional
  completion, including the actual-overlap route
  (not by the older incomplete disjoint-only table).

The \((1,1)\) zero-pool case is excluded by the
common support inequality, and nonlocal \(h\) by
the [nonlocal proof's §1](../dirk14-m5-two-reverse-one-forward-nonlocal-cubic/README.md),
where at least nine heads suffice. For the
surviving local \(h\), the
[one-axis nonidentity chronology](../dirk14-m5-one-one-local-nonidentity-chronology/README.md)
credits the actual identities/overlap/ordinary mismatch
exits, leaving only the nine-head physically disjoint
case with \(bw\in U_r\), nonzero terminal remainder
and exactly one doubled physical class.
The **\((2,2)\)** cell still remains, with its
zero- and nonzero-pooled alternatives distinct.
This summary imports the precise scoped proofs;
it does not claim a new proof of their finite
or chronological subcases.

### \(M_4\): only the nonzero-pool rank-three-fifth low heads remain

The marked rank caps give actual \(M_4=U_r+qP_{2-k}\),
\(M_5=U_r+qP_{3-k}\), and the exact \(E_8\) shape,
so [cubic hiding](../dirk14-m4-cubic-hiding/README.md)
and [fourth-rank two](../dirk14-m4-forces-quartic-rank-two/README.md)
enter at the original tableau; \(1\le z\le2,\ f_4=2\).
The [end of the invariant fifth-four chronology](../dirk14-m4-all-active-seventh-exclusion/README.md)
with its dormant/repeat/visible-marker dependencies
closes \(f_5=4\). For \(f_5=3\), the
[core-free completion](../dirk14-m4-rank-three-corefree-active-pole-exclusion/README.md)
and [zero-pool fifth gate](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md)
remove \(k=0\) and all-zero \(q\) pools. Thus
\(k\in\{1,2\}\), \(f_5=3\), some numerically
pooled \(q\ne0\).
For \(z=1\), [high-head exit](../dirk14-m4-rank-three-one-core-high-head-exclusion/README.md)
and [low-head structure](../dirk14-m4-rank-three-one-core-low-head-residual/README.md)
leave exactly \(10-k\) head labels and a nonzero
terminal remainder. For \(z=2\), [high/identity exit](../dirk14-m4-rank-three-two-core-high-head-exclusion/README.md)
and [low-head structure](../dirk14-m4-rank-three-two-core-low-head-residual/README.md)
leave exactly \(9-k\) and the corresponding nonzero
remainder. The signed physical-duplicate subcases
are real residuals; these two low-head packets
do not exclude them.

### \(M_3\): only one early affine reverse axis remains

Here \(M_3\) fills its legitimate cap, unlike \(M_4\)
or \(M_5\). The separate
[core-free proof](../dirk14-m3-corefree-exclusion/README.md)
uses this fact to get \(q\) in the true \(M_3\), hide
the cubic by a fixed clean-cardinal count, and apply
the paid forward closure at the genuine numerical
\(B_{12}\). The separate
[causal repair](../dirk14-m3-reverse-core-repair/README.md)
excludes \(k=2\); \(k=3\) was out by the common ranks.
For \(k=1\), let \(H=\pi N u_0\) for the original
single supported-clock axis \(u_0\) and its genuine
earliest-pivot quotient \(\pi\). A constant projected
head part, including zero, is excluded, and the full
three-value repair excludes a late affine head.
Precisely, the remaining \(H=W L(Y')\) has a
genuine affine slope and its first nonzero physical
retained row lies between the first retained proper
weighted clock inclusive and the second strictly,
with the removed pivot weighted and at a different
proper clock. The further invisible-cubic requirement
is in §3 of that packet. This is **not** a whole
\(M_3\) exclusion.

## 4. Reproducible boundaries

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 FullElevenDispatch.lean
sha256sum -c SHA256SUMS
~~~

The independent integer replay and stock Lean module
check the exact four-rank census, true band capacities
and the three numerical closure dimensions from the
ranks and guards in the text. The direct manifest
inventory identifies the scoped proof endpoints and
held historical ledger; it does not replace the
transitive proof dependencies of the prior packets.
Validate those own replays before integrating a
closed subcell. These are not a kernel proof of
the complete original tableau argument or a
new unrestricted theorem on stage numbers.
