# A graded product test for explicit orders eight through ten

The idea is to use a small family of stage vectors closed under the
two **linear** operations. If one product of two such vectors adds no
new direction at the relevant grades, there is no need to test products
recursively. This gives the following sufficient sets of literal tree
equations, not minimality claims.

| Order | Linear words | Further equations | Total / full | Stage floor | Coefficients for the floor |
|---:|---:|---:|---:|---:|:---|
| 8 | 128 | 11 | 139 / 200 | 11 | nonzero commutative unital ring |
| 9 | 256 | 71 | 327 / 486 | 13 | ordered field |
| 10 | 512 | 63 | 575 / 1,205 | 14 | nonzero commutative unital ring |
| 10 | 512 | 63 + 122 + 5 | 702 / 1,205 | 15 | ordered field |

For the rows with 139, 327 and 702 tests we prove, **over any field
with $p!\ne0$**, that at widths at most 10, 12 and 14 respectively
the tests imply full order $p$. Apply the existing
[order-eight](../lean/RKCert/ReviewedNative/ERK8UniversalStageFloor.lean),
[order-nine](../lean/RKCert/ReviewedNative/OrderNineExplicitThirteen.lean)
and [order-ten](erk10-real-minimum-dispatch/README.md) exclusions.
The 575-test result is the [one-fork bound](ERK-ONE-QUADRATIC-SEED-BOUND.md).
For the ring exclusions the tall word forces $p!$ to be a unit; pass
to a maximal residue field, retaining all the cleared tests. This does
not assert the order-ten floor of 15 over arbitrary rings. The test
reductions here are written proofs, not Lean certificates.

## The test lists

Write $b$ as a row, $c=A\mathbf1$, $C=\operatorname{diag}(c)$,
$U=Ac$, $T=AU$. Products of columns are entrywise. The grade is tree
size minus one. Words start with $\mathbf1$ in grade zero; $A,C$
each add one grade. A left word acts on the indicated column before
applying $b$ and includes the empty word $I$ unless stated otherwise.
Test each tree at its own exact weight. At every order take all words
through grade $p-1$.

* **Order eight.** On $U^2$ use $I,C,C^2,C^3,CA,CAC,CA^2$;
  on $UT$ use $I,CA$; on $T^2$ use $I,C$.
* **Order nine.** Set $G=\{c^4,C^2U,CT\}$ and $H=CG\cup AG$,
  with setwise matrix action. On $U^2,UT,T^2$ use all left words
  of lengths at most $4,3,2$, respectively. On $U\odot AG$ use
  lengths at most one; on $T\odot AG$ and $U\odot AH$ use only
  $I$. This gives $31+15+7+9+3+6=71$ tests.
* **Order ten.** On $U^2$ take all 63 left words through length five.
  For the stronger conclusion also take all products of two members
  of **one and the same** list below, repetitions allowed:
  $$
  \begin{aligned}
    G_3&=\{U,T,Ac^2\},\\
    G_4&=\{U,T,Ac^3,A(CU),AT\},\\
    G_5&=\{U,T,Ac^4,A(C^2U),A(CT)\}.
  \end{aligned}
  $$
  Keep the empty left word and every left word with $C$ **nearest to the output row**
  within total grade nine. Omit the already tested product $U^2$ and
  count common tests once. The three lists then contribute 56, 72
  and 42 tests, with 24 shared by all three, so $56+72+42-2(24)=122$.
  Finally take
  $$
                  I,\quad C^3,\quad CA,\quad CAC,\quad CA^2
                  \qquad\text{on } U^3 .
  $$
  These are the only five cubic tests. No quartic test is required.

## Product closure without assuming high-grade separation

Let the **base** contain the words; at order ten add all $A,C$-extensions
of $U^2$. A stage profile is a pair of a column and its scalar model:
start with $(\mathbf1,1)$, advance by $(A,J)$ and $(C,X\cdot)$
with $J$ integration from zero, and multiply both components on joining
roots. Thus $U^2$ has model $X^4/4$. Write $V_j$ for the numerical
base span through grade $j$, $D_j$ for the vectors paired with zero
there, and $E_j$ for the numerical span allowing also one product of
two base profiles and subsequent $A,C$-extensions. Exactness means
$b u=\int_0^1 P$ for each tested pair $(u,P)$.

Suppose all these one-product profiles are exact through grade $p-1$,
and $V_j=E_j$ for $j\le p-3$. Then full order follows. Indeed,
models in grade $j$ can be identified modulo
$$
 N_j=\{P:\deg P\le j,\ \int_0^1 X^iP=0\ (0\le i\le p-1-j)\}.
$$
Multiplying by a polynomial of degree $l$ sends $N_j$ into $N_{j+l}$;
$J$ sends $N_j$ into $N_{j+1}$ by integration by parts. If a numerical
column has two lifts in the tested span through grade $j$, their
models differ by $N_j$ by the available clock extensions. Thus a
one-product profile through grade $p-3$ can be replaced by a base
combination of no higher grade, modulo precisely the harmless error.
Induct on tree size: unary roots and extra leaves are the linear
advances, and a genuine join can be split into factors each of grade
at least two, hence at most $p-3$. Reduce both factors, join once,
and reduce again whenever the result must enter another join.

## The rank facts

Use two reverse defects:
$$
 f\coloneqq bA-b(I-C),\qquad h\coloneqq 2b(I-C)A-b(I-C)^2.
 \tag{1}
$$
Use $S_0=K f$, $S_{j+1}=S_j+S_j A+S_j C+K h$. The
[paid rank count](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#the-reverse-rows-and-the-five-stage-impossibility-needed-below)
gives $S_n V_j=0$ when $j+n+2\le p$, and $\dim S_n\ge n+[f\ne0]$
in this range. It applies to $E_j$ too once the one-product tests
are established. At order nine if $f=0$ the last active coordinate
has clock one; its axis is killed by $S_3$ and outside $V_4$ by
the endpoint Gram. With $q=\lfloor p/2\rfloor$, anchored separation
gives $\dim V_q=q+1+\dim D_q$ and strict defect growth from grade
one to $q$. The order-ten base also has $\dim D_5\ge5$ by the
[one-fork argument](ERK-ONE-QUADRATIC-SEED-BOUND.md).
Combining the counts forces equality at each proposed width cap,
so the final weight is nonzero by truncation. The exact ranks are
$$
\begin{array}{c|c|c|c}
 p&s&\dim V_q&\text{additional facts}\\\hline
 8&10&8&f=0,\ \dim D_3=2,\ \dim D_4=3\\
 9&12&8&\dim D_3=2,\ \dim D_4=3\\
 10&14&11&f=0,\ \dim D_5=5.
\end{array}
$$
At each even order, $bA=b(I-C)$. Therefore a tested product needs only
the empty and $C$-initial left words: $bAW=bW-bCW$ and the exact
models obey the same integration identity.

Two elementary observations apply in either orientation. For a
strictly triangular matrix $B$, diagonal $Z$ and seed $g$, write
$u=BZg\ne0$, $a=u-Z^2g/2$ and $e=Bu-Z^3g/6$.
Then $a,Za,e$ span at least two dimensions. Read coordinates in
the order making $B$ strictly lower. At the first nonzero $Zg$,
the clock is $\lambda\ne0$ and $a\ne0$. Rank one would force
$Za=\lambda a$ and $e=(\lambda/3)a$. At the first nonzero $u$,
$Bu$ is still zero. If the clock there is $\lambda$, the second
identity forces $u$ zero there; otherwise $a=e=0$ does so.

**The same seven probes at both even orders.** Assume $bA=b(I-C)$.
If $V_{p-4}$ has
codimension two, then
$$
  bWz=0\quad(W=I,C,C^2,C^3,CA,CAC,CA^2)
              \quad\Longrightarrow\quad z\in V_{p-4}.
$$
Indeed the preceding observation with
$(B,Z,g)=(A^{\mathsf T},(I-C),b^{\mathsf T})$ and
$b(I-C)A\mathbf1=1/6$ shows that $h,hC,k$, where $k=b(I-C)A^2-b(I-C)^3/6$,
span at least two dimensions. They annihilate $V_{p-4}$ by the
word integrals, so they span its annihilator. The seven probes with
$bA=b(I-C)$ give $hz=hCz=0$, then $bA^2z=b(I-C)A z=0$ and $kz=0$.
For $d=U-c^2/2$ we apply this to $z=d^2$ at order eight and $z=d^3$ at order ten.

**Clock step.** In either orientation let $D_j$ denote the defects
for data $(B,Z,g)$, with clock polynomials $P(Z)g$ separated from
the defects. If $\dim D_{k+1}-\dim D_k=1$ for $k\ge3$, neither
$D_k$ nor $D_{k+1}$ is $Z$-invariant. It suffices to have separation
through $k+1$, $BD_k\subseteq D_{k+1}$ and the primitive errors of
cubics in $D_{k+1}$.

Indeed, suppose $D_j$ invariant, $j=k$ or $k+1$. Its annihilating
rows split by clock. Call $x$ represented if on that fiber some
annihilating row $\lambda_x$ has $\lambda_x g=1$; choose one with
earliest possible last index. There are at least $j+1$ such clocks,
else a nonzero polynomial of degree at most $j$ vanishing there would
evaluate into $D_j$. Take the first two nonzero represented clocks
$u,v$ by last index and take $z$ spanning $D_{k+1}$ modulo $D_k$.
Write $\sigma_x=\lambda_x z$ for $j=k$ and $\sigma_x=\lambda_x Bz$
for $j=k+1$. The row $(\sigma_u\lambda_v-\sigma_v\lambda_u)B$
kills $D_j$; on cubics times $g$ it gives the same cross-combination
of primitives at $v,u$, because the primitive error cancels. Its
support ends before the last index at $v$, so the only possible
clock contributions are $0,u$. Testing $(X^2(X-u)^2)'$ forces
$\sigma_u v^2(v-u)^2=0$. But then $\lambda_u B$ kills $D_j$ and
sees only clock zero, contrary to $\lambda_u BZg=u^2/2$.

In particular, writing $d=U-c^2/2$ and $w=T-c^3/6$, whenever
$\dim D_3=2$ the first observation with $(A,C,\mathbf1)$ gives
$D_3=\langle d,Cd,w\rangle$. At orders eight and nine the clock
step also gives $D_4=D_3+CD_3$.

## Order eight

Here $S_2=\operatorname{Ann}V_4$ has dimension two, $h\ne0$,
$e_s\in V_4$ since $c_s=1$, and $V_5\subseteq\ker h$.
Subtracting word terms in the seven $U^2$ tests gives exactly
the seven zero probes on $d^2$. Hence $d^2\in V_4$ by codimension two,
and the zero first coordinate and four clock moments give $d^2\in D_4$. Similarly the $UT$
tests give $b(dw)=bCA(dw)=0$. In fact $bC^i(dw)=0$ for $i=0,1,2$:
either $Cd$ is proportional to $d$, or $w\in\langle d,Cd\rangle$.
This gives $h(dw)=0$. Finally $bw^2=bCw^2=0$ by the $T^2$ tests.

Thus $b\operatorname{diag}(d)$ and $b\operatorname{diag}(w)$ kill
$V_4$ using $D_4=D_3+CD_3$. Since $e_s\in V_4$, all of $D_4$
vanishes at $s$. If $z\in D_4$ and $Cz=P(c)+v\in V_4$,
$\deg P\le4$, $v\in D_4$, then $P(0)=P(1)=0$ and its first three
moments vanish. The $X(1-X)$ Beta matrix of size three forces $P=0$.
Hence $CD_4\not\subseteq V_4$ by the clock step, and
$V_5=V_4+CD_4=\ker h$. The same paid products now give
$b\operatorname{diag}(d)V_5=0$.

This proves all one-product tests. Subtract the clock parts of the
two factors; only products of defects remain. Through grades four
each they are clock shifts of $d^2,dw,w^2$, already paid with every
affordable left word. The only larger pair is $(2,5)$, just settled.
Hence $E_5\subseteq\ker h=V_5$ and $E_4=V_4$ by $d^2\in D_4$.
Product closure applies.

## Order nine

Here $V_4=V_3+\langle G\rangle$ by the clock step, so
$V_5=V_4+\langle H\rangle$ and $V_6=V_5+\langle CH,AH\rangle$.
As above the products of grades at most four each reduce to shifts
of $d^2,dw,w^2$. At grades $(2,5),(3,5),(2,6)$ the clock advances
move to the outside. The only extra primitive inputs are precisely
$AG,AH$ in the list. Numerical membership suffices for these higher
factors since the other factor can be taken to have zero model.
This proves all one-product tests. The grade-four rank count
therefore applies to $E_4$ too, giving $E_4=V_4$ and $d^2\in D_4$.

The following extra argument handles the odd endpoint. Every full
tree through grade six has a one-product representation: the two
factors of any genuine join then have grades at most four.
At grade five the only new zero-profile terms beyond words are
$d\odot D_3$, so $E_5=V_5+\langle d\odot D_3\rangle$.
At grade six this gives
$E_6=V_6+\langle d\odot D_4,D_3\odot D_3,A(d\odot D_3)\rangle$
with zero-model lifts for the extra terms: $C(d\odot D_3)$ is
already in $d\odot D_4$. At grade seven the only further product is
$d$ times a grade-five defect; reduce $d^2$ again. At grade eight the only outstanding
scalar conditions from $(3,5)$ or $(2,6)$ are
$$
 b(d\odot u\odot v)\quad(u,v\in D_3),\qquad
 b\bigl(d\odot A(d\odot u)\bigr)\quad(u\in D_3).
$$
Indeed a clock advance of $d\odot u$ or a product $d\odot D_4$
multiplied by $d$ reduces by $d^2\in D_4$. This covers $d^3$ and
$d^4$ as well, by replacing each $d^2$ with a grade-four word lift.
If $E_5=V_5$, both scalar conditions vanish by the one-product tests:
$b\operatorname{diag}(v)$ kills $V_5$ and
$b\operatorname{diag}(d)$ kills $V_6$.

Otherwise $\dim V_5\ge9$ by strict defect growth and separation
of degree four at grade five (first coordinate and $bC^i$, $0\le i\le3$). The flag $S_2$ annihilates $E_5$
and has dimension at least $2+[f\ne0]$. Thus $f=0$, $\dim V_5=9$,
$\dim E_5=10$, and $E_5=S_2^\perp$ contains $e_s$. This axis
is outside $V_5$: otherwise $V_5=V_4+K e_s$ would be $A,C$-invariant,
contrary to strict reverse growth (its annihilator contains $h$,
hence all $S_n$). Thus $E_5=V_5+K e_s$.
Now $b\operatorname{diag}(d)$ kills $E_5$ by $d^2\in D_4$ and
one-product testing, in particular $d_s=0$. The space $V_6+K e_s$
contains $E_5$ strictly, since equality would make $E_5$ invariant
by $Ae_s=0$, $Ce_s=e_s$. As $S_1$ annihilates $E_6$ and is nonzero,
$E_6=V_6+K e_s$. Consequently $b\operatorname{diag}(d)$ kills
$E_6$, settling both remaining scalar conditions.

## Order ten

First we show $V_6=V_5+CV_5$ and $V_7=V_6+CV_6$.
Use reverse word pairs with data $(A^{\mathsf T},(I-C),b^{\mathsf T})$,
and write $D_i^-$ for their defects. The
[paired integral](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations)
holds also with the extra forward generator, as the adjoints only
apply $A,C$. Thus $D_i^-$ kills $V_{9-i}$. Reverse clock polynomials
are separated through grade four by the Hilbert matrix of size five,
testing against forward clock powers. The reverse ranks at grades
$2,3,4$ are $1,2,3$: $D_2^-$ contains $h^{\mathsf T}\ne0$,
$D_4^-$ has dimension at most three, and a plateau would imply
invariance and inclusion of $S_4^{\mathsf T}$ of dimension at least
four. The clock step excludes invariance at grades three and four.
Since $V_5=(D_4^-)^\perp$, its clock advance adds at least one
dimension, and the rank cap from $D_3^-$ is twelve. Thus
$V_6=V_5+CV_5=(D_3^-)^\perp$; the same argument gives
$V_7=V_6+CV_6=(D_2^-)^\perp$ of dimension thirteen.

As an intermediate step, enlarge $G_4$ to $G_4^+=G_4\cup\{U^2\}$, with the
same product rule. We will deduce the twenty additional scalar conditions
from the stated tests below. On the forward side, strict growth and
$\dim D_5=5$ leave exactly three alternatives. In each, all base pairs through grade five are
spanned, preserving grades, by clock shifts of $\mathbf1$ and of
the indicated list:
* $(\dim D_3,\dim D_4)=(3,4)$: use $G_3$. It gives all words
  through grade three, and the clock step gives
  $D_4=D_3+CD_3$, $D_5=D_4+CD_4$.
* $(2,4)$: use $G_4^+$. Through grade three use $U,T$ and clocks.
  At grade four add the primitive images of $c^3,CU,T$ and the
  fork $U^2$. At grade five $D_5=D_4+CD_4$ by the clock step.
* $(2,3)$: use $G_5$. Here $D_4=D_3+CD_3$.
  At grade five only the primitive images of $c^4,C^2U,CT$ need
  adding: the grade-four fork already has a word representation.

Hence every product of two base pairs of grades at most five, with
all affordable extensions, is exact by the list tests. If one factor
has grade six or seven, replace it numerically by shifts from grade
five using the reverse rank calculation. Its model changes only by
$N_j$ since all lifts are base combinations. Move the extra clock
powers outside the product. This proves all one-product tests through
grade nine; a factor of grade at most one only applies clock shifts.
The same reverse annihilators now bound $E_5,E_6,E_7$ by $11,12,13$,
respectively. Thus $E_j=V_j$ through grade seven, since through grade
four the only nonword is the base fork. Product closure proves the claim.

### Discharging the temporary scalar conditions

To recover the twenty additional scalar conditions, let $W_j$ be the span
of words alone through grade $j$.
Only $(\dim D_3,\dim D_4)=(2,4)$ needs attention. If $d^2\in W_4$,
its word representation has zero model by separation, so the
preceding argument works with $G_4$. Otherwise
the word defect dimension at grade four is exactly three by strict
growth. The clock step makes that space $D_3+CD_3$. As in the
$G_5$ argument, all word pairs through grade five
are therefore spanned by clock shifts of $\mathbf1$ and $G_5$ with
grades respected. Products of any two such word pairs have all
their affordable scalar conditions exact.

We claim
$$
                    V_5=W_5+\langle d^2,Cd^2\rangle .
$$
Indeed $\dim W_5\ge10$ by strict word growth, and $\dim V_5=11$.
If $\dim W_5=10$ and $d^2\in W_5$, the grade-five word defect space
has dimension four and is the grade-four word defect space plus
$K d^2$. The clock step makes this larger word defect space
noninvariant. Thus $Cd^2\notin W_5$, using separation at grade five.
This proves the claim in the only nonimmediate case. Hence
$$
 V_7=W_5+CW_5+C^2 W_5+\langle C^i d^2:0\le i\le3\rangle .
$$

Subtracting base terms in the five cubic tests gives the corresponding
zero scalar conditions of $d^3$. In particular $bd^3=bC^3d^3=0$. The row
$b\operatorname{diag}(d)$ kills $W_5+CW_5+C^2W_5$ by the two-word
products. Therefore $bCd^3=bC^2d^3=0$ too: if $d^2\in W_5$ this is
direct, and otherwise $Cd^2\in V_5=W_5+K d^2$, so apply this relation
twice. It follows that $b\operatorname{diag}(d)\in K h$.

We now have the same seven probes on $d^3$ as at order eight:
four clock moments and $CA,CAC,CA^2$. Since $V_6$ has codimension
two, $d^3\in V_6$ and $Cd^3\in V_7$.

For $u\in D_3$ the tested two-word products give $du\in V_5$ and
$d\odot W_5\subseteq V_7$ by $D_4^-$ and $D_2^-$ annihilation,
respectively. Thus $d^2u\in d\odot W_5+\langle d^3,Cd^3\rangle
\subseteq V_7$. Its first three clock moments vanish since
$C^i du\in V_7$ for $0\le i\le2$ and
$b\operatorname{diag}(d)\in K h$. The two clock moments of $d^4$
vanish for the same reason, using $d^3,Cd^3\in V_7$.

All affordable left words on $d^3$ and $d^2 u$ now vanish:
a reverse word of grade $i$ differs from a reverse clock polynomial
by a member of $D_i^-$, which kills $V_{9-i}$. To see explicitly
that this recovers the temporary scalar conditions, write
$U^2=d^2+r$ with $r=C^2U-c^4/4\in W_4$. Against any word through
grade four, only $d^2$ times a word defect remains after subtracting
clock and two-word terms, hence $d^2u$ or $Cd^2u$ for $u\in D_3$
and their linear combinations. Against $U^2$ itself, the term
$2d^2r$ is covered in the same way, leaving just $d^4$ and $Cd^4$.

The [enumerator](erk-word-forks-count.py) checks the number of distinct
literal trees in each list. It does not prove the rank arguments.
