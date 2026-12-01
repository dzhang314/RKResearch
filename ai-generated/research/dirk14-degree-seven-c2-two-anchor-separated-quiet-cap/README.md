# No further distinct quiet clock after two cubic anchors and three separated marks

**Scope.** Consider a real lower-triangular old bank with $A\mathbf1=c$,
$Ac=c^2/2$, and first seven physical clocks $(0,a,b,r,z,v,1)$,
pairwise distinct in this chronological order. The true cubic discrepancy
$h=Ac^2-c^3/3$ is supported in this prefix on $a,b$, with both heights
nonzero. Set $f=Ah-hS(c)$, where $S$ interpolates $(Ah)/h$ affinely
at the two anchors. The mark $f$ is live at $r,z,v$. The physical
row at $1$ is pure through rooted size seven. The whole proposed
extension retains $\dim F_6=4,\ \dim F_7=5$, where $F_j$ is the span
of the ordinary rooted stage discrepancies through size $j$.

Then every later row has one of the original seven clocks and the
original values of $(h,f)$ there. In particular there is no further
distinct pure clock through size seven. This is not a general DIRK
bound. The normalization to clock $1$ refers to a nonzero pure clock,
not to a monotone ordering of the stage clocks. Same-label rows with
a prospective new height are tested below.

## Actual grade consequences

Write $P_d$ for coefficient polynomials of degree at most $d$, and
$Jp(y)=\int_0^y p(t)\,dt$. The original rooted profiles imply
$cF_j,AF_j\subseteq F_{j+1}$ by adding a leaf or a unary root.
For the unary operation use the unary corolla at the same size to
subtract the needed scalar action. In particular,
$Ac^k-c^{k+1}/(k+1)\in F_{k+2}$. The prefix has four independent
vectors $h,ch,f,cf$ and five independent vectors $h,ch,f,cf,c^2f$,
by the disjoint anchor and three-live off-anchor supports. Thus

$$
F_6=hP_1+fP_1,\qquad F_7=hP_1+fP_2 .
$$

In $c^2h\in F_6$, testing $r,z,v$ removes the $fP_1$ component;
testing $a,b$ then gives $h(c-a)(c-b)=0$. Also $h^2\in F_7$:
take the tree with two size-three corolla children and subtract
the pure profile and cross term proportional to $c^3h\in F_7$.
Testing $r,z,v$ removes the $fP_2$ component, so
$h^2=hH(c)$ with $H(a)=h_a,\ H(b)=h_b$. Thus any later live
$h$ is at an anchor and has its original height.

Let $q$ be a nonzero constant rescaling of $f$. On an $h=0$
row, its $Ah$ and $A(ch)$ outputs determine the sum of taps at
each live anchor as $q_y$ times an affine-in-$y$ coefficient.
The inversion uses only $h_a h_b(b-a)\ne0$. Denote its
anchor contribution on $p(c)$ by $q_y\mathcal L_y(p)$.
Equal-height copies of an anchor can be summed for these reads.

The cubic, quartic and quintic scalar primitive discrepancies
are in $F_5,F_6,F_7$. On the off-anchor sites the first has
a constant $f$ coefficient, since an affine slope, multiplied
by $c$ in $cF_5\subseteq F_6$, would make a $c^2f$ component
on the three distinct live sites. The original scalar action
through degree five, **excluding the live anchor columns**, is

$$
Jp(y)+q_y\mathcal K(p)(y),\qquad
\mathcal K(p)=B[t^3]p+K_4[t^4]p+K_5[t^5]p-\mathcal L(p),
$$

with multiplier degrees $0,1,2$ in $y$ for $B,K_4,K_5$.
The original off-anchor outputs of $Aq,A(cq)$ are
$q_yR_0(y),q_yR_1(y)$ with multiplier degrees $1,2$.
For a live anchor repeat, subtract its original row, extended
by zeros. The same formulas govern the difference with no
$Jp(y)$ term: all $h$ contributions cancel because both
the clock and the actual height agree. Its self tap is included
among the live anchor taps, not among the off-anchor taps.

## First quiet forces a degree-five predecessor rule

Put $C_4=t(t-r)(t-z)(t-v)$ and $C=(t-1)C_4$. At the pure row,
$Ah=A(ch)=0$, so its anchor taps vanish. Its remaining
coefficients $w_u$ form the cardinal quadrature on $(0,r,z,v,1)$,
exact through degree five; also $\sum w_u q_u=\sum w_u u q_u=0$.
By the three-site cofactor formula, $w_uq_u(C_4/t)'(u)$ is constant
at $u=r,z,v$. It is nonzero, as otherwise the two-endpoint rule
would have to integrate $t(t-1)$, with integral $-1/6$.

At $r,z,v$, all causal off-anchor donors are roots of $C_4$,
so $JC_4(u)/q_u=-\mathcal K(C_4)(u)$ is affine on these sites.
Multiply by their affine cofactor annihilator to find
$\sum_{u=r,z,v} w_u JC_4(u)=0$. Exactness through degree five gives
$\sum_u w_u JC_4(u)=\int_0^1(1-t)C_4(t)\,dt=0$, since $C$
is the nodal hull. The origin primitive is zero, so
$w_1JC_4(1)=0$. The endpoint cardinal gives
$w_1=JC_4(1)/C_4(1)$, with $C_4(1)\ne0$ by distinctness.
Consequently $JC_4(1)=0$, $w_1=0$, and
$\int_0^1 C_4=\int_0^1 tC_4=0$.

The two moments fix $A_3=C_4/t$ in the form

$$
A_3=t^3-\sigma t^2+\frac65(\sigma-1)t-\frac{3\sigma-4}{10}.
$$

Its roots avoid the endpoints, giving $\sigma\ne 4/3,2$.
Interpolate $q$ on the five off-anchor sites through degree four.
Its polynomial vanishes at $0,1$ and integrates against $1,t$ to
zero by the two marked moments and degree-five exactness. Rescale
$q$ so this polynomial is $P=t(t-1)(t^2-t+1/5)$. This shape
is unique up to nonzero scale: after removing $t(t-1)$,
the two moment functionals against $t(1-t)$ are independent
on degree one, and the displayed quadratic has both moments zero.

## Original actions at the next row, including co-sites

Put $E=JP$, $F=J(tP)-tJP$, and $Q=JC$. Set
$D=R_0-\mathcal K(P)$, $L=R_1-\mathcal K(tP)-tD$, $M=\mathcal K(C)$,
of respective degrees at most $1,2,2$. At $r,z,v$, all causal
off-anchor donors belong to the five original sites. Thus
$PD=E$, $PL=F$ and $PM=-Q$ at these three sites, uniquely
specifying the multipliers. The replay checks the explicit
polynomials against these modulo-$A_3$ identities:

$$
D=\frac{2(\sigma-1)t+4-3\sigma}{10(\sigma-2)},\qquad
L=\frac{(6-\sigma)t^2-3\sigma t+3\sigma-4}{30(\sigma-2)},
$$

$$
M=\frac{10(12-7\sigma)t^2+6(12\sigma^2-25\sigma+8)t
-63\sigma^2+186\sigma-136}{60(\sigma-2)}.
$$

Inductively allow any waiting copies with the original low profiles.
For the next $h=0$ row let $y$ be its clock and $m=q_y$. Its
centered vector $(c-y)q$ has zero self coordinate regardless of
$m$; off the anchors its donors are the evaluations of $(t-y)P$.
This original equation gives $F(y)-mL(y)=0$. If $C(y)\ne0$,
the degree-five $C$ probe fixes its true diagonal tap to
$(Q(y)+mM(y))/C(y)$. Correcting the self mark from $P(y)$
to $m$ in the uncentered read gives the original pair

$$
F(y)-mL(y)=0,\qquad
C(y)(E(y)-mD(y))+(m-P(y))(Q(y)+mM(y))=0.
$$

Here $F=-t^3(t-1)^3/30$ does not vanish if $C(y)\ne0$.
Hence $L(y)\ne0$ and eliminating $m$ gives the exact identity

$$
CL(EL-FD)+(F-PL)(QL+FM)
=-\frac{t^4(t-1)^4A_3(t)^2}{180(\sigma-2)} ,
$$

whose right-hand side is nonzero for $C(y)\ne0$. This includes
an $h=0$ row whose clock happens to equal an original live anchor.
For $C(y)=0$ retain the original centered equation. At $r,z,v$,
$PL=F\ne0$ pins $m=P(y)$. At the endpoints $F=0$ and the
nonzero values $L(0)=(3\sigma-4)/(30(\sigma-2))$ and
$L(1)=-1/30$ pin $m=0=P(y)$. No diagonal division is made at these
co-sites.

Finally suppose $h$ is live. It has an original anchor clock with
the original height. Subtract the original row there. Because all
eligible off-anchor sites kill $C$, the $C$ read gives $mM(y)=0$.
The centered $(c-y)q$ difference gives $mL(y)=0$, without
presuming $m=0$; its new self mark is killed by the centered
factor. The nominal Sylvester matrix of the two quadratics has
determinant $(3\sigma-4)^2/14400\ne0$. It rules out a common
finite root even at a specialization where a leading coefficient
vanishes, by applying the matrix to the monomial evaluation vector.
Thus $m=0$, completing the induction. The off-anchor label set
never grows and the only distinct pure labels remain $0,1$.

## Replay

Self-contained exact SymPy arithmetic, without the positive fixture:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
