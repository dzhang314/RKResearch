# Closing the D360 flag over characteristic zero

**Claim.** The tied-clock tableau reconstructed over the degree-4320
clock field has exact order eleven. The field has real embeddings, so
this gives a real ordinary DIRK method of order eleven in 13 stages.
The earlier [lower bound](../../lower-bounds/README.md) is independent.
This is an exact-arithmetic and mathematical proof, not a new Lean theorem.

We use the definitions in [the weighted-moment lemma](WEIGHTED-MOMENTS.md)
and the independently certified [second marker](SECOND-MARKER.md).
Write $o=1/z$, $Y=o-X$, $I f(X)=\int_0^X f(t)\,dt$, $P=X(X^2+pX+p^2/(p+6))$,
$V=g-wP(X)$. Pair stage vectors by the ordinary coordinate dot product.
Indices below are reversed; the **origin coordinate** is $X=o$,
and $e$ is the unit vector at the one unweighted dirty stage
(the second physical stage, $X=a$). The five unweighted ghost nodes are
$D=\{r,s,t,X_x,X_y\}$. Define $h$ to vanish off these five stages and
there put
$$
 h_i=\frac{1}{g_i \prod_{j\in D\setminus\{i\}}(X_i-X_j)} .
$$
These denominators, every weight on the seven weighted stages, and the
node differences in every Vandermonde used below are nonzero,
by the [tied 331 specialization](../dirk11-thirteen-k3-algebraic-tower/).
Thus $\langle g X^i,h\rangle=0$ for $i=0,1,2,3$ by Lagrange
interpolation on five distinct nodes. Here and in the exact replay,
the two physical stages at $a$ are not merged.

## 1. The three reverse $V$ reads

Away from the physical origin the following hold for $k=0,1,2$:
$$
 N(X^k V)=g T_k(X)-w I(X^kP)+[k=2]\,\nu w H_c,\qquad
 T_0=B,\quad T_1=XB-C,\quad T_2=\Lambda.
$$
Their polynomial degrees are respectively at most $1,2,3$. At the
first three old samples and at the stage $1$, the right sides vanish:
the four-sample identities are $BP_g=IP$, $CP_g=I^2P$ and
$\Lambda P_g=I(X^2P)-\nu H_c$. The fourth diagonal is zero:
put $R=XS$ and $K_0P_g=-IR$ on the four samples. The algebraic identity
$\lambda K_0=B^2-(1+\ell)C$ makes $K_0$ quadratic.
The constructed weighted fourth error polynomial on $R$ is also
quadratic and agrees with $K_0$ on $j,k,l$ (where the reads are zero).
Consequently $N(wR)=wIR+gK_0$ on **all** rows. At the fourth row
this forces $N_{44}=0$ since $w_4R(1)\ne0$. On either of the first
two ghost rows the normalized contribution from the fourth column is
therefore $N_{i4}V_4/g_i=\kappa K_0(X_i)$: $V_4=\kappa w_4S(1)$,
and later weighted columns are inaccessible. The pre-ordinary terminal
stage at $X=0$ has both sides zero.

At $r$, the zeroth read is solved; the other two follow from the
first cubic and the defining calibration of $\nu$. In detail, put
$d=B(r)-\kappa K_0(r)$. Then $C(r)=(r-1)\kappa K_0(r)=d B(r)$
by the cubic and the displayed $K_0$ identity. Thus a two-column
zeroth read $B(r)$ with normalized fourth input $\kappa K_0(r)$
has first read $rB(r)-C(r)$ and second read
$B(r)+(r^2-1)C(r)/B(r)=\Lambda(r)$.
At $s$, the zeroth and first reads are solved. Testing the three-column
read against $(X-r)(X-s)$ shows its second read is
$s^2B(s)-(s+r)C(s)+(r-1)(s-1)\kappa K_0(s)$, equal to $\Lambda(s)$
by the **second marker**. At $t,a,X_x,X_y$ all three reads are the
square solves. On the dirty row the three left sides vanish by
five-node barycentric annihilation (the ghost taps are proportional
to $h$); $w=g=0$ there. No identity at the physical origin is used.
These arguments discharge all surplus reads in the square reconstruction.

## 2. Primitive tests against the two sets of moments

For $m=2,\ldots,7$ and $0\le k\le\min(2,7-m)$ we have
$$
                  \langle gX^k,E_m\rangle=0 .
$$
This includes $m=6,7$, where the primitives need not vanish on
individual weighted stages. To check it, divide $E_m$ by the nonzero scalar
$m z^m$: its entries are $N^{\mathsf T}Y^{m-1}-Y^m/m$.
Test this first against $X^kV$. The right sides of §1 may be used
because $Y^{m-1}$ vanishes at the origin. The $g$ terms have degree
at most $m+k\le7$ and vanish by the eight-moment lemma. The $H_c$
term, when present, integrates to zero since $k=2$ implies $m\le5$,
so $Y^{m-1}$ is divisible by $X-o$ with quotient of degree at most
three. The remaining weighted terms cancel:
$$
 \int_0^o Y^{m-1} I(X^kP)\,dX
     = \int_0^o Y^m X^kP/m\,dX .
$$
This is integration by parts, and the polynomials integrated have
degree at most $m+k+3\le10$, so both are quadratures. Finally,
$\langle wX^kP,E_m\rangle=0$ by the weighted-moment lemma with
$m+k+3\le10$, yielding the claimed $g$ reads.

For $m=2,3$, all weighted coordinates vanish; the $X_x,X_y$
coordinates vanish by the exact two-Radau-row calculation. The three
equations just proved in $k=0,1,2$ then force the three coordinates
at $r,s,t$ to vanish by a Vandermonde, since $g$ vanishes at the
dirty stage. The dirty row itself satisfies $E_2=0$. In particular
**$E_2=0$ and $E_3$ is supported only at the dirty stage.**

For $m=4$ we also need the $k=3$ read. On the five ghosts the three
known moments say that $E_4$ is of the form $(u+vX)h$: this
two-dimensional space is the complete kernel of the three weighted
Vandermonde rows. The two early Radau stages obey
$E_4(X_x)=\rho E_4(X_y)$ with $\rho=h_x/h_y=-N_{y,a}/N_{x,a}$.
This follows by substituting their displayed normalized taps into
$4A c^3-c^4$, using only $10x^2-12x+3=0$ and $y=6/5-x$;
the adjacent symbolic replay verifies the rational remainder.
Since $X_x\ne X_y$, $v=0$. Hence $E_4$ is in the span of $e,h$
and its fourth $g$ moment vanishes as well.

## 3. A dual flag proving all rooted conditions

Put $D_0=D_1=D_2=0$. For $3\le d\le10$ define $D_d$ by
$$
 v_{\rm origin}=0,\qquad
 \langle wX^i,v\rangle=0\quad(0\le i\le10-d),\qquad
 \langle gX^i,v\rangle=0\quad(0\le i\le7-d).
$$
An empty range imposes no constraints. The following dimensions follow
from ordinary Vandermonde rank, not a rank inference from small residues:

| $d$ | independent weighted-plus-origin constraints | independent additional $g$ constraints | $\dim D_d$ |
|---:|---:|---:|---:|
| 3 | 7 | 5 | 1 |
| 4 | 7 | 4 | 2 |
| 5 | 7 | 3 | 3 |
| 6 | 6 | 2 | 5 |
| 7 | 5 | 1 | 7 |
| 8 | 4 | 0 | 9 |
| 9 | 3 | 0 | 10 |
| 10 | 2 | 0 | 11 |

For the first column of ranks, restrict to the six weighted sites other
than the origin; the moment rows have rank $\min(6,11-d)$ there,
plus the origin coordinate itself. For the next column restrict to the
five ghost sites, where all $g_i$ are nonzero and no preceding row has
support. In particular $D_3=\langle e\rangle$,
$D_4=\langle e,h\rangle$, and every vector in $D_3,D_4,D_5$ vanishes
on the weighted support. Every $E_m$ for $1\le m\le10$ belongs to
$D_m$ by §2 and the weighted-moment lemma, including its origin
coordinate (the entire origin row of $A$ is zero).

Clock multiplication sends $D_d$ into $D_{d+1}$. We verify
$A D_{d-1}\subseteq D_d$ as follows:
* $d=4$: $Ae$ is supported on the dirty stage and the five ghosts,
  where it is a constant multiple of $h$ by the explicit dirty
  taps (the dirty self tap is allowed). So $Ae\in D_4$.
* $d=5$: it remains to test $Ah$. All its five weighted moments
  $i=0,\ldots,4$ vanish by the five reverse weighted equations and
  $\langle gX^k,h\rangle=0$ for $k\le3$. Its pure $a$ coordinate
  vanishes by $N_{x,a}h_x+N_{y,a}h_y=0$, and its origin coordinate
  vanishes. The same five-node weighted Vandermonde as in the
  weighted-moment lemma now yields $w Ah=0$ coordinatewise.
  Consequently the three remaining $g$ reads are the $V$ reads.
  By §1 they pair $h$ against $gT_k$, of degree at most three,
  and weighted vectors that vanish on its support. All three vanish.
* $6\le d\le10$: for a weighted test $i\le10-d\le4$,
  $N(wX^i)=wX^{i+1}/(i+1)+gF_i$. Here $F_0=F_1=0$ and
  $\deg F_i\le i-2$ otherwise. Both terms annihilate $D_{d-1}$
  since $i+1\le11-d$ and $i-2\le8-d$. For a $g$ test
  $i\le7-d$ we only need $i=0,1$. Add the §1 $V$ read to the
  reverse weighted read of $wX^iP$ (degree at most four).
  The weighted $I(X^iP)$ terms cancel; only $g$ times a polynomial
  of degree at most $i+1$ remains, up to an origin coordinate.
  This annihilates $D_{d-1}$, including its zero origin coordinate.
  Transposition and the scalar $z$ finish the claim.

For coordinatewise products $D_d D_f\subseteq D_{d+f}$ when
$d+f\le10$, zero spaces are trivial. Otherwise one factor has grade
at most five and hence vanishes on every weighted stage. If $d+f\le7$
a factor must have grade three, hence be supported only at the dirty
stage where $g=0$. This verifies every required product constraint.

The standard forest-defect induction now applies: extending a
degree-$d$ forest acts on its defect by $A$ and adds a scalar multiple
of $E_{d+1}$; combining two forests multiplies their defects and adds
clock-padded defects. The all-zero start, the primitive, action, padding
and product containments show every forest defect through grade ten is
in its designated space. All these spaces are killed by $b$, and the
eleven ordinary scalar moments hold. This proves all rooted equations
through order eleven. If translated back into the [short primal
flag](README.md), its padded columns lie in $D_d$ and have independent
reductions at the pinned 331 place. The [published pivot receipt](331-receipt.txt)
and the exact dimension table give equality of the two spaces for
$3\le d\le9$. Thus all 27 action memberships, seven product
memberships, 37 lower silences and 26 terminal reads follow, not just
the three tautological action births. The dual-space proof itself
does not require computing those minors anew.

The tableau is lower triangular with nonzero second diagonal. Its
next-order **bush** has the explicit normalized defect
$$
             12 b^{\\mathsf T}c^{11}-1=\\frac{J_5(z)}{152460\\,J_4(z)}\\ne0 .
$$
Indeed put $U=zX$, $\\psi_4=J_4/42$, $\\psi_5=J_5/132$ and
$\\mu=\\psi_5(z)/\\psi_4(z)$. The monic seven-node polynomial is
$U(U-1)(\\psi_5-\\mu\\psi_4)$. Dividing $(1-U)^{11}$ by it gives
a quotient $-\\psi_4$ plus a cubic. The same orthogonality used
in the seven-node proof, including $\\psi_5$ against quartics,
then gives a normalized defect
$12\\mu\\int_0^1U(1-U)\\psi_4(U)^2\\,dU$.
The squared norm is $1/582120$, and neither $J_4(z)$ nor $J_5(z)$
can vanish at a degree-360 algebraic number. Its 331 reduction is
125 as in the [literal tableau](../dirk11-thirteen-f331-k3/).
Independently, the [same-branch tall defect](../dirk11-thirteen-k3-clock-field/)
is also a unit at 331. These equalities, and either nonzero defect,
persist under every field embedding. This proves exact, not merely
at least, order eleven; it does not give a rational tableau or one
over every ordered field.

## Replay

Use Python, SymPy and python-flint 0.9.0 in this directory:

    python3 -B audit_small.py
    python3 -B audit_dual331.py
    python3 -B project_second_marker.py --exact
    python3 -B project_second_marker.py --prime 109 --sample 43

The two latter commands are the independent resultant proof. The
shorter squared-diagonal proof in [the marker note](SECOND-MARKER.md)
uses the adjacent earlier exact ordinary-quotient identity instead.
