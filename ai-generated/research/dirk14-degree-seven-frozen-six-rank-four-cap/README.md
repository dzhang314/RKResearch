# Rank-four degree-seven old decoder cannot extend these six literal rows

This is an old-bank obstruction, not a general lower bound for real DIRK14.
Use the **fixed** normalized first six rows in the accompanying exact
replay, with clocks $(0,1/4,1/2,3/4,1,1)$ and actual cubic defect
$h=Ac^2-c^3/3=(0,1/384,-1/48,1/128,-1/84,0)$ there. These are the normalized
prefix of the [rational 11-old fixture](../dirk14-degree-seven-five-copy-dirty-old-bank/README.md).
A common nonzero rescaling of $A,c$ has no effect on the obstruction
(the heights scale cubically).

Suppose a larger literal lower triangular old bank has an injective
coordinate feature inverse for the columns $P_7+hP_2$, with the old
profile discrepancy space $F_6=hP_2$ and $\dim F_7=4$. Here $P_j$ means
degree at most $j$, multiplied and evaluated componentwise; $F_n$ is
the span of the original rooted stage profiles of sizes at most $n$
minus the corresponding exact scalar powers. More explicitly, for a
tree $\tau$ of size $n$, its original stage vector is
$v_\tau=\prod_i A v_{\tau_i}$, with $v_\bullet=\mathbf 1$, and its error
is $v_\tau-(n/\gamma(\tau))c^{n-1}$, where the tree factorial is
$\gamma(\tau)=n\prod_i\gamma(\tau_i)$. The hypothesis on the feature
inverse means in particular that two identical coordinate feature rows
are impossible. **Neither a dirty nor a quiet seventh physical row
can extend the six.** The decoder hypothesis is retained even if
one postpones assigning its later rows.

## Rooted grade constraints

Adding one literal leaf child to a tree with its root unchanged gives
$cF_n\subseteq F_{n+1}$. The actual size-four defect $h$ and its clocks
therefore give $F_7=hP_3$, since the four inherited dirty clocks are
live and distinct. The size-seven tree with two size-three star
children also gives the defect
$(Ac^2)^2-c^6/9=h^2+(2/3)c^3h$. In particular $h^2\in hP_3$.
So every live height equals one and the same cubic, which the four
earlier rows fix to
\[
 L(x)=-(90x^3-170x^2+96x-15)/84.
\]

We also have $F_5=hP_1$. Indeed $F_5\subseteq F_6=hP_2$, and clock
padding puts $h\,xq(x)\in hP_2$ for every $hq\in F_5$.
At the four distinct inherited live clocks, equality of polynomials
of degree at most three forces $q\in P_1$; conversely $h,ch$
already belong to $F_5$. To obtain the true C(2) identity, note
$Ac-c^2/2\in F_3\subset F_5$ and its two-clock pad lies in $F_5$;
on the same four sites the corresponding $q$ and $x^2q$ cannot
both be of degree at most one unless $q=0$.

The rooted star inputs also give $Ac^j-c^{j+1}/(j+1)\in F_{j+2}$.
Furthermore $A(c^j h)\in F_{j+5}$: $c^jh$ is a literal size-$(j+4)$
error, obtained by padding $h$ with $j$ leaves. Its image under
$A$ is the difference of one actual unary-root output and the
appropriate multiple of the unary output of a scalar star input;
their exact scalar terms cancel. These facts determine the indicated
degrees of all output polynomials below without positing simplified
order conditions.

## Seventh row with live height

The seven inputs $(1,c,\ldots,c^4,h,ch)$ have exact, globally forced
output law calibrated at the inherited rows:
\[
 \left(x,\frac{x^2}{2},\frac{x^3}{3}+h,\frac{x^4}{4}+\frac32xh,
 \frac{x^5}{5}+(3x^2-x+7/40)h,\frac{5-14x}{12}h,
 \frac{1-8x^2}{16}h\right).
\]
For degree one/two unknown marks the four live rows suffice to
identify the polynomial and check consistency. The six input rows
have rank six. The old input kernel has generator
$q=(0,1/6,-1,5/3,-5/6,-1,1)$ in the stated input order.
If $x$ is any of $1/4,1/2,3/4,1$, then the required live pair
$(x,L(x))$ already occurs in the six rows, so the full feature inverse
would be singular. Otherwise the new self pivot is
\[
 q(x,L(x))=-5Q(x)/84,\qquad Q(x)=(x-1)(2x-1)(4x-3)(4x-1).
\]
This includes the possibility $x=0$ with nonzero height, since $L(0)\ne0$.

To read either additional true size-seven input $f=c^5$ or $f=c^2h$,
choose a linear combination $v$ of the seven paid inputs agreeing
with $f$ on the first six. Causality makes its physical row output
$\operatorname{out}(v)+(f(x,L(x))-v(x,L(x)))\operatorname{out}(q)/q(x,L(x))$.
The rank-four hypothesis requires this output to equal
$c^6/6+hT$ in the former case and $hR$ in the latter, where the
cubics $T,R$ are determined by the four inherited live rows.
The exact differences, with pivot cross-multiplied in the replay, are
\[
 \frac{Q(x)}{13440}(1508x^2-2460x+975),\qquad
 \frac{Q(x)}{1792}(36x^2-92x+55).
\]
The two quadratics have rational gcd one, hence cannot both vanish
at a real seventh clock outside the already-excluded collisions.

## Seventh row with zero height

At a quiet row, $F_7=hP_3$ makes every original discrepancy
through size seven zero. Its true row reads therefore integrate
$P_5$ from 0 to $x$ and kill $hP_2$. There are three homogeneous
inputs $p(c)+h q(c)$ vanishing on all six earlier stages: take
$q=0,c-1,c^2-1$; use for $q=0$ the hull of the five distinct
clocks, and otherwise choose $p$ of degree at most four by
interpolation on the five clocks. At the repeated clock 1 both
profiles agree because $q(1)=0$.
Write $Jp(x)=\int_0^x p(t)\,dt$. The replay computes
\[
 (K_0,K_1,K_2)
 =\frac{(Jp_0,Jp_1,Jp_2)}{x^2(x-1)^2}
 =\left(\frac{32x^2-32x+9}{192},-\frac{2x-1}{12},
        -\frac{96x-47}{384}\right),
\]
a basis of $P_2$. Actual causality forces
$A_{77}\,p_j(x)=Jp_j(x)$ for all three tests, since the self
height is zero and every earlier input is zero. For $x\notin
\{0,1\}$, evaluation and derivative are independent on $P_2$:
taking $K(t)=t-x$ first forces $A_{77}=0$, and taking $K=1$
then gives a contradiction. This test also covers a quiet copy of
any previously dirty interior clock. At $x=0,1$ the same quiet
$(c,h)$ coordinate already exists and duplicates its entire
feature row; these two clocks cannot rescue the decoder.

Run from this directory with Python and SymPy:
    python3 -B replay.py | diff -u expected.txt -
The check has no runtime prerequisite in the repository and does
not use numerical roots. It does not exclude other first-six banks,
a different decoder, or an unrestricted 20-stage tableau.
