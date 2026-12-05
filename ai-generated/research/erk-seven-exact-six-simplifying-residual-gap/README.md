# A positive seventh-order residual gap for two exact-six, seven-stage classes

**Theorem.** Let $(A,\mathbf b)$ be a real seven-stage explicit RK tableau of order six, with $\mathbf c=A\mathbf1$ and $C=\operatorname{diag}(\mathbf c)$. Suppose it obeys
$$
 D(1):\qquad \mathbf b^\mathsf T\!A=\mathbf b^\mathsf T(I-C)
 \tag{1}
$$
and one of the following two sets of additional hypotheses:

1. **Ordinary simplifying class:** $b_2=0$, and $(A\mathbf c)_i=c_i^2/2$ for every $i\ne2$.
2. **Duplicate-stage-2 class:** $c_6=c_2$, $b_6=-b_2$, $a_{62}=0$, $(A\mathbf c)_6=(A\mathbf c^{\odot2})_6=0$, and $(A\mathbf c)_i=c_i^2/2$ for every $i\notin\{2,6\}$.

Then
$$
 \boxed{\displaystyle \max_{|\tau|=7}
       |\tau!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_\tau(A)-1|
       \ \ge\ \frac1{100}.}
 \tag{2}
$$
This bound is independent of coefficient size. It includes any repeated or zero clocks and output weights satisfying the displayed hypotheses. Neither class can approximate the seventh-order target arbitrarily closely while retaining exact order six. This is qualitatively different from the [six-stage exact-order-five closure construction](../erk-near-order-six-exact-five).

It is **not** a statement about every seven-stage order-six method. The first class includes the familiar Butcher simplifying family; the second covers a repeated-clock pattern associated with the nonclassical families considered by Khashin ([*A Symbolic-Numeric Approach to the Solution of the Butcher Equations*, §4.1](https://math.ivanovo.ac.ru/dalgebra/Khashin/articles/2010_08_Khashin_RK_prelim.pdf)). That work reports additional families outside the classical simplifying assumptions. Here the second set of hypotheses is explicit and independently verified for rational examples; no exhaustiveness claim is made.

## 1. A common pair of seventh-order residuals

If the tall-seven elementary weight is zero, (2) already holds with bound one. Henceforth assume it is nonzero, so the unique length-six path has all six adjacent subdiagonal entries and $b_7$ nonzero. By (1), $c_7=1$. Write
$$
 (u,v,w,x,y)\coloneqq(c_2,c_3,c_4,c_5,c_6),\qquad
 \mathbf z\coloneqq(v,w,x)^\mathsf T,\qquad
 T\coloneqq\begin{pmatrix}
 0&0&0\\a_{43}&0&0\\a_{53}&a_{54}&0
 \end{pmatrix}.
 \tag{3}
$$
Both classes have $a_{32}u=v^2/2$, so $v\ne0$.

The order-six identities of each class will provide a row $\mathbf X^\mathsf T$ on these three coordinates such that
$$
\begin{aligned}
 \mathbf X^\mathsf T\mathbf z&=1/24,&
 \mathbf X^\mathsf T\mathbf z^{\odot2}&=1/60,&
 \mathbf X^\mathsf T\mathbf z^{\odot3}&=1/120,\\
 \boldsymbol\Xi^\mathsf T&\coloneqq\mathbf X^\mathsf T T,&
 \boldsymbol\Xi^\mathsf T\mathbf z&=1/120,&
 \boldsymbol\Xi^\mathsf T\mathbf z^{\odot2}&=1/360 .
\end{aligned}
 \tag{4}
$$
Here $\Xi_3=0$ by explicitness. Moreover,
$$
 X_3\ne0,\quad \Xi_2=X_3a_{54}\ne0,\quad
 \mathbf b^\mathsf T\!A^6\mathbf1=\tfrac12v^2\Xi_2a_{43},\quad
 \mathbf b^\mathsf T\!CA^2\mathbf c^{\odot3}
      =1/120-\boldsymbol\Xi^\mathsf T\mathbf z^{\odot3}.
 \tag{5}
$$
These are actual tableau identities; their derivations for the two classes follow below.

Let the normalized residual of the tall-seven tree be $E_1=5040\mathbf b^\mathsf T\!A^6\mathbf1-1$, and the residual of the two extensions of the three-leaf bush with an additional root leaf be $E_2=140\mathbf b^\mathsf T\!CA^2\mathbf c^{\odot3}-1$. Using the last identity in (5) and the two-node support of $\boldsymbol\Xi^\mathsf T$ gives
$$
 E_2=\frac{21vw-7(v+w)+3}{18}.
 \tag{6}
$$
Indeed $\boldsymbol\Xi^\mathsf T\mathbf z^{\odot3}=(v+w)/360-vw/120$.

If $w=0$ or $w=v$, the two moments of $\boldsymbol\Xi^\mathsf T$ force $v=1/3$ (no clock division is required), and (6) gives $E_2=1/27$. In the remaining cases, solve the two moments:
$$
 \nu\coloneqq\Xi_1=\frac{3w-1}{360v(w-v)},\qquad
 \omega\coloneqq\Xi_2=\frac{1-3v}{360w(w-v)}.
 \tag{7}
$$
Since $\Xi_2\ne0$, $v\ne1/3$.

We will prove, for each class and all remaining cases where a further immediate residual gap has not already been found, that
$$
 D\coloneqq15v^2-10v+2,\qquad
 w=v/D,\qquad a_{43}=-v(D-1)/D^3 .
 \tag{8}
$$
It then follows that
$$
 E_1=-\frac{(4v-1)(9v-2)}D,\qquad
 E_2=\frac{-105v^3+136v^2-51v+6}{18D}.
 \tag{9}
$$

## 2. Ordinary simplifying class

Use the final five stages, with $\mathbf z_*=(v,w,x,y,1)^\mathsf T$, lower triangular block $A_*$ and weight row $\boldsymbol\beta^\mathsf T=(b_3,\ldots,b_7)$. In this section $C_*=\operatorname{diag}(\mathbf z_*)$. Set
$$
 \boldsymbol\rho^\mathsf T\coloneqq\boldsymbol\beta^\mathsf T(I-C_*)
   =\boldsymbol\beta^\mathsf T\!A_*,
 \qquad
 \mathbf k\coloneqq\mathbf z_*^{\odot2}/2-A_*\mathbf z_* .
 \tag{10}
$$
The equality in (10) is the restriction of $D(1)$ to these columns. The tail of $A\mathbf e_2$ is $\mathbf k/u$, and that of $A\mathbf c^{\odot j}$ is $u^{j-1}\mathbf k+A_*\mathbf z_*^{\odot j}$ for $j\ge1$.

The second simplifying condition gives $A\mathbf c-\mathbf c^{\odot2}/2=-u^2\mathbf e_2/2$. Thus the paid rooted equations imply
$$
 \mathbf b^\mathsf T\!C^jA\mathbf e_2=0\quad(j=1,2),\qquad
 \mathbf b^\mathsf T\!CA^2\mathbf e_2=0.
$$
For example, the last equation is the difference of the two appropriate order-six elementary weights divided by the nonzero $-u^2/2$. Combined with the other paid tree moments, these give
$$
\begin{array}{c|ccc}
  j&1&2&3\\ \hline
 \boldsymbol\beta^\mathsf T C_* A_*\mathbf z_*^{\odot j}
   &1/8&1/15&1/24\\
 \boldsymbol\beta^\mathsf T C_*^2 A_*\mathbf z_*^{\odot j}
   &1/10&1/18&\\
 \boldsymbol\beta^\mathsf T C_* A_*^2\mathbf z_*^{\odot j}
   &1/30&1/72&
\end{array}
 \tag{11}
$$
The entries of the last row follow from $\boldsymbol\beta^\mathsf T C_* A_*\mathbf k=0$ and the paid $1/72$ moment; the other rows use $\boldsymbol\beta^\mathsf T C_*^j\mathbf k=0$.

Take $\mathbf X^\mathsf T$ to be the first three entries of $\boldsymbol\rho^\mathsf T A_*$; its remaining two entries are zero, since $\rho_5=b_7(1-c_7)=0$. Using
$$
 \boldsymbol\rho^\mathsf T A_*
   =\boldsymbol\beta^\mathsf T A_*-\boldsymbol\beta^\mathsf T C_* A_*
$$
and the first row of (11) gives the first three moments in (4). The last row gives the two moments of $\boldsymbol\Xi^\mathsf T$. Moreover
$$
 X_3=\rho_4a_{65}=b_7a_{76}a_{65}.
$$
This explains the tall path in (5). Since $\boldsymbol\beta^\mathsf T C_* A_*\mathbf k=0$, the last readout in (5) also follows:
$$
 \mathbf b^\mathsf T\!CA^2\mathbf c^{\odot3}
 =\boldsymbol\beta^\mathsf T C_* A_*^2\mathbf z_*^{\odot3}
 =\mathbf X^\mathsf T\mathbf z^{\odot3}-\boldsymbol\Xi^\mathsf T\mathbf z^{\odot3}.
$$
Thus the common reduction is proved.

**Remaining goal: compute the possible $v,w,a_{43}$ without assuming distinct clocks.** We may assume $v,w$ are distinct and nonzero by Section 1. Since $\rho_4=b_7a_{76}\ne0$, $y\ne1$.

Define the polynomials
$$
 \begin{aligned}
 H(a,b)&\coloneqq1-2(a+b)+5ab,\\
 J(a,b,d)&\coloneqq\int_0^1 t(t-a)(t-b)(t-d)(t-1)\,dt\\
  &=\big(10abd-5ab-5ad+3a-5bd+3b+3d-2\big)/60.
 \end{aligned}
 \tag{12}
$$
The three moments of $\mathbf X^\mathsf T$ and the six paid bush moments imply
$$
 \begin{aligned}
 X_3x(x-v)(x-w)&=H(v,w)/120,\\
 \rho_3 x(x-v)(x-w)(x-y)&=-J(v,w,y).
 \end{aligned}
 \tag{13}
$$
Both follow by evaluating a polynomial vanishing on all other contributing clock coordinates. They hold even with repeated or zero clocks; $b_2=0$ ensures the unused clock at stage two contributes nothing.

Introduce the row
$$
 \mathbf G^\mathsf T\coloneqq
  \boldsymbol\beta^\mathsf T(I-C_*)(C_*-yI)A_* .
 \tag{14}
$$
Its only possibly nonzero entries are the first two; the factor $(C_*-yI)$ masks stage six. By (11) its moments are $(3-5y)/120$ and $(2-3y)/180$ on $\mathbf z_*,\mathbf z_*^{\odot2}$, respectively. Therefore
$$
 G_2=\frac{4-6y-9v+15vy}{360w(w-v)} .
$$
On the other hand $G_2=(x-y)\rho_3a_{54}$ and $\omega=X_3a_{54}$, so
$$
 X_3G_2=(x-y)\rho_3\omega .
$$
Multiply by $x(x-v)(x-w)$, use (13), and substitute (7). This yields the polynomial identity
$$
 H(v,w)(4-6y-9v+15vy)+120J(v,w,y)(1-3v)
    =(y-1)[(15v^2-10v+2)w-v]=0 .
$$
Since $y\ne1$ and $D=15(v-1/3)^2+1/3>0$, this proves $w=v/D$.

If $H(v,w)=0$, substitution gives
$$
 H(v,v/D)=-2(3v-1)(5v^2-5v+1)/D .
$$
As $v\ne1/3$, it follows that $5v^2-5v+1=0$; then $w=1-v$ and (6) yields $E_2=1/90$. This covers in particular $x=0,v,w$ by (13). In all other cases $x$ is nonzero and distinct from $v,w$, and $5v^2-5v+1\ne0$. We do not require $x\ne y$ or $x\ne1$.

For the first component of $\mathbf G^\mathsf T$,
$$
 X_3G_1=(x-y)\rho_3\nu
     +a_{43}\,[X_3(w-y)\rho_2-X_2(x-y)\rho_3].
 \tag{15}
$$
This follows by expanding $G_1$ and $\nu=X_2a_{43}+X_3a_{53}$.
The two moments of $\mathbf G^\mathsf T$ give
$$
 G_1=\frac{w(3-5y)/120-(2-3y)/180}{v(w-v)}.
$$
Use also (13) with $x,w$ exchanged:
$X_2w(w-v)(w-x)=H(v,x)/120$ and
$\rho_2 w(w-v)(w-x)(w-y)=-J(v,x,y)$.
Multiplying (15) by $w(w-v)(w-x)x(x-v)(x-w)$ eliminates all its unknown row weights. After expansion, the coefficient of $a_{43}$ and the right-hand side in the resulting scalar equation are, respectively,
$$
 \begin{aligned}
 &-\frac{(x-w)(y-1)(5v^2-5v+1)}{7200},\\
 &\frac{w(x-w)(y-1)(15vw^2-10vw+2v-w)}{43200v}.
 \end{aligned}
$$
Their displayed divisors are nonzero after the preceding cases have been handled. Division and substitution of $w=v/D$ give $a_{43}=-v(D-1)/D^3$ as claimed in (8).

## 3. Duplicate-stage-2 class

Here $y=u$. Let $B\coloneqq b_6$. The tall path and (1) give $b_7a_{76}=B(1-u)\ne0$, so $B\ne0$, $u\ne1$. Only stages 3 through 5 are needed as the prefix: keep $\mathbf z,T$ of (3), let $C_z=\operatorname{diag}(\mathbf z)$, and define
$$
 \boldsymbol\beta^\mathsf T\coloneqq(b_3,b_4,b_5),\quad
 \boldsymbol\rho^\mathsf T\coloneqq\boldsymbol\beta^\mathsf T(I-C_z),\quad
 \mathbf k\coloneqq\mathbf z^{\odot2}/2-T\mathbf z,\quad
 \mathbf L^\mathsf T\coloneqq B(a_{63},a_{64},a_{65}).
 \tag{16}
$$
By the hypotheses at stage six, $\mathbf L^\mathsf T\mathbf z=\mathbf L^\mathsf T\mathbf z^{\odot2}=0$. Also the output weights at stages two and six cancel in every pure clock moment, so $(b_1,b_3,b_4,b_5,b_7)$ give exact quadrature through degree five at $0,v,w,x,1$ even if some nodes coincide.

The second-stage-order defect is now $-u^2(\mathbf e_2+\mathbf e_6)/2$. Write $\mathbf e=\mathbf e_2+\mathbf e_6$. Exact order six gives the same annihilation identities of $A\mathbf e, A^2\mathbf e$ as in the first class. On prefix rows 3--5, $A\mathbf e=\mathbf k/u$; at stage six it is zero by $a_{62}=0$. Since $\mathbf b^\mathsf T A\mathbf e=0$ by $D(1)$, the readouts $\mathbf b^\mathsf T C A\mathbf e=0,\mathbf b^\mathsf T C^2 A\mathbf e=0$ reduce to $\boldsymbol\rho^\mathsf T\mathbf k=\boldsymbol\rho^\mathsf T C_z\mathbf k=0$. The rows $A\mathbf c^{\odot2}$ vanish at stages two and six; on the prefix they equal $u\mathbf k+T\mathbf z^{\odot2}$. Using these facts, the paid moments and $D(1)$ give
$$
\begin{array}{c|cc}
 j&1&2\\\hline
 \boldsymbol\rho^\mathsf T T\mathbf z^{\odot j}&1/24&1/60\\
 \boldsymbol\rho^\mathsf T C_z T\mathbf z^{\odot j}&1/40&1/90
\end{array}
 \tag{17}
$$
For instance the last entry is $1/12-1/18-1/60$, from the moment $\mathbf b^\mathsf T C^2 A\mathbf c^{\odot2}$ after applying $D(1)$ and removing the already paid first row.

Now set
$$
 \mathbf X^\mathsf T\coloneqq\boldsymbol\rho^\mathsf T T+(1-u)\mathbf L^\mathsf T.
 \tag{18}
$$
Its first two moments follow from (17), while the third follows by expanding $\mathbf b^\mathsf T(I-C)A\mathbf c^{\odot3}=1/20-1/24=1/120$ on the prefix and on stage six. The same expansion, applied to $\mathbf b^\mathsf T(I-C)A^2\mathbf e=0$ and $\mathbf b^\mathsf T(I-C)A^2\mathbf c^{\odot2}=1/60-1/72$, gives $\mathbf X^\mathsf T\mathbf k=0$ and $\mathbf X^\mathsf T T\mathbf z^{\odot2}=1/360$. Therefore $\mathbf X^\mathsf T T\mathbf z=1/120$. This proves (4).

Moreover $X_3=(1-u)L_3=b_7a_{76}a_{65}\ne0$, giving the tall path in (5), and
$$
 \mathbf b^\mathsf T CA^2\mathbf c^{\odot3}
 =\mathbf b^\mathsf T A^2\mathbf c^{\odot3}
   -\mathbf X^\mathsf T(u^2\mathbf k+T\mathbf z^{\odot3})
 =1/120-\boldsymbol\Xi^\mathsf T\mathbf z^{\odot3},
$$
where the first term is paid through order six. Thus Section 1 applies.

Assume $v,w$ are distinct nonzero, with $v\ne1/3$, as before. Put $P=\rho_2a_{43}$, $Q=\rho_3a_{53}$, $R=\rho_3a_{54}$. The two rows of (17) give
$$
 R=\frac{2-5v}{120w(w-v)},\qquad
 xR=\frac{4-9v}{360w(w-v)}.
$$
The case $v=2/5$ is inconsistent. Hence
$$
 x=\frac{4-9v}{3(2-5v)}.
$$
Exact quadrature on $0,v,w,x,1$ gives $J(v,w,x)=0$ with the polynomial of (12), even if nodes coincide. Substituting the formula for $x$ then yields $(Dw-v)/[180(5v-2)]=0$, proving $w=v/D$.

Finally, (17) also gives
$$
 P+Q=S_0\coloneqq\frac{w/24-1/60}{v(w-v)},\qquad
 wP+xQ=S_1\coloneqq\frac{w/40-1/90}{v(w-v)}.
$$
Define
$$
 I(v,x)\coloneqq\int_0^1 t(t-v)(t-x)(t-1)\,dt
                 =(-3+5v+5x-10vx)/60 .
$$
The quadrature implies $\rho_2w(w-v)(w-x)=-I(v,x)$. With the formula for $x$, $I(v,x)=-D/[180(5v-2)]$ is nonzero. Since $(w-x)P=S_1-xS_0$, these identities yield
$$
 a_{43}=-\frac{w(w-v)(S_1-xS_0)}{I(v,x)}
        =-\frac{v(D-1)}{D^3}.
$$
This establishes (8) without requiring distinctness of every physical clock.

## 4. A numerical constant valid over the entire real line

In every case not already bounded by $1/27$ or $1/90$, the two residuals have the forms (9). For $v\le0$ or $v\ge1/3$, the absolute first residual is at least one, since $(4v-1)(9v-2)-D=7v(3v-1)\ge0$.

For $0<v\le1/5$, its numerator has magnitude at least $1/25$ and $D\le2$, hence $|E_1|\ge1/50$. For $13/50\le v<1/3$, its numerator is at least $17/1250$ and $D\le D(13/50)=207/500$, again yielding $|E_1|>1/100$.

On the remaining interval $[1/5,13/50]$, the second residual alone is at least $1/100$. Indeed set $v=1/5+3s/50$ with $0\le s\le1$. The numerator of $18D(E_2-1/100)$ is a cubic polynomial in $s$ whose degree-three Bernstein coefficients are
$$
 73/250,\quad153/1250,\quad929/25000,\quad17/1250.
$$
All are positive, so the polynomial is positive throughout the interval. This proves (2), including every degenerate case explicitly excluded earlier. $\square$

## Replay and scope

    python -B p7_gap.py

The script uses Python, SymPy, gmpy2, and the earlier near-order tree enumerator. It verifies the polynomial support identities, rational reconstruction of $w,a_{43}$, exact residual formulas, exceptional-clock values, and interval positivity. It also constructs two distinct rational examples in each class with exact tall-seven condition, and checks two older classical repeated-clock examples. All 37 paid conditions and 48 next-order conditions are checked independently at each fixture (510 exact rational tree evaluations). In the two exact-tall cases the other residual is $1/72$ or $2/81$, as predicted. This is a written algebraic theorem with symbolic replay, not a Lean certificate.

The result does not settle the unrestricted question of whether order-seven weights are in the closure of all seven-stage exact-order-six tableaux. To approach that target, a family must leave both simplifying classes described here.
