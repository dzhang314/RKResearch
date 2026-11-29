# A strict two-clock invariant linear room permits at most four numerical clocks

Over any characteristic-zero field this is a lower-triangular linear-stage obstruction. It needs no positivity, nonzero quadrature weights at the intermediate stages, or reverse nonlinear square. Its application excludes **exactly two live outgoing-defect clocks** for a single dirty quadratic stage among two zero output weights. It does not exclude the remaining large-support single-dirty cases.

## 1. Linear hypotheses

Let $M$ be strictly lower triangular in actual processing order, $y=M1$ the numerical clocks, $u=My-y^2/2$. The origin is the first row, $y=u=0$; the second row has nonzero clock $a$ and hence $u_a=-a^2/2\ne0$. Suppose there is a two-dimensional clock-invariant $W_2=\langle u,yu,Mu\rangle$ with **two distinct** supported clock labels. Thus there is one localized line on each of the clocks $a,b$. Here $b$ names **the second clock value**, not an RK output weight; it may equal zero. Suppose
$$
 My^2-y^3/3\in W_2,\qquad
 My^3-y^4/4\in W_3=W_2+M W_2,\qquad \dim W_3\le3 .
$$
Then the sequence $y$ has at most four distinct numerical clock labels. No assumption says all rows at either marked clock have the same amplitude or that different physical rows have different clocks.

Use the two columns $S_a,S_b$ on the separate lines, normalized to read $1$ at the first nonzero site on each line. At any other site of the corresponding clock they may have **arbitrary** readings including zero. Elsewhere they vanish. Write $u=u_a S_a+u_b S_b$. Here the index on $u_a,u_b$ denotes the first reading on the corresponding line. Since $Mu$ has zero at the first $a$ site, it vanishes on the entire $a$ line and is a multiple of $S_b$ alone. Thus the only possible direction of $M W_2$ modulo $W_2$ is $M S_b$, because $u_a\ne0$. There is a scalar $\gamma$ for which
$$
       M(y^3-\gamma S_b)-y^4/4\in W_2.
$$
Before the first true $S_b$ site, all $a$ sites have their original reading 1; all other rows have clock zero and zero input profiles. Inductively, $Mu=0$ on such a row forces the sum of its incoming coefficients to earlier $a$ rows to vanish, since those all have $u=u_a\ne0$. The quadratic identity then gives $u_i=-y_i^2/2$; off the $a$ line the seed is zero, forcing $y_i=0$, and on that line it forces the initial reading. Zero-clock unmarked inputs vanish, also if the second marked clock is zero but its first nonzero reading is not yet present. Thus before the first $b$ reading the four-column bank below has just one nonzero input state.

## 2. The first third state; no fictitious stage replacement

For each row use the four numerical **input** coordinates and their actual outputs
$$
 K_i=(y_i,y_i^2,u_i,y_i^3-\gamma(S_b)_i),\qquad J_i=(MK)_i .
$$
For $S_a=S_b=0$ write $K(x,0)=(x,x^2,0,x^3)$ and $J(x,0)=(x^2/2,x^3/3,0,x^4/4)$. At either marked clock both $K$ and $J$ are affine functions of that site's one amplitude by the genuine room hypotheses. Let $K_a,K_b$ and $J_a,J_b$ be the actual first marked states (each normalized to 1). Both first outputs lie in the span of the first two inputs by strictness and the preceding initial scan.

If no new nonzero clock or nontrivial state at a nonzero label ever occurs, the numerical bound holds. Otherwise take the first nonzero clock $c$ at an unmarked new label, or at an existing nonzero marked label with amplitude $s\ne1$, whichever first. Before this cut the input states lie in $\langle K_a,K_b\rangle$. If $b=0$, later amplitudes at clock zero cause no exception: $K(0,s)=sK_b$ and $J(0,s)=sJ_b$. At an ordinary new $c$ the numerical input/output pair is $(K(c,0),J(c,0))$. At a repeated marked $c$ subtract $s$ times the first marked pair and divide by $1-s$; this gives exactly the same synthetic pair. Its output belongs to the span of **earlier actual inputs**, since the actual current and first-marked outputs do. Its input also generates the same extension of that span as the actual current input. We do not delete physical stages, invert a zero amplitude, or apply a noncausal shear. In all cases $c\ne0$ and
$$
                          J(c,0)\in\langle K_a,K_b\rangle .
$$

The first three coordinates of $K_a,K_b,K(c,0)$ have rank **three**.

* If $b\ne0$, interpolate $U(X)=mX+nX^2$ with $U(a)=u_a,U(b)=u_b$, possible since $a,b$ are distinct and nonzero. On $K_a,K_b$ their third coordinate is $m$ times their first plus $n$ times their second. On $J(c,0)$ this says $JU(c)=mc^2/2+nc^3/3=0$. Hence $n\ne0$ (else $m=0$ against $u_a\ne0$), and $U(c)=nc^2/3\ne0$. The third coordinate of $K(c,0)$ is zero instead; the first two marked coordinates already have rank two.
* If the **clock** $b=0$, its first nonzero marked state must have $u_b\ne0$. Otherwise its quadratic equation, using previous $a$ readings and zeros only, forces its aggregate tap to $a$ to vanish. Then $Mu$ there also vanishes. All of $u,yu,Mu$ would vanish there, impossible for the first nonzero reading in $W_2$. The first two coordinates of $K_b$ vanish. Thus the first two of $J(c,0)$ are proportional to $(a,a^2)$, giving $c=3a/2\ne a$. The two distinct nonzero polynomial states $a,c$ and the separate nonzero third coordinate of $K_b$ give rank three.

## 3. Exact global lock

Choose the unique four-coordinate linear functional which kills these three input states and has fourth coefficient 1. Its value on any input is
$$
                      f_i=D(y_i)-D(a)(S_a)_i-D(b)(S_b)_i ,
$$
where $D$ is monic cubic with $D(0)=0$. Its values at the first marked states fixed the displayed coefficients. At the third synthetic input, $D(c)=0$. On the outputs its polynomial part is $JD$: this follows from the specified four outputs modulo $W_2$, the third having zero polynomial part. The two first outputs and $J(c,0)$ are already in the span of $K_a,K_b$. Therefore $JD(c)=0$ and, on **every actual row**,
$$
                    (Mf)_i=JD(y_i)-JD(a)(S_a)_i-JD(b)(S_b)_i .
$$
The two scalar conditions at $c\ne0$ force
$$
                D(X)=X(X-c)(X-c/2),\qquad JD(X)=X^2(X-c)^2/4 .
$$

If $f$ has a first nonzero entry, strictness makes $Mf$ zero there. At an unmarked site this forces $y_i=0$ or $c$, hence $D(y_i)=0$. At a marked site of clock $d\in\{a,b\}$ it forces $(1-S_d)JD(d)=0$: either the amplitude is 1 or $d=0,c$ and $D(d)=0$. It gives $f_i=0$ in every case, contradiction. Thus $f=0$, and the same identity now puts **every** unmarked clock in $\{0,c\}$. The full physical clock set is contained in $\{0,a,b,c\}$. The [stock Lean arithmetic](../../lean/RKCert/ReviewedNative/ERK10InvariantTwoClockLinearCap.lean) checks the scalar pivot and both cubic/primitive factorizations over commutative rings; the stage, field and earliest-index deductions are mathematical.

## 4. Two-zero single-dirty application

Suppose $b_2=0$ and old $2$ is the only quadratic defect of a hypothetical fourteen-stage rooted order-ten tableau with exactly two zero weights. By the [quartic kernel/head](../erk10-two-invisible-quartic-kernel/README.md), $r=Ae_2$ has at least three physically distinct active clocks, $r_2=0$, and $F_4=\langle e_2,r,Cr\rangle$. If precisely two **live** labels $\alpha,\beta$ support $r$, its only other active clock is unique to the other ghost $g$. The origin cannot be that stage, since $r_1=0$. Thus $(C-\alpha)(C-\beta)r$ is a nonzero multiple of its coordinate indicator $e_g$; this is an actual old **grade-five** pure column. Both ghost axes are therefore in $E_5$ without an assumption on the reverse seed.

Every $V_3=\operatorname{Ann}(E_5)$ row annihilates both ghosts. On the actual live reverse $M$, $y=1-c$, the standard [linear rooms and primitive tests](../ERK10-SINGLE-INVISIBLE-GHOST.md#2-the-true-linear-reverse-rooms-with-the-square-exposed) apply unchanged: $W_1=Ku$ for $u=My-y^2/2$, $W_2=W_1+yW_1+M W_1$, $W_3=W_2+y W_2+M W_2$, with respective dimensions $1,2,3$. In particular $My^2-y^3/3\in W_2$, $My^3-y^4/4\in W_3$, and $W_3$ is not clock-invariant by the linked linear Hermite bound. These are genuine grade-five-or-lower ghost-axis tests: at power three the old row defect annihilates $E_5$ and hence the two individual ghost coordinates. Polynomial separation for its linear Hermite step uses only the ordinary live moments. No genuine square of $u$ is required here.

Write $r$ also for its live restriction. $r\in W_2$, $Cr\in W_3$ by their original pure grades three and four. If $u$ has two or more active labels then $W_2=u\mathcal P_1$. As $r$ is affine times $u$, its two-label support implies $u$ has at most three labels. Exactly three would give $W_3=u\mathcal P_2$ invariant, contradiction. At two labels $W_2=r\mathcal P_1$ by the nonzero readings of $r$ on both blocks. If $u$ has one label, $u,r$ are independent and span $W_2$. Unless $u$ lies in $r\mathcal P_1$, the three independent columns $u,r,Cr$ span $W_3$ and make it invariant (the $u$ line is eigen and the other two span a clock-stable plane). Thus in this case also $W_2=r\mathcal P_1$. The two marks in §§1–3 are the **reflected** versions of these two physical live clocks. At old 13, the first nonorigin reverse site, $y_{13}\ne0$ and $u_{13}=-y_{13}^2/2$. Every hypothesis of the linear cap is now paid. It gives at most four distinct live forward clocks, against the ordinary degree-nine moment floor (even the unanchored five-site floor suffices). Therefore two live $r$ labels are impossible over all characteristic-zero fields.

Together with the earlier definite exits, any remaining ordered-field single-dirty, two-zero tableau must have **at least three** live $r$ labels and either have a zero-weight origin or a nonzero asymptotic row reading $h_g$ at the other internal ghost. This is not a full exclusion of those possibilities or an unrestricted fifteen-stage minimum.
