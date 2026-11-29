# Universal cubic pure rank two for fourteen explicit stages of order ten

Over **every characteristic-zero field**, any strict fourteen-stage rooted order-ten tableau satisfies
$$
                                \dim F_3=2 .
$$
This is about the actual physical cubic pure space. It does **not** exclude all fourteen-stage tableaux: the cubic-rank-two, zero-weight cases remain. The real stage interval is unchanged at **14–15**.

The full-live rank follows from the [equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md). The [one-zero](../erk10-one-zero-visible-cubic-rank/README.md), [two-through-four](../erk10-two-through-four-zero-cubic-rank/README.md) and [sparse census](../erk10-sparse-cubic-rank/README.md) exclude $f_3=3$ through five zero weights and restrict higher zero counts to precisely the following exceptions. At $z=6$, six regular live sites are point exact through five at the six Lobatto clocks, together with two additional live carriers of the same clock $\theta=c_{13}\ne1$, with opposite weights and the same cubic-pure values, one being physical 13. Their opposition is the actual $h$, so they match on $E_7$. At $z=8$, the six Lobatto stages are the only live sites and are all point exact through five; at $z=7$ an actual rooted triangular transfer gives $z=8$ with the same $f_3=3$. The [eight-zero multiclock result](../erk10-eight-zero-cubic-multiclock/README.md) already excludes the latter case unless $h$ has one clock. We close both remaining singleton configurations below. Write $H=XL_4$, $L_4=42X^4-84X^3+56X^2-14X+1$. The nonzero reflected Lobatto clocks are the roots of $(X-1)L_4$ by $L_4(1-X)=L_4(X)$.

## The matched pair and the seven-coordinate pure space

Throughout assume $f_3=3$. The actual $F_4=F_3+CF_3$ and $F_5=F_3+CF_3+C^2F_3$ imply $E_5$ and $E_3$ have **identical spaces of readings on every fixed clock fibre**. In the $z=8$ singleton case, on the full $\theta$ fibre the only $E_5$ annihilating row is the genuine $h$, by [uniqueness of the clock eigenline](../erk10-full-row-clock-rigidity/README.md#a-unique-possible-clock-eigenline). Thus this local $E_3$ is the hyperplane $\ker h$. It is a coordinatewise unital subalgebra: two restricted $E_3$ inputs extend to original $E_3$, and $h$ kills their old product of grade at most six. Any codimension-one unital subalgebra of $K^n$ is equality of exactly two coordinates. Indeed remove any pivot $i$ of the defining nonzero row; the remaining coordinates give an isomorphism to $K^{n-1}$ as vector spaces. The removed coordinate is a unital multiplicative linear functional on $K^{n-1}$: each coordinate idempotent has image 0 or 1, the images are pairwise orthogonal, and they sum to 1. It is exactly one coordinate reading. Hence $h$ is proportional to the opposition of physical 13 and exactly one other stage $g$. Only one true live site is at $\theta$, so $g$ is an earlier zero-weight site. It is point exact through five because it matches 13 on all $E_7$. The $z=6$ case already has a matched pair of two genuinely live stages, at $j<13$ and 13; do not turn either original weight into zero.

Write $v=hA$ in old row coordinates, with $v_{13}=v_{14}=0$ by strictness and $h_{14}=0$. The actual flags are $V_2=\langle h,v\rangle$, $V_3=\langle h,v,Cv\rangle$. In **both cases** represent the all-physical pure $F_3,F_4,F_5$ by seven exceptional readings, injectively:
* At $z=8$ omit the six regular live sites and the $E_7$-matched, point-exact ghost $g$; the seven exceptional readings are the other seven physical ghosts.
* At $z=6$ omit the six regular live sites and replace the two equal physical carrier readings by one **evaluation slot** of clock $\theta$. The seven readings are this slot and all six physical ghosts. The effective coefficient of $v$ on the pair is its **sum** $v_j+v_{13}=v_j$.

Write $w$ for $v$ on these seven exceptional readings with that sum convention. Then $F_5$ is precisely $\operatorname{Ann}(w,Cw)$ there. Both conditions follow from actual $V_3$. They are independent: at $z=8$ any relation on the seven omitted-elsewhere physical slots would extend a combination of $v,Cv$ supported on the six regular live sites and $g$. Among those seven, with six different clock labels and the one duplicate of 13, annihilation of $\mathcal P_5$ allows only the pair opposition $h$. At $z=6$ a relation on the seven evaluation slots first has at most an opposition on the physical pair; subtract its multiple of $h$ and the remaining row, supported on six different regular clocks and annihilating $\mathcal P_5$, is zero. Either event would contradict the independent basis $h,v,Cv$. Dimension $f_5=5$ proves equality.

If $q$ is the number of distinct active $w$ labels on those seven slots, then $q\ge2$. Members of $F_3$ annihilate $w\mathcal P_3$, since their products by $1,C,C^2$ are in $F_5$. If $q\le4$ each individual local $w$ pool of each $F_3$ member vanishes, and then so do all the pools of every member of $F_5=F_3\mathcal P_2$. This puts $5\le7-q$, leaving only $q=2$ and the entire local-pool-zero space. Such an $F_5$ is invariant under the actual clock, even when pulling back the equal carrier pair at $z=6$, contrary to its outgoing gain against $f_6=7$. Thus $q\ge5$. Now $F_3=\operatorname{Ann}(w\mathcal P_3)$ on the seven slots by dimension $7-4=3$. **Each ordinary zero-weight ghost among these slots with $v_i=0$ therefore has its individual indicator in the true old $F_3$.** This holds even at coinciding clocks. No individual coordinate axis is inferred for a combined carrier-pair slot, and physical $g$ in the $z=8$ regular set is not deleted by this step.

## A tested reversed bank, not a reversed order assumption

Delete only those true individual ghost axes from the reverse **linear bank**. On the retained set $J$ in reverse chronology take $D_i=b_i$ at live sites, any nonzero $D_i$ at retained ghosts, $\ell=D^{-1}b$, $Y=1-C$, and $M=D^{-1}A_{JJ}^{\mathsf T}D$. The ordinary weighted rows used below are regarded as columns after reversal. The base and successive true primitive errors satisfy
$$
 M\ell=Y\ell,\qquad M(Y^k\ell)-Y^{k+1}\ell/(k+1)\in D^{-1}V_k
                         \quad(k=1,2,3).
$$
These are the actual old identities $bA=bY$ and $bY^k A-bY^{k+1}/(k+1)\in V_k$ by grade-nine integration by parts. The first error $u=D^{-1}h/2$ is nonzero at old 13. The unary moves on $D^{-1}V_1,D^{-1}V_2$ likewise hold with this strict $M$. All source rows are zero on the removed axes because these were in $E_3$; also $b$ is zero there. No missing full-matrix term or nonlinear reverse square is assumed.

At $z=8$ the earlier physical matched ghost $g$ occurs **after** 13 in reverse chronology. Apply the invertible reverse lower-triangular coordinate change $(Tz)_g=z_{13}-(u_{13}/u_g)z_g$, identity elsewhere. Both old clocks agree so $T$ commutes with $Y$. It changes $\ell_g=0$ to 1 and $u_g$ to zero. Use $TMT^{-1},T\ell,Tu$, retaining all preceding linear identities. Its true six live sites and this one extra regular slot have $\ell=1$; the other retained ghosts have $\ell=0$, $u=0$ and nonzero $D^{-1}v$ there. At $z=6$ no such shear is applied: both true live carriers actually have $\ell=1$ and the same $u$ because $h$ is proportional to their opposition and their weights oppose. All six regular live slots have $\ell=1$ and $u=0$; the other retained ghosts have $\ell=u=0$, $D^{-1}v\ne0$.

Normalize the actual reflected clock by nonzero $t=1-c_{13}$ and the strict matrix by $t$; from now on $y=Y/t$ and $M$ denotes the correspondingly scaled matrix (after the possible shear). Let $s$ be $u$ normalized to 1 at 13, and put $r=Ms$. Thus $s=1$ precisely on physical 13, and at $z=6$ also the earlier live peer $j$; $r$ is a nonzero scalar times normalized $v$ and vanishes at old 13 and 14. At $z=8$ the changed $r_g$ need not be zero; it is not assumed to equal its former read. Every retained $\ell=0$ coordinate has $r\ne0$. The six required tested relations reduce to
$$
 M\ell=y\ell,\quad M(y\ell)=y^2\ell/2-s/2,\quad
 M(y^2\ell)=y^3\ell/3-s/3+B r,\quad
 M(y^3\ell)=y^4\ell/4-s/4+(a_0+a_1 y)r,\quad
 Ms=r,\quad Mr=(b_0+b_1 y)r .
$$
The coefficients of $s$ in the powers are fixed at 13 by $y_{13}=1$ and its sole predecessor 14 having $y_{14}=0$; this also kills the possible $s$ term in $Mr$. The remaining coefficients are global field constants from the actual flag spans.

If the extra $z=6$ carrier $j$ has $r_j=0$, its state $(y,\ell,s,r)$ is identical to 13 and can be omitted **in these six tested linear relations**: transfer every later input coefficient from that column to the earlier 13, since all tested input values agree, and keep all other retained numerical data. This does not assert the two full physical tableau rows are duplicates. Otherwise keep that carrier, with $y_j=\ell_j=s_j=1$, $r_j\ne0$. After this possible deletion, every post-13 row is one of:
1. a regular noncarrier with $\ell=1,s=0$, at a nonzero reflected Lobatto clock divided by $t$, with all such noncarrier clocks mutually distinct;
2. a rough ghost with $\ell=s=0,r\ne0$;
3. the optional single extra carrier with $\ell=s=1,y=1,r\ne0$.

For $z=8$ it is the regular noncarrier $g$ that replaces the 13 label among the five distinct regular noncarrier clocks. At $z=6$ the six actual regular Lobatto sites are separate from the additional carrier pair, even if one numerical label coincides with it. Thus the stated mutual distinctness is exactly for **regular noncarriers**, not for all retained physical rows. Old 14 is the initial $y=0,\ell=1,s=r=0$ slot and is not a noncarrier for this count.

## A five-row obstruction with a missing base and an optional equal carrier

The first post-13 slot must be regular: in type 2 or 3 the quadratic right side there is zero, so the sole nonzero-clock tap $a$ to 13 is zero and $r=a=0$, contradiction. Call its clock $p\ne0$. It has $r_p=p^2/2$, giving $B=1-2p/3$. The next slot must also be regular: for a type 2 or 3 row, the taps $a,b$ to 13 and $p$ obey $a+pb=0$, $(2p/3)a+p^2b=0$, so again $r=a=0$. Call its clock $q\ne0,p$. The genuine quadratic and cubic equations give
$$
        r_q=q^2(3p-2q)/(2p),\qquad A_{q,p}=q^2(q-p)/p^2 .
$$
Here and below $A_{i,k}$ in this head means the **normalized reversed strict bank**, not a new claim about original physical column indices. $r_q\ne0$ since $(Mr)_q=A_{q,p}r_p\ne0$ and $Mr$ is an affine multiple of $r$. Put $d=3p-2q\ne0$. Calibration gives
$$
 Mr=\frac p d(y-p)r,\quad
 a_0=-\frac{4p^3-3p^2q-6p+4q}{2d},\qquad
 a_1=\frac{p(p-q)}{2d}.
$$
The two latter coefficients follow by evaluating the true cubic-power advance at $p,q$; $r_p r_q(q-p)\ne0$.

At the fifth retained row, let $y$ be its actual normalized clock, $a,b,c$ its taps to 13, $p,q$. Here $r=a$, since any additional carrier is either not yet reached or is this row. Set $L=1$ for type 1 and $L=0$ for types 2 and 3. The latter share zero *target polynomial part after subtracting 13's calibration*: for type 2 both base and carrier flag vanish, for type 3 their contributions cancel because $y=1$. The four true power/advance equations on $(a,b,c)$ have coefficient matrix
$$
 M_*=
 \begin{pmatrix}
 2&2p&2q\\
 2p&3p^2&3q^2\\
 2p[4p^2-3pq-(p-q)y]&4d p^3&4d q^3\\
 -2p^2(y-p)&p^3d&q^2d^2
 \end{pmatrix},
 \qquad
 M_*(a,b,c)^{\mathsf T}=L(y^2,y^3,d y^4,0)^{\mathsf T}.
$$
For $L=1$ the four-by-four augmented determinant is
$$
             -12p^3q\, y^2(y-p)(p-q)d(y-q)^2 .
$$
Nonzero, distinct regular noncarrier clocks $p,q,y$ make this impossible. For $L=0$ the true nonzero $r=a$ requires all three-row minors to vanish. The first three rows, and rows $1,2,4$, after dividing by $4p^2q(p-q)\ne0$, give respectively
$$
      -5pq+3py+4q^2-3qy=0,\qquad pq+3py-2q^2=0 .
$$
Their difference gives $y=2(q-p)$; back substitution gives $d(q-2p)=0$, so $q=2p$. Both $tp,tq$ are actual nonzero reflected Lobatto clocks of the **two preceding regular noncarriers**; those clocks never double. For $B(X)=(X-1)L_4(X)$ this follows from the integer identity
$$
 16(29764896X^4-33614784X^3+12172160X^2-1530620X+52189)B(X)
 +(-14882448X^4+39131064X^3-35017780X^2+11615870X-846647)B(2X)
 =11623 .
$$
This includes the possible unscaled reflected regular value 1; only the literal terminal reflected zero is omitted. There are at least five retained slots, so both sparse cases are impossible. This finishes the universal physical $f_3=2$ theorem.

The [standalone exact replay](replay.py) reconstructs the head coefficients, the two minors, the full augmented determinant and the six-node no-doubling identity. The [portable ring receipt](../../lean/RKCert/ReviewedNative/ERK10UniversalCubicRank.lean) checks the same displayed polynomial identities over commutative rings. The original graded RK-to-bank deduction remains mathematical, not a native end-to-end tableau proof.
