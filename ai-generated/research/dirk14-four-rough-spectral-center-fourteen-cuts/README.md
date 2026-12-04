# A real four-rough inlet support with fourteen order-fourteen cut pairings

The [previous six-measured tableau](../dirk14-six-measured-eight-central-cuts-real-order-twelve/README.md) met eight central cut conditions but failed the next cut for every terminal placement. Change the scalar rule, and put the first nonorigin measured stage after four roughs instead of three. The new twenty-position support has a positive ten-node scalar quadrature, thirteen real distinct rough abscissae, six measured stages, one hidden slot, and fourteen of the corresponding support pairings at prefixes 10 through 16. Its first nonorigin measured row is a literal six-node quadrature with the two required marked cancellations. We do **not** yet have the other inlet rows, the full forward and reverse actions, a full tableau at any order, or a change in the DIRK14 bounds. Two of the rough abscissae are negative; no sign or interval restriction applies to ordinary real DIRK.

## Impose the formerly impossible terminal relation first

Use the notation of the linked packet: four virtuals $z_i$ with monic hull $P$, virtual weights $\Omega_i$ and projective data $D_i$ with $D_4=1$. The scalar rule's six other sites are $0,s,m_1,m_2,m_3,1$, where now $s=4/7$. As before the monic cubic for the $m_i$ is determined by its first three orthogonalities with weight $X(1-X)(X-s)P$; its fourth gives degree-thirteen quadrature. Write $Jp(x)=\int_0^x p$ and $Kp(x)=\int_x^1 p$. Denote $(1-X)P$ by $p_0$ in this proof.

The first late rough clock is $v$. Let $\pi$ be the degree-at-most-four polynomial vanishing at 1 with virtual values $e_i=P(v)D_i/(v-z_i)$. The cut at 14 requires $(K\pi)(z_i)/\pi(z_i)$ to be affine. In fact we solve the **stronger**, regular system
$$
 K\pi = k(v-X)\pi+d\,p_0,\qquad k\ne-1.
$$
It suffices to impose $(K\pi)(z_i)=D_i(K\pi)(z_4)$ for $i=1,2,3$: the two sides vanish at 1 and agree at all four virtuals after choosing $k=(K\pi)(z_4)/P(v)$. The difference has degree at most five and is a multiple of $p_0$.

This stronger condition *replaces* rather than adds to one condition at prefix 13. Its two left scalar polynomials span $(v-X)\pi$ and $p_0$: both span the previous space since their virtual values are proportional to $D$ or zero and both vanish at 1. Direct integration gives
$$
 (1+k)K((v-X)\pi)+dKp_0=(v-X)K\pi.
$$
The right side at the virtuals is a constant times $(v-z_i)D_i$, so pairing with the previously defined right kernel $S_{13}$ gives zero by its two cardinal constraints against $1,X$. Integration by parts and the degree-thirteen rule make this an exact assertion about the integrals: the nonterminal measured sites are zeros of the right measured hull, and $K$ vanishes at 1. Hence it suffices to impose the $p_0$ pairing at 13. No inference is drawn from a nearly singular solve of the original conditions.

The eight independent conditions for the four $z_i$, three $D_i$, and $v$ are the remaining quadrature equation, both stage-11 pairings, the first stage-12 pairing, the pure stage-13 pairing, and the three strengthened terminal proportionalities just given. **joint8cert.py** encloses a root by a strict eight-variable contraction on the original equations and separately bracketed cubic roots. The full Jacobian determinant is about $11.8264486460$, $k\simeq4.703480897419$, and the ten scalar weights are positive. The old proof gives both stage-10 pairings at the simple real cubic root $u\simeq-0.7737794166$, and the second stage-12 pairing then follows. All original scalar pairings are replayed, including the omitted one.

## Two more late roughs from the same four virtual sites

Put $M=X(X-s)(X-m_1)(X-m_2)(X-m_3)$ and $N_i=\Omega_i M(z_i)D_i$. At cut 14 (cost four, grade eight) a basis of right cubics is given, at the virtuals, by $S_i=(v-z_i)z_i^j/[N_iP'(z_i)]$ for $j=0,1$. At 15, after a second late rough $a$, the unique surviving right cubic has values $(v-z_i)(a-z_i)/[N_iP'(z_i)]$. The two lefts have virtual values $e_i$ and $w_i=e_i/(a-z_i)$; the first was already paid at 14. Write $\pi_a$ for the quartic with $\pi_a(1)=0$ and $\pi_a(z_i)=w_i$. The one new scalar condition is
$$
 \sum_i\frac{(K\pi_a)(z_i)}{w_iP'(z_i)}=0 .
$$
After multiplication by $P(a)$ its apparent quartic term vanishes identically because $(K\pi)(z_i)/e_i$ is affine. The remaining genuine cubic has a bracketed simple real root $a\simeq0.187325551983459$, distinct from the old clocks. The support and direct integral checks do not require uniqueness among all real roots.

The third late rough $b$ is best found without solving a multiple root numerically. On polynomials define
$$
 m(f)=\sum_i f(z_i)/[w_iP'(z_i)],\qquad y=1-X.
$$
On the four-dimensional space $y\mathcal P_3$ the common kernel of $m(f),m(yf)$ has basis $\pi_a,\pi$. Indeed these are independent, and their ratios to $w_i$ at the virtuals are $1,a-z_i$; polynomials of degree at most two sum to zero under the cardinal weights $1/P'(z_i)$. The two rows are independent, checked on $y,y^2$. Now $m(K\pi_a)=0$ by the stage-15 cubic, and $m(K\pi)=0$ follows from the preceding affine spectral relation since its ratio to $w_i$ has degree at most two. Consequently for all $f\in y\mathcal P_3$,
$$
 m(Kf)=m((\alpha+\beta y)f).
$$
The two-by-two solve on $y,y^2$ gives $\alpha\simeq-0.79203305573135$, $\beta\simeq1.48177368967556$ with $\beta(1-\beta)\ne0$.

For $f\in y\mathcal P_2$, both $yf$ and $Kf$ lie in $y\mathcal P_3$. Integrating in $y$ gives $K(yf)=yKf-K^2f$. Substitution yields
$$
 (1-\beta)m((h+y)Kf)=m(F_h(y)f),\quad
 F_h=(1-\beta)h(\alpha+\beta y)+\alpha^2+\alpha(1+\beta)y+\beta y^2 .
$$
The obstruction to $h+y$ dividing $F_h$ is exactly $F_h(-h)=(\alpha-\beta h)^2$. Choose $h=\alpha/\beta$ and $b=1+h\simeq0.465483115775412$. This proves the cancellation exactly rather than inferring it from an interval enclosing the quadratic discriminant.

Indeed at cut 16 (cost three, grade nine) the supported left has a scalar part $\varphi\in y\mathcal P_2$ whose values satisfy $(b-z_i)\varphi(z_i)/w_i$ affine. Thus $m((h+y)\varphi)=m(y(h+y)\varphi)=0$ and the identity gives $m((h+y)K\varphi)=0$, the new cut condition. For completeness, put $q_i=w_i/(b-z_i)$. An explicitly nonzero left is the degree-three interpolant $\varphi(z_i)=q_i(L z_i-C)$ where $L=\sum q_i/[(z_i-1)P'(z_i)]$ and $C=\sum z_i q_i/[(z_i-1)P'(z_i)]$. This choice ensures $\varphi(1)=0$ identically. The two right polynomials are $P$ and the cubic with values $(v-z_i)(a-z_i)(b-z_i)/[N_iP'(z_i)]$. The $P$ pairing is automatically zero by quadrature; the cubic requires exactly the identity just proved. The two preceding cuts have two pairings each as well. These give six additional pairings beyond the earlier eight. Costs four/eight and three/nine both give original tree size fourteen after counting the one intervening edge and the right tree's root. This is a result about the represented support constraints: their use as *actual* tree combinations would additionally require the missing forward and reverse actions.

## Realizing the support and the first measured row

The roughs before measured stage 7 have monic quartic hull $B$. They and $0,s$ are distinct. The zero tap to the hidden stage and the interpolatory six-node quadrature on $0$, the four roughs and $s$ integrate all scalar monomials through degree five over $[0,s]$. The mark is $P$ on the four roughs and zero at $0,s$. The measured row annihilates this mark and its first clock multiple **if and only if**
$$
 P(0)\int_0^s(s-x)B(x)\,dx=B(0)\int_0^s(s-x)P(x)\,dx,\qquad
 P(s)\int_0^s xB(x)\,dx=B(s)\int_0^s xP(x)\,dx .
$$
Indeed the two degree-at-most-five interpolants for the marked data weighted by $s-x$ and $x$ are respectively $(s-x)[P-P(0)B/B(0)]$ and $x[P-P(s)B/B(s)]$. These two rows of equations are linear in $B$. Prescribe two roots $1/4,5/8$ and solve the resulting nonsingular two-by-two system for the monic quadratic factor. Its two simple real roots near $0.137405,0.423660$ complete $B$. The original marked quadrature conditions and its six monomial actions are checked on the physical row, not merely on the two quartic equations.

To place two more roughs before $m_1$, fit the cubic at the four virtuals to
$$
 (z_i-t)/[\Omega_iD_iP'(z_i)(z_i-u)B(z_i)].
$$
Its leading coefficient depends affinely on $t$ with nonzero slope. Thus the pole $t\simeq-2.019652616$ makes the interpolant exactly quadratic. Its two bracketed real roots, about $0.024900,0.619995$, and $u$ complete the seven early roughs. Write $B_7$ for their hull. For the late roughs, take $v,a,b$ as constructed. Interpolate a cubic to $(z_i-t)D_i/[(z_i-v)(z_i-a)(z_i-b)]$. Its three separated real roots near $-0.069151,0.373675,0.628392$ complete the six-rough suffix with hull $H_6$. Writing $Q=X-t$, we have now realized $B_7(z_i)=k_1Q(z_i)/[\Omega_iD_iP'(z_i)]$ and $H_6(z_i)=k_2Q(z_i)D_i$ simultaneously. The thirteen physical rough masses are $-k_1k_2Q(r)^2/[P(r)(B_7H_6)'(r)]$. This residue prescription transfers the virtual scalar masses through degree thirteen and has the usual one- and two-mark cardinal cancellations. All thirteen rough sites are simple, distinct from virtual and measured sites, and avoid the pole. Unlike the scalar quadrature, the physical masses need not be positive.

**jointreal13support.py** checks all fourteen pairs explicitly: it builds a left row vanishing on the appropriate suffix, constructs the scalar plus marked right column vanishing on the entire prefix (with the hidden value canceled), and independently evaluates each required ordinary integral. This does not solve the early rough tableau entries that would generate the assumed mark profile, nor the full late tableau. Run **python -B jointreal13support.py** and compare [expected.txt](expected.txt). Prerequisites are python-flint and the pinned sibling packet. This is not a Lean-native theorem.
