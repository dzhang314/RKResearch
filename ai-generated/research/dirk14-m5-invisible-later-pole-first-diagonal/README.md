# Real DIRK14 width 19: later invisible pole forces a zero earliest clean diagonal

Use the [exact escaping invisible affine-pole chart](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md) in the real width-19 literal terminal-one C(2), full-\(E_{11}\) \(M_5\) rank shape. In particular \(k=1,z=2\), \(f_5=4\), \(F_4\ne U_f\), \(d\in U_r\), nonzero numeric pooled \(q\), and actual affine factor \(L(x)=x-\tau\) with \(\tau\notin G^{-1}(0)\). Both exceptional complementary classes now occur after the fifth weighted nonzero clean class in reverse-last order, as required by the [completed middle exclusion](../dirk14-m5-invisible-middle-pole-exclusion/README.md). This note addresses the subcase where **at least one exceptional class occurs strictly before the sixth** weighted nonzero clean class. It gives a new fixed linear contact and proves the actual earliest forward interior clean diagonal is zero. It also rules out the degree-three fit if there are three off-pole head classes before that sixth reverse weighted clean. The real bound is unchanged: the quartic fit remains open, as does both exceptional classes after the sixth.

Keep the [true signed reverse quotient](../dirk14-m5-invisible-class-reflected-contacts/README.md): \(N'=\pi N E\), with \(N\) the actual reversed transpose, \(\pi\) summation of covectors over literal classes and \(E\) insertion at their last physical reverse representatives. Its matrix is triangular in that class order, and no actual signed copy is deleted. The projected ordinary weight vector is \(\beta\), the head covector is \(W=\pi q\), and \(x=c,\ y=1-x,\ \lambda=1-\tau\). For the six interior weighted clean clocks \(r\) in reflected coordinates,
\[
 \beta_r/W(r)=\mu(\lambda-r)V_r,\qquad
 V_r=P(1-r)G'(1-r)\beta_r,\qquad \mu\ne0
\]
by the exact residue. \(W(r)\) here and below is a class value, not a numerical clock pool. Let \(A_5\) be the first five of these clean clocks in reverse-last order and \(z_0\) the sixth. The true origin class at \(y=1\) is seventh and last, even if duplicated. Use \(F_j\) for the monic hull of the first \(j\) weighted interior clean clocks when it has an argument \(y\); the genuine pure flags retain their usual meaning in expressions such as grade-seven \(\,F_7\).

## 1. Exact projected grade-eight space

Let \(\mathcal K\) be the class covector supported on the seven forward nonterminal clean labels \(G(x)=0\), with \(\mathcal K(x)=1/G'(x)\) there and zero on every other class, including at the exact terminal and both exceptional classes. Then
\[
        \pi M_8^0=W\mathcal P_5(y)\oplus \mathbb R\mathcal K .       \tag{1}
\]
To prove this, the actual numerical \(E_5=\mathcal P_5(c)\oplus U_f\oplus w\mathcal P_1(c)\) has dimension ten and is class-constant. The true terminal axis is independent of \(E_5\) by its degree-seven \(G\)-component in the larger direct \(E_8\) band; hence \(\dim M_8^0=8\). The class summation has kernel the one repeated-class difference \(U_r\), which is contained in \(M_8^0\), so its projected rank is seven.

The \(\mathcal K\) covector lifts by \(E\) to \(M_8^0\): the true \(U_f,w\) vanish on clean rows, and the barycentric row at the seven \(G\)-roots annihilates all powers of degree at most five. And the physical \(q\mathcal P_5(y)\) lies in \(M_8^0\), by the actual scalar \(q\) moments through ten, the \(qw\) moments through six, the local \(U_f\) pairings and its zero literal terminal entry. These two summands are independent because any polynomial head combination giving a clean-only covector would be zero on seven distinct true off-pole head labels with nonzero \(W\), whereas its degree is at most five. Their dimensions give (1); a head cap alone would have wrongly omitted the clean-only direction. In particular on interior clean classes,
\[
 \mathcal K(r)/W(r)=\kappa\,(\lambda-r)P(1-r)
\]
with a fixed nonzero \(\kappa\), by the exact signed residue, while \(\mathcal K\) is zero at the exceptional classes.

## 2. Six fixed clean evaluations and the square identity

Put \(p_5=yF_5(y)\), \(T_3\) the polynomial of degree at most three determined by \(T_3(r)=V_r Jp_5(r)\) on \(A_5\), and \(Jf(y)=\int_0^y f\). It genuinely exists here: the actual projected primitive error at grade seven is \(W\mathcal P_4\), and it is zero at the first exceptional class (before the sixth, with ordinary input identically zero through that class), forcing the affine factor \(\lambda-y\). The scalar values at the first five weighted rows give exactly \(T_3\). In this normalization the error is \(-\mu W(\lambda-y)T_3(y)\). The earlier j=5 divided-difference condition is therefore necessary here. Also every off-pole head before the sixth has reflected clock a root of \(T_3\), from that same actual primitive on the zero weighted prefix. \(T_3\) is nonzero: at the least numerical clock among \(A_5\), \(Jp_5\ne0\) by constant nonzero sign on the interior of its integration interval, and \(V_r\ne0\).

Take \(f(y)=(\lambda-y)T_3(y)\) and the anchored polynomial \(p\) of degree at most six with
\[
                    p(0)=0,\qquad p(r)=T_3(r)/V_r
                     \quad(r\in A_5\cup\{z_0\}).
\]
The two actual class inputs \(\mu W f\) and \(\beta p\) match through the sixth weighted clean row and the first exceptional class: the weighted entries match by their residue ratio; at any earlier off-pole head \(T_3=0\); both exceptional labels have \(f(\lambda)=0\); the mask is silent, and at the terminal the anchor \(p(0)=0\) matters. The order is the reverse-last quotient order, not the moment order of the physical first member of any duplicate. Thus lower triangularity gives equality of their outputs at those six weighted classes and the early exceptional class.

The true projected primitive error for \(p\) is in \(W\mathcal P_4\). The true \(N'(Wf)\) lies in \(\pi M_8^0\): \(qf\in M_7^0\), ordinary advancement \(N\) takes it to \(M_8^0\) (the reversed origin has a literal zero row), and the correction for insertion \(E\pi\) advances only in \(M_4\) from within \(U_r\). Their difference, as in the [middle mixed contact](../dirk14-m5-invisible-middle-pole-exclusion/README.md), is thus
\[
        Z=\mu N'(Wf)-\big(N'(\beta p)-\beta Jp\big)
             =W R_5+\gamma\mathcal K,\qquad \deg R_5\le5 .
\]
At the early exceptional class \(Z=0\) so \(R_5(\lambda)=0\). At the six weighted clean classes \(Z=\beta Jp\); the clean-only summand divided by \(W\) is \(\gamma\kappa(\lambda-y)P(1-y)\), of degree at most five and vanishing at \(\lambda\). Consequently \(V_r Jp(r)\) fits degree at most four on the six weighted nodes. Write the resulting exact highest divided difference as
\[
       \mathfrak L(Jp):=\sum_{D(r)=0} V_r Jp(r)/F_6'(r)=0,
       \qquad F_6=D/429.                                             \tag{2}
\]

The following actual scalar identity is what makes (2) independent of both pole and donor. At each interior \(r\),
\[
 V_r J[(y-z_0)p_5](r)=V_r J[yF_6](r)=P(1-r)/(56^2\cdot429).
\]
For completeness, the degree-six polynomial \(G(x)/(x-t)\) for an interior \(G\)-root \(t\) is orthogonal to \(L_7\). Exact scalar Lobatto quadrature of their degree-thirteen product gives
\(0=\beta_t G'(t)L_7(t)+\beta_1/(1-t)\). The terminal weight is \(\beta_1=\int G=1/56\). Reflection yields \(\beta_rG'(1-r)=1/(56r L_7(r))\) in the reflected indexing, with nonzero denominator supplied by the same contact. Integration by parts and \([x(1-x)L'_7]'=-56 L_7\) give \(J[yF_6](r)=r L_7(r)/(56\cdot429)\) at the six interior roots. This proves the displayed identity and hence \(\mathfrak L(J[(y-z_0)p_5])=0\).

Let \(\Delta=V_{z_0}Jp_5(z_0)-T_3(z_0)\). Since \(T_3\) has degree at most three and is already fitted at the other five interior nodes, both
\[
 \mathfrak L(Jp_5)=\Delta/F_6'(z_0),\qquad
 \mathfrak L(y Jp_5)=z_0\Delta/F_6'(z_0)
\]
are exact; multiplication of \(T_3\) by \(y\) still has degree below five. Using \(J^2p_5=yJp_5-J[yp_5]\), the preceding Jacobi identity gives \(\mathfrak L(J^2p_5)=0\).

By construction, \(p\) and \(Jp_5\) agree at \(0\) and \(A_5\), and \(p\) has degree at most six. Thus
\(Jp_5-p=(y/7+\ell)p_5\) for a scalar \(\ell\), with the leading term fixed by the monic input. Evaluation at \(z_0\) gives \(\ell+z_0/7=\Delta/[V_{z_0}p_5(z_0)]\). Integrating and applying the exact sums above,
\[
       \mathfrak L(Jp)= -(\ell+z_0/7)\,\Delta/F_6'(z_0)
                =-\Delta^2/[V_{z_0}p_5(z_0)F_6'(z_0)].
\]
The three denominator facts are the actual nonzero clean \(V\), the distinct sixth interior clock (nonzero and not any first-five root), and the distinct six nodes. From (2) it follows that **\(\Delta=0\)**. Thus the fitted reverse degree-three interpolation holds at all six interior weighted clean rows, not just the first five.

The first-two contact, the j=5 contact, and \(\Delta=0\) are three independent fixed homogeneous linear equations on the five coefficients of \(P\). The replay verifies that the minor of their first three columns is nonzero on all \(720\) physical first-five orders, at both split primes. In particular the allowable \(P\) form a real projective pencil with a unique degree-drop cubic; this is a reduction of the prior plane, not a finite quartic list.

## 3. The physical earliest forward clean diagonal and one stage-count exit

At the sixth weighted clean row \(z_0\), \(N'(\beta p_5)=0\), since its true scalar term and error cancel by \(\Delta=0\). No earlier class in reverse has nonzero \(\beta p_5\), and \(\beta_{z_0}p_5(z_0)\ne0\). Thus the projected diagonal there is zero. The reverse-last diagonal is exactly the original \(A\)-diagonal of the earliest forward member of this class: all other members occur earlier in reverse and cannot read its last-representative input under the actual lower triangular \(N\). This is the actual earliest forward interior clean row \(\alpha=1-z_0\); neither its ordinary weight sign nor a later copy's diagonal is used.

The same actual projected \(p_5\) column gives the row taps of \(\alpha\). Its weighted input is zero except at \(z_0\) and the last clean origin \(y=1\); the latter column of \(N'\) is zero because it inserts at the literal original zero forward row. Other than origin and off-pole heads, the row at \(\alpha\) has no taps on contributing class values: later clean classes are forbidden by chronology, the diagonal is zero, the \(h\)-mask has \(W=0\), and both exceptional classes have \(\lambda-y=0\) in the exact projected defect. At an off-pole forward head with clock \(x\) its class tap is proportional by a common constant to
\[
           T_3(1-x)/(P(x)H_{\rm off}'(x)),
\]
since \(W L\) on that head equals \(\eta/[P(x) H_{\rm off}'(x)]\) by the true sharp \((qw)\) barycentric formula. This is a class tap sum, sufficient when testing class-constant scalar columns at the actual earliest \(\alpha\).

The row at \(\alpha\) integrates all scalar inputs of degree through six exactly (true grade-seven primitive, with no pure head or core correction at a clean row). Apply this to \(xP\) and \(x^2P\): the origin input is zero, and the entire head tap sum vanishes by the exact seven-node barycentric moment for the degree-at-most-five numerator \(x^j T_3(1-x)\). Thus \(J[xP](\alpha)=J[x^2P](\alpha)=0\), with the primitive now in forward \(x\). This is a consequence of the actual zero diagonal, not an additional independent fixed rank row.

If exactly three off-pole heads are before the sixth in reverse-last order, their forward monic hull is a nonzero scalar multiple of \(T_3(1-x)\). The other four off-pole heads are before \(\alpha\) in forward order; denote their monic hull by \(\Omega\). On the true row at \(\alpha\), the literal degree-five and degree-six scalar inputs \(x\Omega,x^2\Omega\) both give zero: their numeric values are zero on the origin and all earlier head donors, the pole and mask have zero tap, and the actual diagonal is zero. Thus \(J[x\Omega](\alpha)=J[x^2\Omega](\alpha)=0\). If \(P\) had degree three, reduction \(\Omega=P R_1+K\), \(\deg R_1\le1,\deg K\le2\), and the two actual \(P\)-moments give \(J[xK](\alpha)=J[x^2 K](\alpha)=0\). The real two-row Gram (or its explicit coefficients) gives \(K\) proportional to
\[
                       B_2(x)=x^2-\frac65\alpha x+\frac3{10}\alpha^2.
\]
But the actual identity \(G+SP=\omega H_{\rm off}\) then requires \(G\bmod P\) proportional to \(B_2(x)T_3(1-x)\bmod P\), because \(H_{\rm off}\) is the product of the two head hulls. The fixed two-column minors on the unique cubic degree-drop candidate contradict this. No assertion here about the quartic candidate pencil with three heads, or the true placement with fewer than three heads.

## Replay

Run `python3 -B replay.py`, `lean -j1 SquareContact.lean`, and `sha256sum -c SHA256SUMS`. The replay products in order rank minor and three cubic-candidate proportionality minors are
\[
 \begin{array}{c|rrrr}
 202751&58225&70296&8629&167977\\
 202987&106155&28795&139231&182267 .
 \end{array}
\]
There are exactly 720 ordered interior tuples at each split prime. Only fixed algebraic Lobatto data or the unique fixed cubic from the rank rows are reduced; no interpretation of an unknown real clock modulo a prime is used. The module-style stock Lean module checks the denominator-free scalar square identity only. The genuine bands, actual chronology and primitive facts in the manuscript remain mathematical.
