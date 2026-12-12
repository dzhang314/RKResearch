# Complete five-clock exclusion in the seven-weight Gaussian edge

**Theorem.** Consider the [normalized seven-pair real DIRK14 chart](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-first-three-live/README.md) of width twenty and ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\). Suppose there are seven ordinary nonzero output weights and the tableau belongs to either of the two remaining noninvariant cases: no weighted exterior singleton, or one weighted exterior singleton with the literal first row in the unweighted dirty origin pair. Let \(U=F_6^0\) be the true four-dimensional mask in the five literal exterior ghost axes \(K\). Its annihilator \(\alpha\) on \(K\) cannot have five distinct support clocks. The four-clock noninvariant case, other weight counts, and the unrestricted stage question are not resolved here.

## 1. The three actual live heads determine the mask cut on their prefix

The parent result gives nonzero sixth heads at the first three distinct proper retained debuts. Call those clocks \(a_1,a_2,a_3\), with head values \(h_i\ne0\); call the fourth and fifth distinct proper debuts \(d,e\), with head values \(h_d,h_e\) not assumed nonzero. All are distinct proper Gaussian nodes. The chronological order among the first three does not enter the equations below. On the retained rows the actual projection omits the five ghost axes; use \(Q_K\) for the actual projection *onto* those axes. No dirty pair completes strictly before the fourth proper debut. We use the paid grades \(F_6=U+\mathbb R h\), \(F_7=K+h\mathcal P_1(C)\), \(AF_j\subset F_{j+1}\), and the true scalar discrepancy \(A p(c)-Jp(c)\in F_{j+1}\) for \(\deg p\le j\), where \(Jp(x)=\int_0^x p\).

Use marked inputs \(p(c)+\gamma h\) with \(p\in x\mathcal P_5\) and \(p(a_i)+\gamma h_i=0\) for all three first debuts. Their true degree-six cut is \(\alpha(Q_K(p(c)+\gamma h))=0\): it is equivalent to the omitted ghost input belonging to \(U\). Once cut, the compensated actual input is zero throughout the prefix through the first three proper debuts, and its discrepancy from \(Jp(c)\) is in \(F_7\). Therefore the three values \(Jp(a_i)\) must lie in the span of \((h_i)\) and \((a_i h_i)\).

This necessary condition is also sufficient for the cut on the marked input space just specified. On the subspace of scalar inputs \(x\prod_i(x-a_i)\mathcal P_2\) the three primitive values are independent, since a kernel primitive would have four distinct double roots in degree at most seven. Thus the single linear condition defined by the two-dimensional span is nonzero. The cut is also nonzero (otherwise that same scalar subspace would have rank at most two), and its kernel is contained in the kernel of the necessary condition. Their codimension is one, so the kernels agree.

For each \(i\), let \(f_i\in x\prod_j(x-a_j)\mathcal P_2\) have primitive values \(Jf_i(a_j)=\delta_{ij}\). Let \(m_i\in x\mathcal P_5\) have \(m_i(a_j)=-\delta_{ij}\) and \(Jm_i(a_j)=0\). Existence and uniqueness of both are the preceding double-root calculation for the respective square interpolation problems. Use the actual head values to define
\[
 \phi=\sum_i h_i f_i,\qquad
 \psi=\sum_i a_i h_i f_i,\qquad
 p_0=\sum_i h_i m_i.
\]
Then \(\phi(c),\psi(c),p_0(c)+h\) satisfy the cut. For these inputs the negative of the projected discrepancy after full ghost clearing is \(h\) times, respectively, \(1,x,0\). Indeed these are its two-clock affine interpolations on the three first debuts, where the compensated true output is zero.

## 2. The actual fourth equations and the fifth scalar eliminant

Since there has been no pair completion before \(d\), the strict physical prefix into that row is zero on all three compensated inputs. Let \(\delta=A_{dd}\) at this actual row, and put \(\chi=\psi-d\phi\), \(F=\phi(d)\), \(L=\chi(d)\), \(I=J\chi(d)\). Then
\[
 \delta F=J\phi(d)-h_d,\qquad
 \delta L=I,\qquad
 \delta[p_0(d)+h_d]=Jp_0(d).
 \tag{1}
\]
In particular,
\[
 [J\phi(d)-h_d][p_0(d)+h_d]-Jp_0(d)F=0.
 \tag{2}
\]
This is a monic quadratic up to sign in \(h_d\), with coefficients polynomial in the first three heads.

We use two genuine fifth scalar probes before any claim about possible intervening completions. Set
\[
 P=x\prod_{r\in\{a_1,a_2,a_3,d,e\}}(x-r),\qquad P_0=P,\quad P_1=xP.
\]
Their grades are at most six and seven. Clearing the full ghost input omits a vector in \(K\subset F_7\); the actual discrepancy after applying \(A\) is in \(F_8\). The compensated input is zero at **every** actual raw through \(e\): the ghost axes are cleared and all retained clocks there are roots, including any repeated or origin peers. Hence the actual output is zero there.

The grade-eight embedding from the parent applies without assuming a new rank equality: \(\pi F_8\subset h\mathcal P_2(C)+\mathbb R v\) on the retained proper rows, where \(v_r=\mu_r/B_r\), \(\mu_r\) is the reciprocal derivative of the monic Gaussian hull, and \(B_r\) is its Gaussian weight. In brief, \(M_5=q\mathcal P_3(C)\) lets \(h,Ch,C^2h\) realize the entire admissible \(q\)-sum profile in grade eight. After subtracting it, the remainder agrees on each pair and its ordinary weighted moments through degree five vanish. At the seven distinct Gaussian nodes this gives the fixed line \(v\), also on both peers.

Consequently each determinant with rows \((h_r,rh_r,r^2h_r,v_r,JP_j(r))\) for \(r=a_1,a_2,a_3,d,e\) is zero. Write it as \(T_j h_e+B_j'\), decomposing only in the fifth head. In the following equations \(B_j'\) is a determinant coefficient, not an ordinary output weight. The elimination
\[
                       R_5=T_0B_1'-T_1B_0'=0
 \tag{3}
\]
is valid without any division or leading-coefficient assumption on that fifth head. In particular it applies even if that head is not integral in a later valuation argument.

## 3. A reduction that earns an invertible fourth cut

For either of the split primes \(p=6709,7349\), start with the field of the algebraic Gaussian clocks. Use an integral place above \(p\) in that field: the monic shifted \(L_7\) is integral at \(p\), the roots reduce to distinct roots, and all denominators below are units. Extend its valuation to a field containing the real tableau and the head entries. This is possible even if some entries are transcendental: extend to a transcendence basis by the Gauss valuation of rational functions, then extend to the finite algebraic extension. Write bars for reduction into the resulting residue field, which need not equal the prime field or be finite.

Scale the actual \(h\) by the inverse of a first-three head of least valuation. Then all three heads are integral and their reduction is a nonzero projective vector. Equation (2) makes \(h_d\) integral: a negative valuation would give the quadratic term strictly smaller valuation than any other term. The fixed interpolation coefficients in this equation are integral.

* **Nonintegral \(\delta\).** Equations (1) imply \(\bar F=\bar L=\overline{p_0(d)+h_d}=0\). The coefficient rows of \(F,L\) on the three heads are independent in every fourth residue role. Thus their cross product determines the nonzero projective head vector, and the third condition fixes its corresponding \(\bar h_d\). The replay evaluates (3) nonzero at this fixed choice in all 420 fifth roles. Scaling all heads changes (3) by a common nonzero power, so reduction to another representative on the same line cannot make it zero. This excludes nonintegral \(\delta\).
* **Integral \(\delta\) with \(\bar L=0\).** It follows from (1) that \(\bar I=0\). The coefficient rows of \(L,I\) are independent and their cross product has nonzero first coordinate in every fourth role; thus normalize the residue head vector to the checked cross-product representative. For the unknown reduced fourth head, (2) stays quadratic with leading coefficient \(-1\); the scalar eliminant (3) has degree at most two because only the row at \(d\) varies affinely. The two are coprime over the prime field in all 420 roles, hence over every residue field extension. This excludes \(\bar L=0\).

These checks use only the original fourth equations and the fifth full-mask scalar probes; they do not assume an integral fifth head, and make no inference from the absence of prime-field-valued points. Thus \(L\) is an actual valuation unit. Scale \(h\) by \(L^{-1}\), so from now on \(L=1\) and the normalized first three heads remain integral. All equations are compatible with this scaling, as the three marked inputs and their head multipliers are defined from the actual normalized head.

## 4. No pair completion before the fifth proper debut

In the normalization \(L=1\), (1) gives
\[
 \delta=I,\qquad h_d=H:=J\phi(d)-IF,\qquad
 Y=p_0(d)+H,\qquad R_4=IY-Jp_0(d)=0.
 \tag{4}
\]
The scalar input \(\Xi=\phi-F\chi\) obeys the original mask cut and vanishes on the compensated prefix through \(d\). It has negative projected discrepancy \(hW(C)\), for \(W(x)=1-F(x-d)\). On the entire strict prefix before \(e\) its compensated input is zero, even on repeated peers. If a pair completes in that strict prefix at clock \(r\), its pure discrepancies are equal because the primitive values are equal. The two heads differ, hence \(W(r)=0\). This is impossible at \(r=d\) since \(W(d)=1\), and the only other possible clocks of completion there are \(0,a_1,a_2,a_3\).

In any such case the condition would fix \(F=1/(r-d)\), with invertible denominator in the residue field. Reduce using the integral normalized heads. The independent affine constraints \(L=1\), \(F=1/(r-d)\) leave one head parameter, and the replay checks their rank before solving them. On that line \(H\) is affine, so (4) has degree at most two in the parameter. The degree bound on the scalar eliminant (3) is five: the first four head entries are affine and its two factors in each product use two and three head entries, respectively. For every one of the \(420\cdot4=1680\) possible cases in each place, \(R_4\) has degree two and is coprime to \(R_5\). This excludes a completion even if some normalized heads' residues were zero, with no additional saturation or hitherto unpaid assumption on scalar tap sums.

## 5. The genuine fifth marked condition

Now the marked input with scalar part \(\widetilde p=p_0-Y\chi\) and head part \(h\), and the scalar input \(\Xi\), both satisfy the cut and vanish after clearing ghosts on the actual strict prefix into \(e\). For \(\widetilde p+h\) the value at \(d\) vanishes by (4), and the negative of its projected discrepancy is \(-Y(C-dI)h\). The literal \(e\)-row, with diagonal \(\delta_e\), therefore gives
\[
\begin{aligned}
 \delta_e \Xi(e)&=J\Xi(e)-h_e W(e),\\
 \delta_e[\widetilde p(e)+h_e]&=J\widetilde p(e)+h_eY(e-d).
\end{aligned}
\tag{5}
\]
Their determinant asserts \(C_0+C_1 h_e+C_2 h_e^2=0\), where
\[
 C_0=J\Xi(e)\widetilde p(e)-\Xi(e)J\widetilde p(e),\quad
 C_1=J\Xi(e)-W(e)\widetilde p(e)-\Xi(e)Y(e-d),\quad C_2=-W(e).
\]
Together with \(T_jh_e+B_j'=0\), this implies
\[
                  E_j=C_0T_j^2-C_1T_jB_j'+C_2(B_j')^2=0
                  \qquad (j=0,1).
 \tag{6}
\]
This division-free consequence remains valid also when both \(T_j\) vanish; it involves no \(h_e\) or \(\delta_e\), so its reduction needs neither to be integral.

Work in the residue affine plane \(L=1\), using a nonzero coefficient of \(L\) as pivot. The fourth head \(H\) has degree at most two in the two free head coordinates. Hence (4) has degree at most three; \(T_j,B_j'\) have degrees at most three and four, respectively, by the number of first-four head entries selected by the determinant. It follows that (3) has degree at most seven. The degrees of \(\Xi,W,\widetilde p\) in these coordinates are at most two, one and three, so \(C_0,C_1,C_2\) have degrees at most five, four and one, and (6) at most eleven. These are bounds on the characteristic-zero formulas as well. In every residue role the ideal generated by \(R_4,R_5,E_0,E_1\) is the unit ideal. This is an unsaturated computation in the entire affine plane: it excludes all points over any residue field extension, including those with zero individual heads, zero determinant coefficients, or exceptional (5) factors. Since the normalized real heads have integral coordinates in that plane, their residues would be points of precisely these equations. This contradiction completes the five-clock exclusion.

## Exact replay

At each of \(6709\) and \(7349\) the shifted \(L_7\) has seven distinct nonzero roots and invertible leading coefficient. The scalar weights used are \(v_r=1/J(\prod_{s\ne r}(x-s))(1)\); all seven fixed primitive denominators are checked nonzero. Distinct node differences and primitive integer denominators through eight are units. The basis integrals have the fixed Hermite denominators, also seen by the two matrix inversions used in the standard replay. Pivot coefficients and the fixed projective rank conditions are checked as used. The roles of the first three proper labels are symmetric: reordering them reorders head coordinates and multiplies each five-row determinant by the same sign, which does not change the equations. Consequently there are 35 first triples, 140 fourth roles and 420 fifth roles, each tested over the full finite polynomial ring.

The standard replay uses two linear systems for the bases, Euclidean gcd, and a bivariate Gröbner-basis calculation. The direct replay uses the Hermite cardinal formula, multiplication in the quadratic quotient, and explicit total-degree-13 Macaulay row spaces. Those rows are all monomial multiples of the displayed generators up to total degree thirteen. Their exact row reduction contains the constant polynomial \(1\) in every role; this verifies ideal membership independently and not just finite-field point exclusion. No output relies on the generators' modular leading degrees agreeing with the characteristic-zero ones. The live full-grade trace and valuation argument, not a smaller supposed triangular tableau, give the transfer. This is a written proof plus two exact arithmetic replays, not a new Lean formalization or an unrestricted lower-bound increase.

The standard mode requires SymPy; the direct mode also uses python-flint for exact matrix row reduction.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
