# Four-mask DIRK14 array: the only surviving first-six chronology has an explicit copy of the fifth clock

**Standalone array theorem.** Let \(T\) be a real lower triangular array in physical order, with numerical diagonal clock matrix \(C\), a head vector \(h\), literal first zero row at clock zero with first head zero, and at least six distinct nonzero clocks. Suppose every numerical clock occurs at most twice and its two head values, if repeated, differ. With \(Jp(X)=\int_0^X p(x)\,dx\) and scalar polynomials evaluated at the actual clocks, assume
\[
 Tp-Jp\in h\mathcal P_2\quad(\deg p\le6),\qquad
 Th,\ T(Ch)\in h\mathcal P_2.
\tag{1}
\]
Suppose also the one-cut affine law \(Tp-Jp\in h\mathcal P_1\) for degree-at-most-five polynomials on the kernel of a linear functional.

Then the physical prefix through the sixth distinct nonzero clock has exactly this form: the literal origin; four distinct proper rows with nonzero heads, the fourth implicit; a **live explicit fifth proper debut**; an explicit copy of its own numerical clock with different head and a nonzero actual tap from the first fifth row; the sixth distinct proper debut. There is no other intervening row in that prefix. In the normalized first-five recurrence of the [generic live-fifth theorem](../dirk14-generic-live-explicit-fifth-sixth-stop/README.md), the parameter must equal \(\sigma=-2\). The theorem is a necessary condition, not an assertion that this last chronology is realizable.

**Applications in the original real width-20 nonterminal \(C(2)\) rank tuple \((e_6,e_7,e_{11})=(13,15,19)\), \(b_s\ne0,c_s\ne1\).** This completely excludes the sixteen-live singleton case and the sixteen-live invariant repeated-pair case, and the fifteen-live four-ghost, one-weighted-clean case. In the fifteen-live four-ghost, one-dirty-pair case the repeated clock is necessarily the absolute clock one and the pair has the precise early chronology above. The eight-zero-pool exact-pair charts inherit the stated chronology but are not claimed excluded. The three-literal-mask, noninvariant-pair and other higher-head-rank cases are not covered.

## 1. The uninterrupted four and fifth prefixes

By the [generic dead-fourth theorem](../dirk14-four-mask-one-cut-dead-fourth-exclusion/README.md), the first three distinct proper heads are live, there is no completed equal-clock pair before the fourth debut, and the fourth head is live. All its hypotheses are (1), the affine cut and the stated physical clock assumptions. The proof uses the three independent primitive evaluations of \(XV_3\mathcal P_2\), where \(V_3\) is the first-three proper hull; a completed repeat would force every quadratic multiplier to vanish at that clock.

The [extra-zero recurrence, §2](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md#2-an-inserted-numerical-origin-would-give-an-incompatible-recurrence) forbids the first extra row after the fourth and strictly before the fifth if it is at numeric zero. That proof uses only (1), four uninterrupted live proper heads, the actual fourth diagonal and extra row taps, the different head at a repeated origin, and real Vandermonde/reciprocal-square arguments. No fixed product identity for the head is used in that part.

Suppose instead this first extra row is a proper copy of one of the first four. Normalize by its nonzero clock (divide clocks and \(T\) by that clock); the copied clock is one. The [proper-copy recurrence, §3](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md#3-an-inserted-proper-copy-has-the-same-obstruction-as-a-dead-fifth) compares the two physical copies with unequal head values after compensating scalar inputs in \(X\mathcal P_5\) by affine head multiples on the first three. It uses only (1) and the first uninterrupted four live heads; before its former fixed Lobatto step it gives the four-node moment functional proportional to \(t_i/(h_iU'(t_i))\), normalized to moments \(2/(j+2)\), \(0\le j\le6\). This follows from the same two-recurrence calculation as the [generic part of the dead-fifth hypergeometric theorem, §1](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md#1-the-first-four-and-the-dead-fifth-would-force-ordinary-tdt-moments), including a possibly zero head at the new copy. The four nodes are distinct, nonzero and here include one. The moment functional is the positive probability measure \(2t\,dt\) on \([0,1]\).

Its monic four-node hull is therefore orthogonal to \(\mathcal P_2\) for \(t\,dt\). The one-parameter quartic is
\[
 U=X^4+aX^3-\frac{120a+150}{70}X^2
              +\frac{60a+100}{70}X-\frac{8a+15}{70}.
\tag{2}
\]
As \(U(1)=0\), \(a=-5/2\) and \(U=(X-1)(2X-1)(7X^2-7X+1)/14\).
The quadrature numerator \(N=\int_0^1 t(U(t)-U(X))/(t-X)\,dt\) gives weights \(N(t_i)/U'(t_i)\) for \(t\,dt\). They are nonzero by the positive cardinal squares, so after nonzero common head scaling the original four heads are \(h_i=t_i/N(t_i)\). This uses the actual barycentric weights from the recurrence. Put
\[
 W=280X(35X^3-60X^2+30X-4),\quad f=XU,\quad P=(X-1)W .
\]
Then \(NW\equiv X\bmod U\), and \(W(0)=0\), so \(W\) matches the four original heads and origin. For a scalar \(p(0)=0\) write \(R_p=\operatorname{rem}_U(NJp/X)\). Whenever the scalar or compensated input and its numerical image vanish through these four rows, this is the unique quadratic multiplier for the primitive (1).

In particular \(f\) vanishes on origin and the four labels, and \(R_f=(X-1)/70560\). Another repeated label before the distinct fifth would give zero scalar inputs and images on both its physical peers, so their different heads require \(R_f=0\) there. Its only root one is already repeated, with no third copy allowed. Thus there are no additional retained rows before the distinct fifth.

The three actual inputs \(f,Xf,P-(C-I)h\) vanish throughout this entire earlier prefix, including the copy at one. Their degrees for (1) are at most six, and the mark uses only \(h,Ch\). At the distinct fifth clock \(z\), their actual outputs are the diagonal \(\delta\) times their current values. Consequently
\[
 Jf-h_zR_f=\delta f,\quad J(Xf)-h_zR_{Xf}=\delta z f,\quad
 JP-h_zR_P=\delta(z-1)(W-h_z)
\]
evaluated at \(z\). Here
\[
 R_{Xf}=(X-1)(9X-1)/493920,\qquad R_P=-(X-1)(9X-7)/18 .
\]
Set \(B=XR_f-R_{Xf}\) and \(G=J^2f\). The first two equations give \(h_zB(z)=G(z)\). Cross the first and third and multiply by \(B(z)^2\), substituting this equality **without dividing by \(B,h_z,\delta\)**. The resulting polynomial is zero at \(z\):
\[
 f(JP B-GR_P)B-(Jf B-GR_f)(X-1)(WB-G).
\]
Its exact factorization is
\[
 -\frac{X^4(X-1)^6(2X-1)^2(7X^2-7X+1)^2}{2710632960}.
\tag{3}
\]
All its roots are the previously seen clocks, impossible at the distinct proper fifth. This excludes the first extra proper copy without a fixed numerator. The first five proper debuts are therefore uninterrupted.

Now the [generic explicit-fourth stop](../dirk14-width-twenty-marked-c2-live-explicit-fourth-direct-stop/README.md) excludes a zero fourth diagonal on precisely this uninterrupted prefix, even without a live fifth head. The fourth is implicit. The one-cut argument of the [pair-prefix theorem, §5](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md#5-exact-pair-scalar-rows-and-the-fourthfifth-causal-cut) spends only the affine cut and (1): on its kernel the commutator \((CT-TC-T^2)p\) is a quadratic head multiple. On the two-dimensional \(XV_3\mathcal P_1\) cut it is zero at the three first live heads, hence identically zero. The nonzero fourth diagonal makes the cut proportional to fourth evaluation there. Thus \(XV_4\) lies on the cut, with zero commutator, and its actual next distinct pivot forces the fifth diagonal zero. No assumption about the fifth head is made.

## 2. Generic dead fifth: no repeats and no distinct sixth

Suppose the fifth head is zero. Normalize its clock to one and use the generic (fixed-numerator-independent) first-four/dead-fifth recurrence of the hypergeometric theorem, §1. It gives the same \(2t\,dt\) moments through degree six and thus (2) but now \(U(0)U(1)\ne0\). The four original heads may be scaled to \(t_i/N(t_i)\) as above, with
\[
 N=\frac{210X^3+(210a+140)X^2-(220a+345)X+45a+84}{420}.
\]
Set
\[
 W=-\frac{1400X(X-1)(2X-1)(7X^2-7X+1)}{2a+5},\qquad
 f=X(X-1)U,\qquad R_p=\operatorname{rem}_U(NJp/X).
\]
The explicit denominator \(2a+5=70U(1)\) is nonzero. As \(NW\equiv X\bmod U\) and \(W(0)=W(1)=0\), \(W\) matches all five heads and origin. The three comparisons \(f,W-h,XW-Ch\) are zero through these rows, so their scalar primitive multipliers \(R_f,R_W,R_{XW}\) are the indicated quadratic-at-most remainders. This also checks the dead fifth primitive values, all zero. The [fixed dead-fifth proof](../dirk14-fifteen-live-first-ghost-dead-fifth-exclusion/README.md) supplies these generic remainders; here no fixed Legendre assumption is imported.

Let \(B=XR_W-R_{XW}\), \(G=J^2W\). Exact arithmetic gives
\[
 R_{XW}(0)=\frac{8a+15}{126(2a+5)}\ne0,\qquad
 G=-\frac{700X^3(X-1)^3(2X-1)}{3(2a+5)},\qquad B(1)=1/126 .
\tag{4}
\]
An interposed added numeric origin before the sixth with no earlier extra row is impossible by \(XW-Ch\), whose inputs still vanish there; its nonzero head and zero primitive would force \(R_{XW}(0)=0\). The nonzero guard is \(8a+15=-70U(0)\ne0\).

Suppose the first extra row is instead a proper copy at \(r\). The scalar input \(f\) vanishes before and through the copy, so equality of the two scalar primitive values with unequal heads requires \(R_f(r)=Jf(r)=0\). Also the adjusted mark \((X-r)W-(C-rI)h\) vanishes on the entire earlier prefix and on the copy, being zero at the copied clock. Its multiplier is \(R_{XW}-rR_W\), since it is a linear combination of the original two compensated inputs. Compare its equal primitive values on the two peers to get \(B(r)=0\). On the original peer we had \(G(r)=h_r B(r)\), hence \(G(r)=0\). At the dead fifth \(r=1\), this contradicts \(B(1)\ne0\). At a donor \(U(r)=0\), \(r\ne0,1\), the only possible root of \(G\) is \(1/2\); but \(U(1/2)=3(2a+5)/560\ne0\). Thus no extra row can intervene.

At the distinct sixth \(z\), the actual three inputs \(f,W-h,XW-Ch\) vanish in the strict prefix. Their images are the actual diagonal times the current values. Hence the three equations
\[
 Jf-h_zR_f=\delta f,\quad JW-h_zR_W=\delta(W-h_z),\quad
 J(XW)-h_zR_{XW}=\delta z(W-h_z)
\]
hold at \(z\). They imply \(h_zB(z)=G(z)\) and, by crossing the first two and multiplying by \(B(z)^2\), the undivided equation
\[
 \mathcal C(z)=0,\qquad
 \mathcal C=f(JW B-GR_W)B-(Jf B-GR_f)(WB-G).
\]
Its exact generic factorization is
\[
                    \mathcal C=-\frac{250X^4(X-1)^4U^2}{9(2a+5)^2}.
\tag{5}
\]
It is nonzero at a distinct proper sixth. This excludes every dead fifth with the stated array assumptions, not only the old fixed numerator case.

## 3. Live fifth: the only possible first extra row is a repeat of its own clock

The [generic live fifth](../dirk14-generic-live-explicit-fifth-sixth-stop/README.md) proves no distinct sixth without any proper copy; its origin guard applies to a first extra numeric origin as well. It pays the generic normalized four- and five-node moments
\[
 m_j=(2)_j/(2-\sigma)_j\ (0\le j\le6),\qquad
 n_j=(2)_j/(1-\sigma)_j\ (0\le j\le7)
\]
and \(\sigma\notin\{-1,0,1,\ldots,7\}\). Normalize fifth to one. Use its precise quartic \(U\), \(V=(X-1)U\), \(l=(\sigma-7)a\), \(K_4=(\sigma-7)(\sigma-6)(\sigma-5)(\sigma-4)\),
\[
 Q_4=120+240(\sigma-4)X+120(\sigma-5)(\sigma-4)X^2+
                20(\sigma-6)(\sigma-5)(\sigma-4)X^3+K_4X^4 .
\]
It pays \(l\ne15,20\), \(U(1)\ne0\), its five-node numerator \(N\), and the interpolant \(W=K_4(\sigma-3)XQ_4/[144\sigma(\sigma+1)(l-20)]\). Again let \(f=XV\), \(R_p=\operatorname{rem}_V(NJp/X)\), \(B=XR_W-R_{XW}\), \(G=J^2W\). All remainders used here are quadratic at most. The first extra row must be a proper copy. The actual scalar and adjusted-mark comparisons in §2 apply word for word at that copy \(r\), giving
\[
                         Jf(r)=R_f(r)=G(r)=B(r)=0.
\tag{6}
\]
The replay gives \(B(1)=(\sigma+2)(\sigma+3)/(42(\sigma-2)(\sigma-1))\); if the copied clock is one, \(\sigma=-2\) or \(-3\). At \(-3\) the exact value \(R_f(1)=-(a+2)^2/1058400\) forces \(a=-2\), i.e. \(l=20\), forbidden. Thus a fifth-clock repeat needs \(\sigma=-2\).

If \(r\) is one of the first four proper nodes, \(U(r)=0\) and \(r\ne0,1\). Write \(U=aU_a+U_0\) and \(Jf=aF_a+F_0\), both affine in \(a\). Put
\[
 L=J^2(XQ_4)/X^3,\qquad
 P=(U_aF_0-U_0F_a)/X^3 .
\]
These are polynomials. Since \(U(r)=Jf(r)=G(r)=0\), we have \(L(r)=P(r)=0\), without dividing by \(U_a(r)\). The quartic \(L\) has leading coefficient \(K_4/42\ne0\). Its exact resultant with the cubic remainder \(P\bmod L\) is
\[
 \frac{7962624\,\sigma^6(\sigma-2)^4(\sigma+1)^4(\sigma+2)^2}
 {343(\sigma-7)^7(\sigma-6)^9(\sigma-5)^7(\sigma-4)^5}.
\tag{7}
\]
All denominators (including the leading coefficient of \(L\) used for remainder) are already guarded. A common root forces \(\sigma=-2\). At this parameter,
\[
 G=\frac{210X^3(X-1)^2(18X^2-20X+5)}{9a+20},\quad
 U(0)=-(3a+5)/42,\quad U(1)=(3a+7)/42 .
\]
The denominator \(9a+20\ne0\) is precisely \(l-20\ne0\). A donor must be a root of \(Q=18X^2-20X+5\). But
\[
   Jf\bmod Q=\frac{5(3a+5)(1757X-1058)}{29760696}.
\]
The factor \(3a+5\ne0\), and \(Q(1058/1757)\ne0\). This contradicts (6). Hence the first extra row must indeed be a copy of the fifth itself with \(\sigma=-2\).

## 4. No second interposition; actual diagonal and tap at the copy

Still at \(\sigma=-2\), the scalar multiplier is
\[
 R_f=(X-1)(21a^2+20aX+74a+40X+65)/740880 .
\]
Since scalar \(f\) vanishes on every prior physical row including the first copy at one, any further proper copy before the distinct sixth would require \(R_f\) to vanish at a root of \(U\). The exact resultant is
\[
 \operatorname{Res}(U,R_f)=
 \frac{(3a+5)^2(3a+7)^3\big(343(a+2)^4+46(a+2)^2+3\big)}
 {37963131553165998735360000}.
\tag{8}
\]
This is nonzero for real \(a\) by the actual two hull guards. A third copy at one is prohibited. A later numeric origin before sixth is also impossible: the adjusted input \((X-1)W-(C-I)h\) vanishes on the prior prefix including the copy, and at that origin. Its multiplier at zero is \(R_{XW}(0)-R_W(0)=23(3a+5)/(42(9a+20))\ne0\), contradicting its nonzero head. Thus the sole extra row is immediately after the fifth and before the sixth.

At that extra row \(j\) the uncompensated mark \(W-h\) vanishes on every preceding row, with current value \(h_i-h_j\ne0\), where \(i\) is the original explicit fifth. At one \(JW(1)=h_i R_W(1)\), so (1) at \(j\) gives \(\delta_j=R_W(1)\). The exact value is zero at \(\sigma=-2\). The ordinary scalar \(p=XU\) vanishes on all rows strictly before \(i\), with \(p(1)=U(1)\ne0\). Its numerical image at \(i\) is zero since the fifth is explicit, while at \(j\) its only nonzero read is \(T_{ji}p(1)\) by the just-proved explicit diagonal. Its genuine quadratic multiplier has value \(R_p(1)=Jp(1)/h_i\) at \(i\). Comparing its same primitive at \(j\) yields
\[
       T_{ji}U(1)=(h_i-h_j)J(XU)(1)/h_i .
\]
The exact \(J(XU)(1)=(9a+20)/2520\ne0\) proves the actual tap nonzero. This completes the standalone array theorem.

## 5. Original physical chart consequences

In the [sixteen-live singleton and invariant-pair restriction](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md), the singleton case has four actual literal masks \(K\subset F_6\), \(F_6=K+h\mathcal P_1,F_7=K+h\mathcal P_2\), and residual silent rank-three or moving rank-four fifth with \(\dim(F_5\cap K)=3\). The actual first row is dirty at zero; all sixteen exterior dirty labels are singleton (hence at least six distinct nonzero). Delete only the four actual masks as principal array. The true scalar errors through degree six and the omitted mask input's image lie in \(F_7\), since \(AK\subset F_7\). The head and its clock multiple are genuine \(F_6\) cleared on masks, giving (1). A covector on \(K\) with kernel \(F_5\cap K\) gives the one affine cut, since on its kernel the omitted scalar input belongs to \(F_5\) and its actual image to \(F_6\). The standalone theorem now requires a repeat, impossible with singleton labels. The earlier invariant nonzero-pool pair shear preserves original order, ranks and terminal marks and reduces to this exact singleton moving chart, as proved there; the invariant zero-pool pair was already excluded independently. Therefore both invariant allocations at sixteen live labels are closed; no noninvariant three-mask pair is included.

The [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md) pays the same four-mask and one-cut laws for \(k=4,m=1\) (one weighted clean, singleton dirties) or \(k=4,m=0\) (one repeated dirty pair), and the actual first origin outside literal masks. In the former case the silent fifth rank is three, in the latter silent-three or moving-four; in all cases the fifth mask intersection is rank three. All exterior labels occur at most twice and actual equal-clock peers have different heads, by the physical coordinate-difference argument there using \(M_6=d\mathcal P_4\). There are fifteen distinct dirty labels, so six proper labels exist. Thus the standalone theorem forces the only possible physical repeat to be the fifth proper clock \(r\ne0\), followed immediately by its explicit copied row; first four distinct proper rows are live, and in both charts they are singleton dirties. In the clean chart the later copied row is the weighted clean (its head zero by the true \(b\odot h=dQ_3\)); the original fifth is live dirty. In the dirty-pair chart both peers are dirty.

The same census gives the coprime pooled profile \(H,D\), \(\deg H\le7,\deg D\le2\), and the genuine local contrast supported on the clean or the dirty pair at \(r\). Because the exception is at a nonzero clock, its scalar profile is
\[
 H(X)=B_u X K_6^{[x]}(X,r),\qquad B_u\ne0,
\]
where \(K_6^{[x]}\) is the reproducing kernel for \(x\,dx\) on \([0,1]\) through degree six. The actual first-four heads are \(H(rt_i)/D(rt_i)\) up to the same nonzero normalization. At \(\sigma=-2\), the normalized first-four moments are those of the positive probability density \(6t(1-t)\,dt\). Multiply its actual barycentric weights by \(H(rt_i)/t_i\), a polynomial of degree at most six. By the first-four profile the resulting sum is proportional to \(\sum_i D(rt_i)/U'(t_i)=0\) since \(\deg D\le2\). Thus
\[
 \int_0^1(1-t)H(rt)\,dt=0,\qquad J^2H(r)=0 .
\]
No positivity or sign of the original physical clock \(r\) was presumed. Exact rational Gram inversion and integration give
\[
 \int_0^r(r-x)x K_6^{[x]}(x,r)\,dx
 =\frac{28}{3}r^3(r-1)^2 Q_{10}(r),
\]
where
\[
 \begin{split}
 Q_{10}(r)={}&61347r^{10}-330330r^9+778635r^8-1055340r^7
       +908325r^6-517242r^5\\
       &+196790r^4-49280r^3+7770r^2-700r+28 .
 \end{split}
\]
The exact Sturm sequence has no real roots; \(Q_{10}(0)>0\). Since \(B_u\ne0,r\ne0\), the repeated label must be **absolute clock one**.

For the one-clean case there is an additional scalar condition: each of the first five proper heads belongs to a singleton dirty, hence matches \(H/D\) even at the fifth (the clean later peer does not contribute to \(d\)). The normalized five-node moments now have density \(2t\,dt\). Testing \(H(rt)/t\) again kills its barycentric weighted sum because the numerator \(D(rt)\) has degree at most two, below the five-node leading degree four. Therefore \(JH(r)=0\). At \(r=1\), the reproducing moment \(\int_0^1H=B_u\ne0\) contradicts this. This closes the entire \(k=4,m=1\) allocation, including a distinct clean, origin clean or origin overlap (each of those is already impossible by the necessary proper-repeat chronology). For the one dirty pair we cannot assert the first fifth peer satisfies \(Dh=H\) individually, so we do **not** transfer this last moment-zero argument. The clock-one pair survives here.

Finally in the [eight-zero-pool exact-pair case](../dirk14-width-twenty-nonterminal-zero-eight-c2-exact-pairs/README.md) both residual fifth ranks have the same four literal masks refunded at grade six and three at grade five, unequal heads in every physical pair, an origin of zero head, and seven distinct proper labels. Hence the standalone first-six chronology applies exactly. It does not close that chart (including its silent gauge); no unconditional stage-count increase is asserted.

## Replay

The shared verifier pins the earlier mathematical inputs, and the exact coefficient replay checks the new primitive cross identities, generic resultant, specialized real guards and local reproducing-kernel factor. Direct mode uses ordinary symbolic integration, polynomial inversion where needed, an explicit Sylvester determinant and exact Sturm signs. The physical/rank deductions are mathematical, not a new end-to-end Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
