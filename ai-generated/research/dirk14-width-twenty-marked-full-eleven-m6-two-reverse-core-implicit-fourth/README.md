# M6-double, two reverse cores: the actual virtual cut and exclusion of an uninterrupted implicit fourth

**Scope.** Consider a real ordinary lower triangular twenty-stage Runge–Kutta method of order fourteen with original rank tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20)
\]
and two-dimensional maximal reverse clock-invariant core \(U\subset M_6\). Use the genuine chronological numerical projection along \(U\) and the causal pair compression specified below. We prove the necessary cubic omitted advance and an actual causal rank restriction. We then exclude the case where the first four retained rows are four distinct nonzero proper base-live debuts and the fourth numerical diagonal is nonzero. No \(C(2)\), numerical head-pool sign or forward invariant-core premise is imposed. An interrupted early prefix or explicit fourth remains separate; this is not a complete M6-double exclusion or an unrestricted lower-bound change.

## 1. The actual bands and the single virtual cut

Use the [common reverse ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md). In genuine reverse physical chronology \(X=\operatorname{diag}(1-c)\), \(N\) is the reversed transpose and \(v\) the reversed ordinary weights. Grades are rooted order minus one. The actual fourth is noninvariant and the reflected cubic \(d=D_3\ne0\) is localized at one clock. Choose the head lift \(q\) in the actual fourth, not the orthogonalized lift unless it also has this grade. The common ingress gives
\[
\begin{gathered}
 M_3=\mathbb Rd,\quad M_4=\mathbb Rd+\mathbb Rq,\quad
 M_5=\mathbb Rd+q\mathcal P_1,\\
 M_6=U+q\mathcal P_2,\quad M_7^0=U+q\mathcal P_3,
 \qquad M_5\cap U=\mathbb Rd .
\end{gathered}
\tag{1}
\]
The terminal is a literal reverse zero row with clock zero; all vectors of these bands vanish there. The scalar quadrature is exact through degree thirteen and the marked moments of \(q\) through degree nine vanish.

Let \(\pi\) be the genuine causal clock-local earliest-pivot quotient along \(U\), formed by first clearing the earliest pivot of the localized line \(\mathbb Rd\), then the earliest pivot of the remaining localized quotient line. Zero reinsertion is denoted by \(E\), and \(T=\pi N E,\ \beta=\pi v,\ W=\pi q\). Each omitted local core vector has zero sum, so the scalar and marked moments remain exact before further numerical compression. Write \(\Lambda(u)=[x^3](\pi Nu/W)\) for the top cubic head coefficient on \(U\); this is coefficient comparison on its true supported labels, not pointwise division at zero heads. If \(\Lambda=0\), then \(NU\subset M_6\). The true scalar discrepancies through degree five are in \(M_6\), and degree six in \(M_7^0\); the marked lifts \(q\mathcal P_1,q\mathcal P_2\) are in \(M_5,M_6\) by (1). The omitted advance is then in \(W\mathcal P_2\), yielding exactly the impossible [universal quadratic-to-cubic bank of the M5 two-core proof](../dirk14-width-twenty-marked-full-eleven-m5-two-reverse-core-complete/README.md), (1). Therefore \(\Lambda\ne0\), with kernel exactly \(\mathbb Rd\) since \(Nd\in M_4\).

For the actual low cut, distinguish the intermediate projection along \(d\) alone. Write \(T_0,\beta_0,W_0\) for its triangular operator, scalar base and grade-four head, and \(u_0\) for the remaining nonzero core direction, clock-local at \(\sigma\). Its earliest actual pivot \(j\) has been normalized to \((u_0)_j=1\), with equal-clock elimination onto the final quotient. The first projection's omitted advance is already in \(\mathbb R W_0\) because \(Nd\in M_4\). In the intermediate array we have the genuine primitive laws:
\[
\begin{array}{c|c}
 (\deg p,\deg R) & T_0(\beta_0 p-W_0R)-\beta_0Jp\text{ lies in}\\\hline
 (\le4,0)&W_0\mathcal P_1\\
 (\le5,\le1)&\mathbb R u_0+W_0\mathcal P_2\\
 (\le6,\le2)&\mathbb R u_0+W_0\mathcal P_3 .
\end{array}
\tag{2}
\]
Here and below \(Jp(x)=\int_0^xp(t)\,dt\); the marked costs use the actual fourth/fifth/sixth grades in (1), respectively. For the final quotient, the actual omitted coefficient on \(u_0\) in this input is exactly
\[
         \Gamma(p,R)=(\beta_0)_j p(\sigma)-(W_0)_jR(\sigma).
\tag{3}
\]
The omitted image of \(u_0\) has nonzero cubic top coefficient, as just proved (the prior \(d\)-correction affects only the constant mark). Thus final scalar and marked primitive laws through \((\deg p,\deg R)=(6,2)\) have cubic error, and on the cut \(\Gamma=0\) the first two smaller caps in (2) are respectively affine and quadratic:
\[
\begin{gathered}
 T(\beta p-WR)-\beta Jp\in W\mathcal P_3
                           \quad(\deg p\le6,\ \deg R\le2),\\
 \Gamma(p,R)=0\quad\Longrightarrow\quad
 \begin{cases}
 T(\beta p-WR)-\beta Jp\in W\mathcal P_1&(\deg p\le4,\ R\text{ constant}),\\
 T(\beta p-WR)-\beta Jp\in W\mathcal P_2&(\deg p\le5,\ \deg R\le1).
 \end{cases}
\end{gathered}
\tag{4}
\]
On the anchored inputs used below this cut is not identically zero: otherwise the full forbidden M5 bank would already hold. No presumed uncut degree-five quadratic law or affine advance of the constant mark is used.

Apply the same causal local pair compression and anchored zero-clock compression as in §1 of the universal M5 bank proof. Thus every nonzero clock has at most two independent pairs \((\beta,W)\); active zero has only one retained head. Inputs and outputs in (4) are fixed by this causal reconstruction. All seven or more distinct nonzero base-live labels remain represented, by the exact scalar moment argument before compression. In what follows the summation identities are only used after undoing the compression. A proper debut means the first nonzero-base row at a distinct nonzero clock.

Let \(K=XT-TX-T^2\). For anchored \(p\), the following is an immediate expansion of (4):
\[
 \Gamma(p,R)=0,\quad\deg p\le5,\quad\deg R\le1
               \quad\Longrightarrow\quad K(\beta p-WR)\in W\mathcal P_3 .
\tag{5}
\]
The first primitive error on the cut is quadratic; its clock shift and its next marked advance are cubic, and the scalar advances of \(xp,Jp\) require degrees at most six. Even if the second primitive cut fails we have the full cubic bank for those advances. Further, if \(p\) has degree at most four, \(R\) is constant, the cut holds, and the actual affine primitive \(\beta Jp-WQ_1\) also satisfies \(\Gamma(Jp,Q_1)=0\), then the commutator is **quadratic**. Indeed the multiplied input satisfies the cut because \(\Gamma(xp,xR)=\sigma\Gamma(p,R)=0\), the primitive itself satisfies the cut by hypothesis, both next scalar degrees are at most five, and both next marked degrees at most one.

## 2. A necessary rank condition on the actual missing-core prefix

The top coefficient is not merely a numerical artefact. In original forward coordinates choose any \(r\in M_7^0\) with monic cubic head coefficient; its invariant part is arbitrary. Write \(i\) for the last physical forward index in its support. Then
\[
              U|_{\{i,\ldots,s\}}\subset
           \bigl(b\mathcal P_5(C)+M_5\bigr)|_{\{i,\ldots,s\}}.
\tag{6}
\]
Indeed, suppose a column \(z\) supported on that suffix annihilates every row of \(b\mathcal P_5(C)+M_5\). The original triangular rank-one perturbation
\[
                        A_\theta=A+\theta z r^{\mathsf T}
\]
preserves the clock, because \(r\) annihilates the unit, and the last column, because \(r_s=0\). It also preserves all order conditions through fourteen, as follows. The true one-slot rooted context row of grade cost at most five belongs to \(b\mathcal P_5(C)+M_5\). This follows by the same actual context induction as in §2 of the [earlier causal perturbation barrier](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-causal-perturbation/README.md), now at cost five: extension advances a genuine scalar discrepancy and each \(M_j\) by one; rooted multiplication by a fixed grade-\(a\) original tree advances the pure deficit by \(a\) under the genuine grade-thirteen pairing, and its scalar model has degree at most \(a\). Hence a context of total cost \(m\le5\) lies in \(b\mathcal P_m+M_m\subset b\mathcal P_5+M_5\).

Expand a rooted vector using the original extension or the rank-one term. An innermost modification annihilates any original input of grade at most six since \(r\in\operatorname{Ann}E_6\); its output therefore has grade at least eight. Two such modified operations cannot occur on separate branches of a tree of grade at most thirteen (their grades would sum to at least sixteen). The outermost modification consequently has an otherwise original one-slot context of cost at most five, and its contribution, a multiple of that context applied to \(z\), vanishes. This proves exact preservation of every elementary weight through order fourteen. It also proves that \(E_6,E_7\) are unchanged pointwise, and any changed grade-eight vector differs from its original by a multiple of \(z\) (an insertion of grade eight in such a tree must be its outermost, root extension). Thus \(M_6,M_7^0,U\) are unchanged, and the old \(M_5\), which annihilates \(z\), still annihilates the new \(E_8\). Equality of the new and old \(E_8\) is *not* assumed.

On the unchanged causal quotient the new top functional is \(\Lambda_\theta(u)=\Lambda(u)+\theta z^{\mathsf T}u\), because the actual cubic head coefficient of \(r\) is monic. If \(z^{\mathsf T}|_U\ne0\), it is a nonzero multiple of \(\Lambda\) (both kill \(d\)), so choose \(\theta\) canceling the whole cubic top. The modified genuine order-fourteen tableau then has the impossible quadratic-to-cubic M5 primitive bank: its true scalar degrees five/six use the unchanged \(M_6,M_7^0\), and the marked \(q\mathcal P_1\) still annihilates its \(E_8\) by the grade-eight argument above, while \(q\mathcal P_2\subset M_6\) is unchanged. The literal terminal and all relevant zero-terminal rows are preserved. Contradiction. This proves (6) by finite-dimensional duality, independently of any particular retained chronology.

For a concrete choice, use the head lift \(E\pi q\), zero on the two omitted pivots, in the monic cubic \(r=(E\pi q)\prod_{a\in S}(X-a)\) with roots the first three distinct actual retained live-head labels \(S\). This lies in \(M_7^0\), since changing the lift by a member of the invariant core preserves that band. Its first nonzero reverse physical entry is the fourth distinct live head. Thus (6) gives the actual prefix restriction
\[
               U|_{I}\subset (v\mathcal P_5(X)+\mathbb Rd
                                  +q\mathcal P_1(X))|_I
\]
on the physical reverse prefix \(I\) through that entry, including the omitted pivots. In particular on any one clock the restriction is in the span of its actual restricted \(v,d,q\). Independently, the missing \(u_0\) pivot \(j\) must occur *strictly before* that fourth distinct retained live head: the triangular omitted image of \(u_0\) is zero before its earliest nonzero pivot, and its nonzero cubic top would otherwise have four distinct earlier live-head roots. This last fact does not rely on (6).

## 3. The initial scalar census

For any first three proper labels \(a,b,c\), the full scalar degree-six primitive bank in (4) has exactly the three-detector argument of §2 of the M5 proof. The family \(xV_3\mathcal P_2\), \(V_3=(x-a)(x-b)(x-c)\), has zero inputs and outputs through the strict fourth proper-debut prefix. Its three independent primitive values at those labels and the strict \(x(x-t)V_2^2\) integrals exclude head-dead proper rows and completed local repeats there. At most one additional head-only or active-zero row may be present in that prefix, since two distinct extra roots would lower the cubic multiplier dimension to two.

If one such extra is present, the next two rows cannot both be further extras before the fourth proper debut. Use the anchored scalar \(p=xV_3(x-\sigma)\) of degree five on the cut (3). Its primitive error has degree at most two. The first extra and two further distinct extras would force that multiplier zero, while \(Jp\) would have the four distinct double roots \(0,a,b,c\) in degree at most six. This is impossible. We make no exclusion of every one-extra chronology here.

For the remaining proof assume the first four retained rows are uninterrupted proper debuts. Their first three heads are live by the above census; the fourth head is also live. If it were zero, the three marked inputs \(W,XW,X^2W\) would have zero outputs at that row by (4). The Vandermonde matrix of the preceding three distinct heads would kill all its earlier taps, and the exact scalar outputs on \(x,x^2\) at this row would force incompatible diagonals \(x_4/2,x_4/3\).

## 4. An implicit fourth earns both actual cuts, not merely a polynomial model

Now assume the fourth numerical diagonal is nonzero. Consider the degree-four constant-mark family
\[
                   f=\beta p-WR,quad p\in x\mathcal P_3,\quad R\in\mathbb R,
                                    \quad f_1=f_2=f_3=0.
\]
Its parameter dimension is two. Impose \(\Gamma(p,R)=0\); at least one parameter dimension survives. The actual output is affine-marked by (4), say \(Tf=\beta Jp-WQ_1\).

Crucially, the **output** also satisfies \(\Gamma(Jp,Q_1)=0\). The missing physical pivot \(j\) occurs strictly before the fourth retained live head by §2. In the intermediate array, the cut means that the omitted \(u_0\) coefficient is zero, so the original intermediate input \(\beta_0p-W_0R\) vanishes throughout the prefix through \(j\): the three earlier retained rows are zero, any dependent pair or removed zero row reconstructs zero, and the missing pivot input is zero. By actual triangularity its primitive is zero there. The first line of (2) gives this actual intermediate primitive at \(j\) as \((\beta_0)_jJp(\sigma)-(W_0)_jQ_1(\sigma)\). Its affine multiplier is the same as in the further quotient (the input is fixed by zero reinsertion and the multiplier is unique on the four distinct live-head labels). Thus the required output cut holds.

The quadratic commutator implication after (5) now applies, and its first three live-head zeros make it identically zero. Since the fourth diagonal is nonzero, every parameter on this cut must have zero fourth input. The scalar-only \(p=x\prod_{i=1}^3(x-x_i)\) has nonzero fourth value in the original two-dimensional family. Hence the cut is precisely the one-dimensional line of four-row matching inputs
\[
                  Y=\beta P-W,\qquad P\in x\mathcal P_3,qquad
                         P(x_i)=W_i/\beta_i\quad(1\le i\le4).
\tag{7}
\]
Write
\[
 U_1=TY=\beta JP-WQ_1,\qquad
 V=T(XY)=\beta J(xP)-WQ_2,qquad
                   Q_1\in\mathcal P_1,\quad Q_2\in\mathcal P_2 .
\]
The inputs \(Y,XY,U_1\) all satisfy the actual cut: the first by construction, the second by multiplying (3) by \(\sigma\), the third by the intermediate physical output just established. They vanish on the first four rows and belong to (5). Therefore
\[
                             KY=K(XY)=KU_1=0 .
\tag{8}
\]
These are genuine operator identities in the compressed array, even though arbitrary degree-five inputs do not have quadratic primitive error.

## 5. A paired or distinct sixth under the three actual commutators

The polynomial \(H_1=JP-PQ_1\) vanishes at zero and the first four proper labels. If it is identically zero then, exactly as in §5 of the universal M5 proof, \(P\) is a nonzero monomial of degree \(m\ge1\), \(U_1=XY/(m+1)\), and (8) gives \(T(XY)=X^2Y/(m+2)\). Its first nonzero \(XY\) would have zero diagonal by its zero commutator, impossible by the operator identity. Thus \(XY=0\), contradicting the exact original-quotient sum \(\int_0^1 xP(x)\,dx\ne0\) after undoing numerical compression. Consequently
\[
                  H_1=\alpha xV_4,\qquad \alpha\ne0,
\tag{9}
\]
with \(V_4\) the first-four hull. In particular \(P\) has degree four, a simple origin zero and \(Q_1(0)\ne0\).

The same polynomial comparison as in §5 of the M5 proof gives, from \(J(xP)-PQ_2=L H_1\) of degree at most six,
\[
\begin{gathered}
 J(xP)-LJP=P S,\qquad V=L(X)U_1+S(X)Y,\\
 S=ax^2+bx,\qquad L=\ell x+m,\qquad
 \ell=(5-30a)/6,\quad m=-2b .
\end{gathered}
\tag{10}
\]
The coefficients \(a,b\) are unrelated to the earlier clock labels. Row five must have \(Y_5\ne0\), by (9) at any new base-live label if it matched, and by the local independent pair or live head for any extra. From (8) its diagonal is zero, so \(U_{1,5}=V_5=0\). Its clock \(e\) is nonzero (otherwise \(U_{1,5}=-W_5Q_1(0)\ne0\)). Equation (10) gives \(S(e)=0\). The polynomial \(S\) cannot vanish identically: then \(L=5x/6\), and differentiating \(J(xP)=(5x/6)JP\) twice would make \(P\) a monomial of degree four, contrary to its simple origin. Thus \(a,b\ne0\) and \(e=-b/a\).

If row six is at a different clock and has \(Y_6\ne0\), the two inputs \(Y,XY\) have independent evaluations on rows five and six, so (8) forces both diagonals and their direct distinct-clock tap zero. The full, **uncut** degree-six/quadratic-mark parameter family zero on the initial four rows has dimension five, with injective scalar projection, just as in §6 of the M5 proof. All its outputs now vanish through the six rows. For \(j'\in\{0,1,2\}\) new proper debuts its scalar primitive kernel has dimension \(2-j'\), and \(2-j'\) distinct extras force that many roots of every cubic primitive multiplier, leaving dimension at most \(2+j'\). The sum is four, contradiction. There is no imposition of the virtual cut on this larger family.

It remains to study a same-clock pair at a new proper \(e\) (a third pair at an earlier clock, a second active zero or two head-only peers cannot occur), or a distinct sixth with \(Y_6=0\). From (8),(10),
\[
 TU_1=XU_1-V,\quad
 \begin{aligned}
 (1+a)D+\ell G&=(X-b)V-mTU_1,\\
 -aD+(2-\ell)G&=(X+m)TU_1+bV ,
 \end{aligned}\qquad D=T(X^2Y),\ G=T(XU_1).
\tag{11}
\]

If the sixth shares \(e\), then \(V_6=e U_{1,6}\) by the actual support of all seen \(Y\) at clock \(e\). If \(U_{1,6}=0\), the independent same-clock pairs and both zero \(U_1\) values force \(JP(e)=Q_1(e)=0\), contrary to (9) at this new nonzero clock. Otherwise \(L(e)=e\) by (10), forcing \(a=-1/18, b=e/18\) exactly as in §6 of the M5 proof. At these values (11) has determinant \(7/9\) and the exact solution (12) of that proof. With \(Z=(X-e)Y\) now zero through the six rows and \(KZ=0\), its two primitive equations have the determinant \(-5x(x-e)^3/63\). The entire §7 argument of that proof transfers: at a first nonzero \(Z\) both primitive outputs vanish by zero diagonal, the determinant excludes every nonzero label other than \(e\), and zero is excluded by \(Q_1(0)\ne0\). Restoring \(Z=0\) to the original quotient contradicts \(\int_0^1(x-e)^2P(x)^2\,dx>0\) by genuine scalar degree ten and mark degree six moments. This did not require an independently explicit peer: (8) suffices at the first nonzero \(Z\).

Finally suppose the sixth label \(f\ne e\) has \(Y_6=0\). It is a fresh proper base-live row, since all earlier matching pairs were independent and any fresh head-only or active zero would mismatch. If \(U_{1,6}=0\), (9) would have a new nonzero root there, impossible. Thus \(U_{1,6}\ne0\). The actual preceding \(Y\) is supported only at \(e\) and the current \(Y\) is zero, so \(V_6=eU_{1,6},\ D_6=e^2U_{1,6}\); (10) gives \(L(f)=e\).

If \(6a+1\ne0\), the determinant in (11) is \(7(6a+1)/6\), and exact solution gives
\[
 D=q_U(X)U_1+q_Y(X)Y,quad
 q_U=\frac{180abx-30ax^2+72b^2-30bx+5x^2}{7(6a+1)},\qquad
 q_Y=\frac{12x(x-3b)(ax+b)}{7(6a+1)}.
\]
Consequently \(q_U(f)=e^2\). If \(6a-1=0\), \(L=-2b\) is constant unlike \(e=-6b\), impossible. Otherwise \(L(f)=e\) determines \(f=(e+2b)/\ell\), and the exact difference is
\[
 q_U((e+2b)/\ell)-e^2=
             -\frac{b^2(18a+1)^2}{35a^2(6a-1)(6a+1)} .
\]
The zero forces \(a=-1/18\), hence \(f=e\), contradiction.

If \(6a+1=0\), solve **no singular system by division**. At \(a=-1/6\), the first equation of (11) has left hand side five times the second, so the exact consistency condition is
\[
 (36b^2-30bx+5x^2)U_1-x(x-6b)(x-3b)Y=0 .
\]
At \(f\) the equation \(L(f)=e=6b\) gives \(f=24b/5\); the displayed coefficient of \(U_1\) is \(36b^2/5\ne0\), again impossible. The replay verifies the nonsingular and singular algebra symbolically over the rationals.

Thus every possible sixth after the uninterrupted implicit fourth is excluded. Together with §§1–3, the original two-core M6 survivors with a genuine cubic missing-core advance are confined to an early extra or an explicit fourth. Neither is asserted impossible here.

## Replay

Direct pins are the actual M5/M6 ingress, the complete universal M5 two-core primitive bank and original causal perturbation barrier. The new arithmetic verifies (11) and both exact common-root cases; mathematical chronology and actual grade arguments are given above. No whole-tableau Lean-native proof or unrestricted stronger floor is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
