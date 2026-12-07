# Full-eleven M4-double: all two-axis zero reverse-pool tableaux are impossible

**Scoped theorem.** There is no original real ordinary lower-triangular order-fourteen tableau of width twenty in the rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with reverse invariant-core dimension \(k=2\) and every numerical-clock pool of its genuine reverse head \(q\) zero. No \(C(2)\) assumption or condition on the forward fourth or fifth pure ranks is imposed. This closes both previously surviving two-axis zero-pool allocations, including non-\(C(2)\). It supersedes the narrower fixed-Lobatto proof, which required \(C(2)\). The one-axis and nonzero-pool alternatives remain separate. No unrestricted stage bound is asserted.

## 1. The actual signed numerical array has only a degree-seven ordinary mesh

Use the [nonzero reverse-core ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md) and [zero-pool census](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-zero-pool-census/README.md). Grades are tree order minus one; the subscripts on \(M_j=\operatorname{Ann}E_{13-j}\) are reflected grades, and \(M_7^0\) is its literal terminal-zero cut. Write \(U\) for the true reverse invariant core and \(U_f\) for the forward one. In reverse physical chronology \(Y=\operatorname{diag}(1-c)\), \(N\) is the reversed transpose, and \(v\) is the reversed ordinary weights. The true reverse first row and clock are zero, its base is nonzero, and the two actual defects \(D_1,D_2\) vanish. The rank and strip relations at \(k=2\) are
\[
 M_3=\mathbb R d\subset U,\qquad
 M_j=U+q\mathcal P_{j-4}(Y)\quad(4\le j\le6),\qquad
 M_7^0=U+q\mathcal P_3(Y).
\]
Here \(\mathcal P_m\) denotes polynomials of degree at most \(m\). Each clock-local member of \(U\) has zero sum, as do the actual local \(q\)-pools by premise.

The actual terminal representation from the census is
\[
 e_s=H_s(c)+u_s,\quad u_s\in U_f,\quad
 H_s(1)=1,\quad\deg H_s=7,\quad
 \int_0^1(1-x)H_s(x)p(x)\,dx=0\quad(\deg p\le5).
\]
The true ordinary numerical pools away from the terminal are precisely the seven distinct roots of \(H_s\), with nonzero weight there; at every other nonterminal label, including nonterminal copies of clock one, the pool is zero. The local \(E_7\) trace, on each nonterminal clock fibre, is spanned by its unit, its \(U_f\)-trace, and the genuine forward head \(h\in F_6\). Its local annihilator is exactly the localized \(U\), by the census. Importantly this says nothing yet about individual ordinary weights off the mesh.

We now earn the needed assertion about the **projected** ordinary base. The actual rooted pairing gives \(b\odot h\in M_6\). Each member of \(M_6\) has zero numerical pools now, by its \(U+q\mathcal P_2\) strip and the zero-pool premises. Therefore the local ordinary read of \(h\) is zero **at every clock**. The localized ordinary read also kills the \(U_f\)-trace, since each localized \(U_f\)-vector is true pure. At a noncontributing nonterminal label it kills the unit as well. Thus the actual localized ordinary weight vector at every such label annihilates the full local \(E_7\)-trace and lies in \(U\). The same holds for the nonterminal fibre at clock one, with literal terminal omitted. We do not conclude that its individual weights are zero.

Use the genuine earliest-pivot causal clock-local projection \(\pi\) along \(U\), insertion \(E\), omitted projection \(Q_*=I-E\pi\), and
\[
 T=\pi N E,\qquad \beta=\pi v,\qquad W=\pi q .
\]
It is lower triangular in retained reverse order, and commutes with clock restrictions; since \(U\) is terminal-zero, the literal reverse origin is still present. The preceding local annihilation proof gives \(\beta=0\) off the reflected ordinary mesh. Since the local projections preserve ordinary sums, each of the seven nonzero reflected ordinary labels has a retained nonzero base. These labels are exactly the distinct nonzero roots of \(H_s(1-x)\) (nonzero since \(H_s(1)=1\)). Their values need not be assumed fixed, positive, or sorted by chronology. The reflected degree-seven polynomial is orthogonal to \(\mathcal P_5\) under \(x\,dx\) on \([0,1]\). This is the only shape of the ordinary mesh used below.

## 2. Actual primitive budgets and a causal trace compression

For \(Jp(x)=\int_0^x p(t)\,dt\) the genuine signed primitive and marked laws give
\[
\begin{array}{c|ccc}
 \deg p\le &4&5&6\\ \hline
 T(\beta p)-\beta Jp\ \text{ lies in}&W\mathcal P_1&W\mathcal P_2&W\mathcal P_3
\end{array}
 \qquad T(W x^j)\in W\mathcal P_{j+1}\quad(j=0,1,2).
\tag{1}
\]
The scalar law before projection uses the true reflected primitive defect in \(M_{\deg p+1}^0\), and the marked one uses \(q Y^j\in M_{4+j}\). In each case the omitted correction is in \(\pi N U\subset \pi M_5=W\mathcal P_1\). Thus (1) is paid even at the low scalar degrees where the actual projected first two stage-order identities need not be exact.

There can be local coordinate dependencies among the pairs \((\beta_i,W_i)\). In chronological order at every clock greedily retain the earliest linearly independent pairs, and reconstruct each dependent pair from earlier retained pairs at the same clock. Zero pairs require no source. Let \(P\) select those pairs and \(I_*\) reconstruct; then \(P I_*=I\), and \(I_*P\) fixes every vector \(\beta p(Y)+W R(Y)\). The matrix \(P T I_*\) remains lower triangular since each source is no later than the reconstructed row. Its selected scalar and marked inputs and outputs in (1) obey the same laws exactly. There is still a nonzero base at every nonzero ordinary label, since the reconstruction reproduces the entire original \(\beta\). At every clock the selected pairs are linearly independent, with at most two of them. The literal origin of clock zero and nonzero base is selected, since it starts with \(W=0\). Neither this compression nor the prior quotient asserts nonlinear order of a smaller tableau.

Continue to denote the compressed variables by \(T,\beta,W,Y\). For the anchored scalar inputs \(p(0)=0\) and all indicated marked inputs, the input and output at any row \(Y_i=0,\ W_i=0\) are zero by (1). Delete these rows from the numerical array (including the literal origin). Moreover at every remaining zero-clock row the input and output of these anchored tests are just the single head value \(W_i\) times a shared scalar: the ordinary term is zero because both \(p(0)\) and \(Jp(0)\) are zero. Retain the earliest such active zero and reconstruct every later active zero by its relative head value. This is again a causal linear selection/reconstruction preserving (1) on all anchored and marked inputs. It leaves **at most one** active zero row, regardless of any earlier local dependence or nonzero scalar base there. No unanchored scalar input is used after this simplification. All seven nonzero ordinary labels retain a nonzero base. The anchored primitive laws imply the next commutators: write \(K=YT-TY-T^2\). Expanding (1) using \(xJp-J(xp)-J^2p=0\) gives
\[
 K(\beta p)\in W\mathcal P_2\quad(\deg p\le4),\qquad
 K(\beta p)\in W\mathcal P_3\quad(\deg p\le5),\qquad
 K(W)\in W\mathcal P_2 .
\tag{2}
\]
Here all scalar inputs are anchored. For the first inclusion, the degree-four scalar error is affine, so its clock shift and its marked advance cost at most quadratic, and the scalar advances of \(xp,Jp\) are quadratic. For the second inclusion these same costs are at most cubic. The same expansion gives \(K(W R)\in W\mathcal P_3\) for every affine polynomial \(R\): the three marked costs are at most cubic, and the special constant case gives the quadratic bound displayed in (2). All first-step outputs here have exactly the same zero-clock reconstruction rule as the inputs. No other zero-base or zero-weight row has been discarded.


## 3. The first four actual rows are distinct and head-live

Let \(a,b,c\) be the first three distinct nonzero labels occurring with nonzero base in the resulting array; at least seven such labels exist by §1. We first show its actual rows strictly before the third such debut consist just of the first two.

Take \(p=x(x-a)(x-b)\). Both \(\beta p\) and \(\beta xp\) are zero through the entire strict third-debut prefix, so their actual advances vanish there. Equation (1) gives the two affine error polynomials \(R,S\) of these advances. At each of the representatives of \(a,b\) their opposite primitive values are \(W R/\beta,W S/\beta\). The determinant is
\[
 \det\begin{pmatrix}Jp(a)&J(xp)(a)\\Jp(b)&J(xp)(b)\end{pmatrix}
           =\frac{a^3b^3(a-b)^3}{120}\ne0 .
\tag{3}
\]
This follows by integrating the cubic and quartic termwise. In particular both heads are nonzero and the affine polynomials \(R,S\) are independent. An interposed head-only row (zero \(\beta\), nonzero \(W\)) forces both polynomials zero at its label. So does a remaining zero-clock row with nonzero \(W\), since both scalar primitives are zero at zero. A second selected base-live row at either proper label has different normalized head \(W/\beta\) by trace independence; subtracting its identities at that label forces the same common root. All such possibilities contradict (3).

The third genuine proper weighted debut \(c\) is also head-live. Use the family of inputs
\[
          \beta x V_3(x) R(x),\qquad
                 V_3=(x-a)(x-b)(x-c),\quad \deg R\le2 .
\tag{4}
\]
All these inputs and outputs vanish through the strict fourth distinct weighted-debut prefix, including all zero-base or zero-clock rows. If the head at any of \(a,b,c\) were zero, the primitive evaluations \(J[xV_3 R](t)\) would all vanish at that nonzero label \(t\). This is impossible: with \(V_3=(x-t)V_2\), scale the integration variable by \(t\) to the unit interval. Vanishing against every polynomial of degree at most two contradicts positive definiteness of the \(x(1-x)\) Gram applied to the nonzero degree-two \(V_2\) after the same scaling. This does not require \(t>0\).

Furthermore, no unequal repeat of any one of these three proper labels can occur in that prefix. At such a retained repeat its local pair and the earlier pair are independent, so the two zero-output equations for each input in (4) imply that the common scalar primitive evaluation at that label is zero; the same Gram contradicts it. This includes a head-only repeat of an earlier base-live label. In contrast a fresh head-only label may genuinely be the fourth row. We do not try to exclude it by an unjustified fixed-grid determinant.

Thus after the first three actual rows \(a,b,c\), the actual fourth row is either (i) a new proper base-live label, or (ii) a fresh head-only label, possibly the unique active zero. In case (i), the anchored \(p=xV_3\) first has nonzero input at this row. Its quadratic commutator multiplier in (2) vanishes at the first three live head labels, hence vanishes entirely. Its actual fourth value is minus the squared diagonal times the first nonzero input, by lower triangularity. The diagonal is zero. If the fourth head were zero, the three marked laws for \(W,YW,Y^2W\) would force all taps to the three preceding distinct live heads zero, by their Vandermonde matrix. The anchored exact scalar primitive of \(x\) there would then be zero despite its nonzero base and nonzero clock. Contradiction.

In case (ii), interpolate the first three normalized head ratios by an anchored polynomial \(p\) of degree at most three. The input \(\beta p-W\) is zero at those first three rows and nonzero at the fourth: \(-W\) there, including an active zero of any scalar base. The quadratic commutator cap in (2) gives the same diagonal refund. The fourth head is nonzero by the case definition. The first four rows therefore have distinct clocks and live heads, with fourth diagonal zero. Only the first three are necessarily base-live and nonzero-clock.

## 4. Every possible fifth row is also explicit

There is a fifth row since seven distinct nonzero base-live labels occur. If it is a new distinct nonzero base-live label, take the scalar input \(\beta p\) where \(p=x\) times the product of the previously seen proper base-live label factors. Its degree is at most five and it vanishes at all earlier rows, even if row four is a head-only or active zero. Its commutator cap in (2), at most cubic, has four earlier distinct live-head zero evaluations, so is identically zero; the fifth diagonal is zero.

If row four was base-live proper, for every other placement interpolate the first four normalized head ratios \(W_i/\beta_i\) by an anchored polynomial \(p\) of degree at most four. Then the input \(\beta p-W\) vanishes at the first four and has nonzero fifth value: at a head-only or active zero it equals \(-W\), and at a proper repeat it follows from independence of its actual local pair and the earlier one. Its quadratic commutator gives the same refund.

Finally suppose row four was head-only or active zero at fresh label \(\xi\). Put \(R=x-\xi\), and interpolate
\[
                      p(x_i)=R(x_i)W_i/\beta_i
                        \qquad(i=1,2,3)
\]
by an anchored polynomial of degree at most three. The input \(\beta p-WR\) is zero at the first four. A fifth at \(\xi\ne0\) which is not a new proper base-live label would be head-only, dependent on the already retained head-only pair there, and cannot occur. A fifth at \(\xi=0\) cannot occur since the anchored compression retained at most one active zero. At any other head-only or active zero label the fifth value is \(-WR\ne0\). At a repeat of one of the first three proper labels, \(R\) does not vanish there, and the fifth value is nonzero by the independent pairs. These cases exhaust every placement other than the new proper weighted case already handled (including a new proper weighted row at \(\xi\ne0\)). The commutator cap for \(\beta p-WR\) is cubic by §2, and its first four live-head zeros again prove the fifth diagonal zero.

We have paid the explicit fourth and fifth in the actual anchored numerical bank, without discarding any fresh proper head-only row or assuming that it has nonzero scalar base.

## 5. Nested divided differences reject a fresh fifth head

This scalar argument uses the actual four- and five-row primitive banks just obtained. Normalize the first four head coordinates to one by diagonal similarity, and also the fifth if it is head-live. Denote the corresponding clocks by \(x_i\), and write \(\rho_i=x_i\beta_i/W_i\) in original compressed coordinates prior to head normalization. For a distinct head-live fifth label \(t=x_5\), this is defined even when \(\beta_5=0\); the first three \(\rho_i\) are nonzero, while the fourth may be zero. The first four head labels are distinct, and put \(z=x_4\).

Let \(\delta_m\) be the highest divided difference on the first \(m\) distinct clocks: its coefficients are \(1/\prod_{j\ne i}(x_i-x_j)\). For \(m=4,5\), the linear functional \(\delta_m T\) restricted to this prefix has no last-coordinate term because its last diagonal is zero. It annihilates powers \(1,x,\ldots,x^{m-3}\) in head-normalized coordinates by the marked laws (1) (the outputs have polynomial degree at most \(m-2\)). Hence \(\delta_m T=\kappa_m\delta_{m-1}\) on this prefix. Define \(B_j^{(m)}=\delta_m(x^j\rho)\). Applying the anchored scalar inputs \(x^{j+1}\) in (1), the highest divided difference kills their affine (at \(m=4\)) or quadratic (at \(m=5\)) errors, giving
\[
 ((j+2)\kappa_m-1)B_{j+1}^{(m)}
       =(j+2)\kappa_m x_m B_j^{(m)}
 \quad\begin{cases}0\le j\le3 &(m=4),\\0\le j\le4 &(m=5).\end{cases}
\tag{5}
\]
This uses \(\delta_{m-1}(x^j\rho)=\delta_m((x-x_m)x^j\rho)\).

Write \(M_j=B_j^{(5)}\), \(B_j=B_j^{(4)}\), \(k_4=\kappa_4\). We have \(\kappa_5\ne0\), as otherwise \(M_1,\ldots,M_5\) vanish and invertible five-node moments would give \(x_i\rho_i=0\) despite the nonzero first three. Set \(S=1/\kappa_5\). By (5) and the divided difference identity,
\[
 B_j=M_{j+1}-t M_j=\frac{S M_{j+1}}{j+2}\quad(0\le j\le4).
\]
Substitution in the fourth-row recurrence and use of the fifth-row recurrence gives
\[
 \big(((j+2)k_4-1)t-(j+3-S)k_4z\big)M_{j+2}=0
                  \quad(0\le j\le3).
\tag{6}
\]
If \(t\ne0\), then \(M_5\ne0\) by (5) backwards and the same moment rank argument. At \(j=3\), (6) forces \(k_4\ne0\). Its affine coefficient in \(j\) has nonzero slope \(k_4(t-z)\); therefore \(M_2,M_3,M_4=0\). Backwards recurrence gives \(M_1=M_0=0\), contradicting five-node Vandermonde rank and the nonzero first three \(\rho_i\). This proof includes a fresh nonzero head-only fifth label.

If \(t=0\), (5) yields exactly one nonzero term among \(M_1,\ldots,M_5\): at most one because \(j+2-S=0\) for at most one \(j\), and at least one by moment rank as before. Thus exactly one of \(B_0,\ldots,B_4\) is nonzero. It cannot be \(B_0\) alone or \(B_4\) alone by the four-node moments of \(x\rho\) or \(\rho\), respectively. An internal nonzero \(B_i\) forces \(k_4\ne0\) from the preceding recurrence and \(k_4=0\) from the following one because \(z\ne0\) (the new fifth label is zero and distinct from the fourth). This is also impossible. Thus every fresh head-live fifth is excluded even if its scalar base is zero.

## 6. The remaining fifth cases require a forbidden ordinary-mesh fourth contact

A fresh dormant fifth must have nonzero proper base and zero head; a zero-clock zero-head row was removed. All repeated fifth labels here are nonzero, by the anchored active-zero compression. Its row, restricted to the first four head-scaled coordinates, annihilates \(1,x,x^2\) by (1), as its own diagonal is now zero. If instead the fifth repeats an earlier proper label \(t\), take its row minus \(W_5\) times the earlier normalized head-one row at the same clock. This contrast likewise annihilates the three powers because the marked outputs cancel there. Its scalar-base coefficient \(\beta_5-W_5\beta_{\mathrm{old}}\) is nonzero by the retained pair independence; the fresh dormant case uses \(\beta_5\ne0\). The contrast has no fifth-coordinate tap by causality and its zero diagonal. Both give a functional proportional to \(\delta_4\) on the first four rows. Apply the six anchored scalar primitives through \(x^6\) in (1); their shared head errors cancel in a repeat and vanish in a dormant. Therefore
\[
          B_j=\lambda t^{j+2}/(j+2),\qquad j=0,\ldots,5,\quad \lambda\ne0.
\tag{7}
\]
Indeed the proportionality coefficient of the row must be nonzero by its nonzero scalar primitive at \(t\ne0\). Substitute (7) into (5) for \(m=4\). Two consecutive \(j\)'s force \(k_4=-1,\ t=z\). A fresh dormant label is thus impossible, and an unequal repeat must be of the fourth, with \(z=t\ne0\). If the fourth was a head-only row at \(z\ne0\), at this fifth repeat the scalar base must be nonzero by independence of the two selected local pairs. Consequently, in every surviving repetition case the four distinct nonzero head labels of the first four rows are **all actual ordinary mesh labels**: the first three by their bases, and the fourth either by its initial base or by the required fifth repeat.

But (7) says that the four-site moment functional \(\delta_4(\rho f)\) is a nonzero scalar multiple of integration against \(x\,dx\) on \([0,z]\), for all polynomials \(f\) of degree at most five. For \(V_4=\prod_{i=1}^4(x-x_i)\) this would give
\[
           J(xV_4)(z)=J(x^2V_4)(z)=0 .
\]
The exact moving-mesh certificate below excludes these simultaneous equalities for every four distinct nonzero roots of the actual reflected degree-seven ordinary hull and every chosen fourth, even if the initial fourth scalar base was zero. This completes the contradiction in all cases of the actual fifth row.


## 7. Exact characteristic-zero exclusion for the moving ordinary mesh

Write \(J_6,J_7\) for the following polynomials (here the subscripts distinguish them from the primitive operator \(J\)):
\[
\begin{aligned}
 J_6(x)&=1716x^6-5544x^5+6930x^4-4200x^3+1260x^2-168x+7,\\
 J_7(x)&=6435x^7-24024x^6+36036x^5-27720x^4+
               11550x^3-2520x^2+252x-8 .
\end{aligned}
\]
Termwise exact integration shows \(J_i\perp\mathcal P_{i-1}\) for \(x\,dx\) on \([0,1]\); their gcd is one. The replay checks these identities over the rationals. By positive definiteness of this weighted Gram, the orthocomplement of \(\mathcal P_5\) inside \(\mathcal P_7\) has dimension two. Its independent polynomials \(J_6,J_7\) therefore span it. Our actual reflected mesh hull, of degree seven by §1, is a nonzero scalar times \(J_7+\ell J_6\) for some real constant \(\ell\). No algebraicity or boundedness of this constant is presumed.

Suppose four distinct nonzero roots \(a,b,c,t\) of this hull satisfy the two repeated-contact integral zeros from §6 with \(z=t\). Use \(x=t s\), valid even for negative \(t\), and write
\[
       V_3(s)=(s-a/t)(s-b/t)(s-c/t)=s^3+u s^2+v s+w .
\]
The two primitive zeros, cancelling nonzero powers of \(t\), are
\[
           \int_0^1 s(s-1)V_3(s)\,ds=
           \int_0^1 s^2(s-1)V_3(s)\,ds=0 .
\]
These two linear equations give \(v=-u-6/7,\ w=u/5+8/35\). They are checked by exact integration of the monomials in the replay. Thus the cubic of the other three original roots must be
\[
 C(x)=x^3+utx^2+(-u-6/7)t^2x+(u/5+8/35)t^3 .
\tag{8}
\]
Since \(t\) is a root of \(J_7+\ell J_6\), the adjacent gcd-one guard gives \(J_6(t)\ne0\) and \(\ell=-J_7(t)/J_6(t)\). The cubic (8) divides
\[
       K(x)=\frac{J_6(t)J_7(x)-J_7(t)J_6(x)}{x-t} .
\tag{9}
\]
The division by \(x-t\) is an exact polynomial division over \(\mathbb Q[t]\), not division at the stage value \(x=t\). The three coefficients of the remainder of (9) by the monic (8), cleared by constant rational denominators and nonzero integer contents, must all vanish at the actual \(t,u\). They are polynomials in \(t,u\), each quartic in \(u\), of respective total degrees 16, 15, 14.

The three pair resultants of these remainder equations in \(u\), as univariate polynomials in \(t\), have exact degrees 92, 88 and 84. Their monic gcd over \(\mathbb Q\) is
\[
                   \operatorname{monic}\bigl(t^{16}J_6(t)^4\bigr).
\tag{10}
\]
The replay constructs the three remainder polynomials directly by polynomial division and computes these exact rational resultants and gcd; no enormous coefficient list is needed in the proof. If the three equations shared a real solution at actual \(t,u\), every fixed-size pair resultant would vanish at \(t\). This follows by common-root singularity of the specialized Sylvester matrix, even if a leading coefficient drops at the actual \(t\). Thus the gcd would vanish there by univariate Bézout. But \(t\ne0\) and \(J_6(t)\ne0\) were established before the elimination, contradicting (10).

This proves the required moving-mesh guard, with no unknown coefficient or clock specialized modulo a prime. It includes the fixed Lobatto mesh from \(C(2)\) but does not rely on it. Every fifth-row placement in the numerical array is now excluded, completing the claimed two-axis zero-pool closure.

### Replay

The direct pins are only the reverse-core ingress and zero-pool census. The new exact SymPy rational arithmetic checks polynomial orthogonality, the monic cubic relation, and the three resultant degrees and gcd. The true rooted-space binding, anchored causal trace compression, and divided-difference argument are mathematical. No new whole-tableau Lean-native certificate or unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
