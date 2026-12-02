# Real DIRK14 width 19: exclusion of the later escaping invisible affine pole

This closes the next chronological band of the real width-19 literal-terminal-one C(2), full-\(E_{11}\) \(M_5\) chart with \(k=1,z=2\), nonzero numeric-pooled reverse head, invisible \(d\in U_r\), saturated \(f_5=4\) and escaping \(F_4\ne U_f\). Use the exact [escaping affine pole](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md) and the [later pole square](../dirk14-m5-invisible-later-pole-first-diagonal/README.md). In this packet the first exceptional complementary \(\tau\) class occurs strictly between the fifth and sixth weighted nonzero clean classes in **reverse-last order**. A second exceptional class can occur either side of the sixth. The [early](../dirk14-m5-invisible-early-pole-exclusion/README.md) and [middle](../dirk14-m5-invisible-middle-pole-exclusion/README.md) exclusions handle all earlier placements. Consequently in the specified escaping invisible chart, **both exceptional classes must be after the sixth** weighted nonzero clean class in reverse-last order. The assertion does not apply to the invariant invisible chart or improve the unrestricted stage bound.

Let \(x=c,\ y=1-c,\ \lambda=1-\tau\), with \(L(1-y)=\lambda-y\). Work with the actual class quotient \(N'=\pi N E\) in which \(\pi\) sums covectors on the literal classes and \(E\) inserts at their **last physical reverse representatives**. This is a triangular matrix in that class chronology, and neither signed physical copy is contracted in the original tableau. The class covectors are \(\beta=\pi b\) in reverse numbering and \(W=\pi q\). The eight ordinary class pools are the exact positive Lobatto weights; the \(h\)-mask, heads and exceptional complementary classes have zero ordinary pools. The literal terminal has \(W=0\), as does the \(h\)-mask; every off-pole head and both exceptional complementary classes have \(W\ne0\). A \(W\) read means a **class** value even when there is another unequal class at the same clock.

## 1. Fixed pencil, true cutoffs and a mixed-contact interface

The first six actual weighted nonzero clean clocks in reverse-last order are the six interior roots of \(D=L_7'/56\), \(G=xD\); the origin class \(y=1\) is last in that order. Write \(X_j=(r_1,\ldots,r_j)\) for prefixes of these clocks, \(z_0=r_6\), \(e=r_5\), and \(F_j(y)=\prod_{r\in X_j}(y-r)\) for their monic hulls. Put \(p_j=y F_j\), \(I_j=Jp_j\), \(Jp(y)=\int_0^y p\). At each weighted nonterminal clean clock the actual signed residue gives
\[
 \beta_r/W(r)=\mu(\lambda-r)V_r,\qquad
 V_r=P(1-r)G'(1-r)\beta_r,\quad \mu\ne0 .
\]
Here \(P\) is the actual head fit; it is coprime to \(G\). In particular the true \(V_r\) and \(\lambda-r\) at these clean clocks are nonzero.

From the later square proof, the first-two contact, j=5 contact, and sixth extension give three independent homogeneous linear conditions on \(P\in\mathcal P_4\). Use the resulting **later pencil**, not the prior middle pencil. The j=5 contact is that \(V_r I_5(r)\) fits a degree-at-most-three polynomial \(T(y)\) on \(X_5\); the sixth extension is that it does so also at \(z_0\). Fix the following basis of the real two-dimensional nullspace. As the first three coefficient columns are independent, take \(P_0\) with coefficient of \(x^4\) equal to their determinant and coefficient of \(x^3\) zero; take \(P_\infty\) with coefficient of \(x^3\) that same determinant and coefficient of \(x^4\) zero; the three lower coefficients in each are the corresponding Cramer numerators. Thus \(P=P_0+tP_\infty\) up to scale, or the degree-drop cubic \(P_\infty\).

The actual projected error of \(p_5=yF_5\) is \(-\mu W(\lambda-y)T(y)\), because the first exceptional class comes before the sixth and its ordinary input vanishes through it. At any off-pole head before the sixth, the numerical and scalar weighted outputs of \(p_5\) are both zero, so its clock is a real root of \(T\). Here \(T\ne0\): at the least numerical \(r\) in \(X_5\), \(I_5(r)\ne0\) by sign, and \(V_r\ne0\). As there is one off-pole head class per off-pole head clock, there are **at most three** such classes before the sixth. We divide into \(0,1,2,3\) according to the number strictly before the **fifth**.

For \(p_4=yF_4\), let \(U(y)\) be the degree-at-most-three interpolant to \(V_r I_4(r)\) for \(r\in X_4\), \(u=[y^3]U\), and set
\[
                  R(y)=(\lambda-y)U(y)+u F_4(y).
\]
The actual grade-six projected error of \(p_4\) is \(-\mu W R(y)\), by the true head cap \(\mathcal P_3\) and its four first weighted values. The leading terms cancel in this displayed representative, so it indeed has degree at most three. Thus every off-pole head before the fifth has clock a common root of \(R,T\). This does **not** suppose \(R\) has a factor \(\lambda-y\), which would be unpaid in this placement.

We will match coefficient spaces through actual prefixes. For \(f\in\mathcal P_2\), \(N'(W f)\in W\mathcal P_3\) by the true \(M_5\to M_6\) advance; for \(f\in\mathcal P_3\), the true \(M_6\to M_7^0\) advance instead gives \(W\mathcal P_4\). The true physical origin has zero reverse row. The difference of a lift \(q f\) from its reinserted projected covector is a repeated-class vector in \(U_r\); its advance is in \(M_4\) and cannot enlarge either cap. Similarly the actual projected weighted primitive error for scalar \(p\) of degree at most \(4\) or \(5\) lies in \(W\mathcal P_2\) or \(W\mathcal P_3\), respectively, including the repeated-class correction. If \(\mu W f\) and \(\beta p\) agree on a prefix, triangularity identifies their numerical outputs there. Subtracting off the true primitive error gives a polynomial head covector whose first weighted values are \(\beta Jp\), and whose value is zero on the actual unweighted classes in the matching prefix. The terminal input in this assertion uses \(p(0)=0\), not an arbitrary change to its ordinary weight.

## 2. No head before the fifth

If no off-pole head precedes the fifth in reverse-last order, the exact physical forward proof of [middle no-head exclusion](../dirk14-m5-invisible-middle-pole-cubic-list/README.md), §§1–3, applies with precisely its real assumptions **except** that we now substitute the later pencil above. The absence of heads before fifth is the only chronology that proof of the no-head condition uses, once a fixed pencil is supplied. For clarity here is the needed stage ledger.

Let \(\alpha=1-z_0\) and \(\zeta=1-e\) be the first and second interior clean forward clocks. Use the true grade-five clean \(\Theta=(C-\tau)(P(c)-v-\gamma h)\), shifting by \(h\) to clear its actual mask, and the grade-seven \(\Xi=C(C-\alpha)\Theta\). At the earliest physical representatives of every off-pole head and of \(\alpha\), \(\Xi\) is zero through those rows, so \(Y=A\Xi\) is zero there too. On the \(\zeta\) clean row its input is nonzero (all \(\zeta,\zeta-\alpha,\zeta-\tau,P(\zeta)\) are nonzero). Write the two primitives \(J[x(x-\alpha)P]\), \(J[x^2(x-\alpha)P]\) in forward \(x\), and anchor each at \(\alpha\) by \(K_j=H_8(\alpha)I_j^{\rm fwd}-I_j^{\rm fwd}(\alpha)H_8\), \(H_8=L_6+L_7\). The single real grade-eight scalar leak is fixed by the zero at \(\alpha\). The seven head zeros and \(G+SP=\omega H_{\rm off}\) imply
\(K_1-\tau K_0\equiv G(\nu+\nu' x)\bmod P\).
If \(P\) is cubic the right multiplier is only constant; the \(3\times3\) fixed remainder determinant excludes that cubic.

For quartic \(P\), set \(D_1=\det(K_1,K_0,G,xG\bmod P)\). Apply the true grade-nine commutator \(K_A\Xi=(CA-AC-A^2)\Xi\), zero through those same physical \(\alpha\)/head representatives. The genuine grade-nine scalar terms lie in \(\operatorname{span}(H_8,H_9)\), \(H_9=L_5+L_6\), because the true \(E_9\) has the numerical head/core band \(B_9\) plus one genuine localized grade-nine pole vector. Existence of that vector uses exactly the signed local two-class square as in the cited proof, not visibility: if \(q[w(v-P)]\ne0\) it supplies the vector, and otherwise \(w\) is true grade four and some actual \(w u_f\) must have nonzero local \(q\) or \(w^2=wP\) contradicts the nonzero terminal remainder. The commutator scalar at \(\alpha\) is zero; if it is nonzero as a polynomial it is a multiple of \(H_8(\alpha)H_9-H_9(\alpha)H_8\). Its seven actual head zeros then give \(D_K=\det(H_8(\alpha)H_9-H_9(\alpha)H_8,G,xG,x^2G\bmod P)=0\). If instead the scalar polynomial is zero, the true negative-square commutator on the first \(\zeta\) row refunds its original physical diagonal, so \(A\Xi(\zeta)=0\). This demands the same \(D_1\) rank defect with the row \((K_1(\zeta),K_0(\zeta),0,0)\) appended.

The replay recomputes these determinants on the **later** pencil. Their known degree bounds \(7,6,7\) follow by adjoining the coefficients of \(P x^i\) as in the cited proof (the finite-chart leading coefficient of \(P\) is fixed). The two forbidden affine factors \(P(0),P(\alpha)\) divide \(D_1,D_K\) exactly by their vanishing head/anchor column evaluations. After dividing them, the computed all-order modular gcd is one, and \(D_1\) together with the four appended minors also has gcd one (the checked full leading degrees justify the characteristic-zero inference). Thus all no-head cases are excluded; neither commutator assumption was selected by numerical fitting.

## 3. Exactly one head before the fifth

Let \(\xi\) be its reflected clock. Let \(T_0=T\) for the fixed \(P_0\) and \(T_\infty=T\) for \(P_\infty\). The two fixed polynomials are coprime by the exact replay. Since any true \(T\) must vanish at \(\xi\), **including the degree-drop fit**, the actual projective \(P\) is represented by
\[
    P_\xi(x)=T_\infty(\xi)P_0(x)-T_0(\xi)P_\infty(x).
\]
Hence all \(V_r\) are now fixed polynomials in \(\xi\) of degree at most three. In the rest of this section evaluations as polynomials in \(\xi\) use this projective choice. The common normalization of \(V_r\) is immaterial to the exact residue scale \(\mu\). The replay verifies \(I_5(r)\ne0\) at every \(r\in X_5\). Thus a genuine \(\xi\) is distinct from all those knots: otherwise \(T(r)=V_r I_5(r)\ne0\). In algebraic manipulations at a **formal** \(\xi=r\), the corresponding \(V_r(\xi)=0\), because the chosen \(P_\xi\) makes \(T(\xi)=0\) identically. Also \(V_a,V_b\) for the first two weighted clocks \(a,b\) are nonzero multiples of each other, by the first-two contact and the fixed no-doubling guards. Write \(\Gamma(\xi)=V_a(\xi)/[(\xi-a)(\xi-b)]\), a fixed polynomial nonzero at any actual \(\xi\).

Take \(f(y)=(\lambda-y)(y-\xi)\). For \(m=4,5\), let \(p^{(m)}\) be anchored of degree at most \(m\) with values \((r-\xi)/V_r\) at \(r\in X_m\). The two actual inputs \(\mu W f,\ \beta p^{(m)}\) agree through all first \(m\) weighted classes and through the unique early head \(\xi\). There is no exceptional class before the fifth, so this is true whether the one head is before or after the fourth. Ordinary zero at the head, mask silence and the terminal anchor are as in §1. The difference of the model-adjusted outputs is \(W\) times degree at most three, since \(\deg f=2\) and the primitive caps are two or three, respectively. Its normalized clean readings at \(r\in X_m\) are \((\lambda-r)V_r J p^{(m)}(r)\) and it vanishes at \(\xi\). Let \(U_m^*(y)\) be the degree-at-most-\(m-1\) interpolant of \(V_r Jp^{(m)}(r)\), **cleared by multiplying by the nonzero product of the \(V_r\) on \(X_m\)**. This rescales its whole difference, so no ratio is changed. Put \(u^*=[y^3]U_4^*\), \(v^*=[y^4]U_5^*\), \(w^*=[y^3]U_5^*\), \(s_5=\sum_{r\in X_5}r\). The four-node representation gives \((\lambda-\xi)U_4^*(\xi)+u^*F_4(\xi)=0\). The five-node representation initially has degree at most four; its actual degree at most three gives \((\lambda-s_5)v^*=w^*\), and its zero at \(\xi\) gives \((\lambda-\xi)U_5^*(\xi)+v^*F_5(\xi)=0\).

Eliminate \(\lambda-\xi\) against the true \(R\) zero, without dividing by \(u\) or \(U(\xi)\). Since \(F_4(\xi)\ne0\), the following three fixed polynomials must vanish:
\[
\begin{split}
 C_4 &= u^* U(\xi)-u U_4^*(\xi),\\
 C_5 &= v^*u F_4(\xi)+\big((s_5-\xi)v^*+w^*\big)U(\xi),\\
 C'_5&=(\xi-e)v^* U(\xi)-u U_5^*(\xi).
\end{split}
\]
Here \(U,u\) are the actual preceding p\(_4\)-nodal fit and its leading coefficient from §1.

The exact common factor removed in the replay is \(F_4(\xi)^2\Gamma(\xi)\). This divisibility is **proved in characteristic zero**, not inferred by guessing a modular saturation. In each term of the cleared \(U_m^*(y)\) interpolation, the \(\xi\)-scalar factors are an outer \(V_r\) from the output node, the numerator \((t-\xi)\) from the input node \(t\), and the product of all \(V_s\) for \(s\ne t\) in \(X_m\). The latter two factors contain \(F_m(\xi)\Gamma(\xi)\) termwise: each \(V_s\) has its own fixed root \(s\), and at least one of the proportional \(V_a,V_b\) remains, each carrying \(\Gamma\). Dividing these factors termwise retains the outer \(V_r\). At \(y=\xi=r\in X_m\) this factor is zero in the sole remaining cardinal term. Thus evaluation of the quotient carries an additional \(F_m(\xi)\). The unstarred \(U(\xi)\) itself carries \(F_4(\xi)\) by the same output-node property. The three displayed contacts therefore all contain \(F_4^2\Gamma\), which is nonzero at any actual head. The raw degree bounds are \(18,22,22\): the top \(y^3\) terms cancel in \(C_4\), and the top products \(u v^*\xi^4\) cancel in each of \(C_5,C'_5\). The divided degree bounds are \(9,13,13\); the modular leading coefficients preserve them. The replay gives **gcd one** of the three divided polynomials on every fixed tuple at both primes, so no true common root remains.

## 4. Three early heads, or two with degree-two \(T\)

Write \(a,b,c,d_4=r_1,r_2,r_3,r_4\) and retain \(I_4(r)=J[y F_4](r), I_5(r)=J[y F_5](r)\). The fixed four-row matrix
\[
            \mathcal D=(I_4(r),\ r I_4(r),\ I_5(r),\ r I_5(r))_{r\in X_4}
\]
is nonsingular on each of the \(720\) ordered choices by the exact replay. If three heads are early, \(T\) and \(R\), both of degree at most three, share those three distinct actual roots; \(R\) is proportional to \(T\), allowing scalar zero. If two heads are early and \(T\) has degree at most two, it has exact degree two and \(R/T\) is affine; again allow a zero quotient. In either case the actual four weighted evaluations and \(V_r\ne0\) give
\[
        (\lambda-r) I_4(r)=(b_0+b_1 r) I_5(r) .
\]
This contradicts nonsingularity of \(\mathcal D\), since the coefficient of its second column is nonzero. This is a real root-count/chronology test, not a rank of unknown stage coefficients.

## 5. Two early heads with degree-three \(T\)

The two actual distinct head roots of \(R,T\) have monic hull \(B(y)\) of degree two. Let \(\xi\) be the remaining (real) root of \(T\), allowed to coincide with one of those heads. Since \(R\) is divisible by \(B\), division gives
\[
         (\lambda-r)(r-\xi) I_4(r)
                   =(b_0+b_1r) I_5(r)\qquad(r\in X_4)
\]
from the same true four weighted values, with the leading scale of \(T\) absorbed in \(b_0,b_1\). Thus \(-\lambda\xi,\lambda+\xi,-b_0,-b_1\) are the four coefficients of the unique solution of the fixed system
\[
              \mathcal D\,v=(r^2 I_4(r))_{r\in X_4}.
\]
In particular \(\xi\) satisfies the fixed monic quadratic \(Q_2(\xi)=\xi^2-v_1\xi-v_0=0\), and \(\lambda=v_1-\xi\), using zero-based coordinates \(v_0,v_1\) for the first two entries. No assumption of distinctness between \(\lambda\) and \(\xi\) is needed.

Here too \(P_\xi=T_\infty(\xi)P_0-T_0(\xi)P_\infty\) is the genuine projective fit, by the same fixed coprimality guard. Use \(M(y)=T(y;P_\xi)/(y-\xi)\), the exact synthetic quotient (there is no residue). At a true solution it has degree two and the two distinct early head roots; its leading coefficient need not be normalized. Match the true degree-three \(f(y)=(\lambda-y)M(y)\) through the fifth with \(p(0)=0,\ p(r)=M(r)/V_r\) at all five weighted nodes. Again this matches through both early heads, the terminal anchor and any mask; no exceptional class is earlier. The true difference of the two model-adjusted outputs is \(W\) times a polynomial of degree at most four by the \(M_6\to M_7^0\) and degree-five scalar grades in §1. After clearing the nonzero product of the five \(V_r\), its unique five weighted values are the scaled \((\lambda-r)V_r Jp(r)\). It has both actual early head roots and must therefore be divisible by \(M\).

This is a fixed pseudo-remainder test over the quadratic in \(\xi\). Substitute \(\lambda=v_1-\xi\), and evaluate the coefficients of the degree-four interpolation **modulo the monic \(Q_2\)**. Multiply by the leading coefficient of \(M\) and cancel each top \(y\) power in turn, from degree four down to two; the final degree-zero and degree-one \(y\) coefficients must both vanish at \(\xi\). This test never divides by the leading coefficient of \(M\) or by a moving node. The replay gives gcd one of the two resulting \(\xi\) remainders and the fixed monic quadratic for every ordered tuple at both split primes. Because \(Q_2\) is monic at the primes and all divisions in its coefficients are fixed unit guards, this excludes every characteristic-zero simultaneous root, without a discriminant assumption. Thus neither real root of any surviving quadratic can pay the actual two-head prefix.

There are no other cases: at most three distinct off-pole head labels precede the sixth and thus also the fifth. This proves the stated chronological exclusion.

## Replay

Run `python3 -B replay.py`, `lean -j1 LaterPlacement.lean`, and `sha256sum -c SHA256SUMS`. The \(720\) tuples at each prime exhaust the first five orders of the six fixed interior roots. The standalone replay checks fixed degrees, rank, gcd and denominators for each of the cases in §§2–5 at the two distinctly splitting primes. In using modular gcd, at least one polynomial has fixed full degree with leading unit (or the quadratic is monic); a monic characteristic-zero common factor would then remain a nonconstant common factor after reduction at a prime of the splitting field. All forbidden factors removed from the one-head contacts were proved exactly before reduction. No unknown physical node, ordinary weight, pole, head, or unproved projective solution is specialized modulo a prime. The module-style scalar file checks only the displayed denominator-free eliminations.


The fixed products are separated by case:
* **Zero head**, the degree-drop \(3\times3\) gate and the six finite-chart leading coefficients: \((8481,152097,48349,26934,169466,44512,129832)\) modulo \(202751\), and \((63714,107775,148691,119723,147135,1225,60235)\) modulo \(202987\).
* **One head**, the basis-\(T\) resultant, leading coefficient of \(\Gamma\), and three saturated leading coefficients: \((182716,175841,101577,120986,120986)\) and \((202054,42317,39616,140293,140293)\).
* **Two or three heads**, the fixed four-node determinant, the degree-two/degree-one two pseudo-remainder resultants, and the quadratic norm of the quadratic-hull leading coefficient: \((867,176006,27536,99169)\) and \((65024,166900,168514,119540)\). The pseudo-remainder proof itself does not require that last leading-coefficient norm.
