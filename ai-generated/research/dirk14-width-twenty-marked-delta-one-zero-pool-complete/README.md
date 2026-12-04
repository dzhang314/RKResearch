# Complete zero-pool exclusion in the marked width-20 DIRK14 extra-seventh-direction case

**Scoped theorem.** There is no real ordinary lower triangular order-14 tableau of physical width 20 with \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19,\ f_7=8\) and every numerical pool of the true one-dimensional quadratic adjoint generator \(q\in\operatorname{Ann}E_{11}\) zero. In the actual grade-seven relation \(e_7=f_7+8-\delta\), this is the \(\delta=1\) branch. It does not exclude nonzero \(q\)-pools, the terminal \(\delta=0\) branch, or all real width 20.

Use \(F_j,E_j\) for genuine pure and ordinary spaces, grade equal to tree size minus one. Let \(C\) be the actual abscissa clock. The [marked zero-pool mesh](../dirk14-width-twenty-marked-delta-one-zero-pool-mesh/README.md) leaves exactly \(m=0,3,4,5\) weighted clean physical rows (nonterminal, \(b_i\ne0,\ q_i=0\)). Apart from the terminal, there are fourteen \(q\)-active rows in seven opposite-signed doubles, \(m\) matched zero-\(\mathbf b\) block indicators, and \(5-m\) literal joint-zero coordinate axes. The true rank-five invariant space \(U\) is their span. The actual \(F_6=U+\mathbb Rw\), \(F_7^0=U+w\mathcal P_1(c)\), \(F_7=F_7^0\oplus\mathbb RL_7(c)\), and \(F_5\subset U\) has rank four. All changes used for the adjoint normalization leave these original low stage spaces and physical chronology unchanged. The [prior moving norm](../dirk14-width-twenty-marked-zero-pool-four-clean-exclusion/README.md) excludes \(m=4,5\) and forces a degree-120 polynomial \(Q(u)=0\) at the latest actual clean clock for \(m=3\). Here we close \(m=0\) and \(m=3\).

## 1. Zero clean rows: the first three proper unmasked clocks give excessive rank

If \(m=0\), \(U\) is the literal five-axis coordinate space \(K\), and \(F_5\) has codimension one in \(K\). Use the true physical prefix through the first three distinct nonzero clocks \(a_1,a_2,a_3\) outside the five masks. They exist by exact scalar quadrature, since the masks carry zero ordinary weights.

If no outside origin occurs in this prefix, choose \(p(x)=\prod_{j=1}^3(x-a_j)t(x)\) with \(\deg t\le2\). Impose the one linear condition that the vector of its scalar values on the literal mask axes lie in \(F_5\); the allowed parameter subspace has dimension at least two. Subtract that vector from \(p(c)\), so the resulting actual input and its \(A\)-image vanish throughout the prefix. Thus a true grade-six pure error gives the values \(-Jp(a_j)\) at the three pivots. These values have rank at least two: on all degree-two multipliers their common kernel would give \(Jp\) of degree at most six with a zero at \(0\) and double zeros at all \(a_j\). But the trace of \(F_6=K+\mathbb Rw\) outside the mask has dimension only one.

If an outside origin occurs, take \(p(x)=x\prod_j(x-a_j)t(x)\), \(\deg t\le2\), and subtract its mask values using the full actual \(K\subset F_6\), with no linear restriction on \(t\). The same physical argument now gives a grade-seven pure error, vanishing at the outside origin and reading \(-Jp(a_j)\) at the three proper pivots. The outside trace of \(F_7\) has dimension at most three, and its value at that actual origin is a nonzero linear functional (it reads \(L_7(0)\ne0\)), so the errors with that value zero have rank at most two. Yet the three primitive values have rank three by four distinct double roots \(0,a_1,a_2,a_3\) in degree at most seven. This is also a contradiction. The mask is literal throughout, and the proof does not require the chronological clock values to be monotone or positive.

## 2. Three clean rows: one coefficient for all clean columns

Assume \(m=3\). Write \(L=L_7\), \(K_6(x)=K_6^{(1)}(x,1)\), \(S=K_6+(1/b_s-49)L\), as in the preceding norm. The actual terminal representation in the zero-pool proof is
\(\mathbf e_s=b_s S(c)+f_0\), \(f_0\in F_7^0=U+w\mathcal P_1(c)\).
At each of the four actual unmasked dirty doubles, both coordinates of every \(U\) vector vanish, the numerical clock is a root of \(S\), and the two \(w\)-values differ (their signed \(q w\)-pool is nonzero). Therefore the affine head multiplier of \(f_0\) vanishes at all those labels; it is zero, so \(f_0\in U\). In particular \(S(c)-\mathbf e_s/b_s\in U\) in original coordinates.

For each clean \(j\) at clock \(\xi\), the earlier true coordinate representation is
\(\mathbf e_j=H_j(c)+f_j+\lambda_j\mathbf e_s\), \(f_j\in F_6\),
where \(H_j(x)=S(x)/[(x-\xi)S'(\xi)]\) is the scalar cardinal. Apply \(C-\xi I\) and use \((x-\xi)H_j=S/S'(\xi)\). The terminal term can be removed exactly (everything else concerned is terminal-zero), giving \((C-\xi I)f_j\in U\). But \(F_6=U+\mathbb Rw\) and \(Cw\) exits \(F_6\), so \(f_j\in U\).

Let \(\Lambda(v)=q^{\mathsf T}(w\odot v)\) on \(U\). It kills \(F_5\) by grade eleven and is nonzero on every masked dirty double, so \(F_5=\ker\Lambda\). The coefficient of \(L(c)\) in the \(F_7\) decomposition of \(Av\) for \(v\in U\) kills \(F_5\) (since \(AF_5\subset F_6\)), so it is one fixed multiple of \(\Lambda\). At every \(q\)-active physical row \(f_j=-H_j(c)\), even if that coordinate shares the numerical clock with the clean row. The signed \(q w\)-pools at the seven dirty labels kill scalar degrees through five; on polynomials of degree at most six their functional is therefore one fixed multiple, say \(\sigma\), of the leading degree-six coefficient, by the Lagrange cardinal formula. It follows \(\Lambda(f_j)=-\sigma[ x^6]H_j\). Likewise the \(L(c)\)-coefficient of \(A H_j(c)-JH_j(c)\) depends only linearly on \([x^6]H_j\), since the degree-at-most-five scalar inputs have pure errors in \(F_6\). The last column is zero, so for a single real constant \(\gamma\), independent of the clean column,
\[
                   A_{ij}=(JH_j)(c_i)+\gamma [x^6]H_j\,L(c_i)
                            \quad (i,j\text{ clean}).
\]

Write \(a,b,u\) for the three clean clocks in their actual chronological order. The earlier row at \(a\) has both \(A_{a,b}=0\) and \(A_{a,u}=0\). Clearing the corresponding cardinal slopes \(S'(b),S'(u)\) cancels the common correction and gives
\[
            \int_0^a \frac{S(x)}{(x-b)(x-u)}\,dx=0 .
\]
Indeed the difference of the two individually polynomial quotients is \((b-u)S(x)/((x-b)(x-u))\), with \(b\ne u\). This extra equation differs from the previous same-column ratio test; the latter still pays \(Q(u)=0\).

## 3. Exact second resultant

Put \(B_u(x)=[K_6(x)L(u)-K_6(u)L(x)]/(x-u)\), of degree six with leading coefficient \(-3432K_6(u)\). At the actual latest clean \(u\), it is \(L(u)S(x)/(x-u)\). Normalize to monic \(B\); this is legal by the already paid \(K_6(u)\ne0\). Define the polynomial
\[
                         T_b(x)=\frac{B(x)-B(b)}{x-b}.
\]
The actual \(a,b\) satisfy \(B(b)=0,\ T_b(a)=0,\ JT_b(a)=0\), by distinctness and the extra integral. We show this system has no algebraic solution with \(Q(u)=0\).

The certificate uses the degree-preserving primes 1009, 1013 and 1019. For each irreducible factor of the exact residual \(Q(u)\) modulo a prime, form the finite extension field having a root \(u\) of that factor; all factors and multiplicities are checked. Over this field \(B\) is a monic degree-six polynomial with simple roots and the kernel denominator is a verified unit. In the six-dimensional algebra obtained by further adjoining \(b\) modulo \(B(b)\), compute \(\operatorname{Res}_x(T_b,JT_b)\). This element is a unit in **every** factor field case. Fast computes the Sylvester determinant with unit pivots in that algebra. Direct uses the independent Euclidean resultant recursion and unit-leading remainder checks, then both verify a Bézout inverse modulo \(B(b)\). Thus the exact modular equations for the displayed three zeros are impossible.

To lift this check, all roots \(u\) of the rational \(Q\) are algebraic and integral at a place over any of the used primes, because its denominator and leading coefficient are units there. The guard \(K_6(u)\) is nonzero after reduction since its polynomial is coprime to the mod-prime reduction of \(Q\). Hence the coefficients of the normalized monic \(B\) are integral in this place and so are each candidate \(a,b\), as roots of \(B\). The coefficients of \(T_b\) are polynomial in \(b\) and coefficients of \(B\); its primitive only divides by \(1,\ldots,6\). Therefore the exact simultaneous equations would survive in the algebraic residue extension at that place. This contradicts the finite-field resultant. We do not assume different real roots must reduce to different roots: \(T_b(a)=0\) is itself an integral equation and was already obtained in characteristic zero. No real clock is arbitrarily evaluated in a finite field.

Thus \(m=3\) is impossible. With the earlier \(m=4,5\) obstruction and the explicit zero-clean proof, the zero-pool census is exhausted for precisely the original terminal-marked \(\delta=1\) flag of this note.

## Replay

Both computations use FLINT finite fields, with independent determinant and remainder paths. The packet pins the exact rational \(Q\) certificate and verifies degree preservation, normalized guards, every irreducible component, and every resultant unit. The triangular and grade arguments are mathematical, not a new native Lean whole-tableau proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
