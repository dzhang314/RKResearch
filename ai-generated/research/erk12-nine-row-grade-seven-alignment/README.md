# The fixed ERK12 prefix needs a tenth pure direction at grade seven

The matrix \(H_9\) is the literal unit-clock nine-stage decoder, the
first output of [front()](../erk12-twenty-f9-r4-radau-eleven/profiles.py)
with no dilation. The [published 20-stage tableau](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md) uses \(H_9/2\) as its leading block. The scale \(\rho\) here is relative to \(H_9\), not to that published block:
\[
       A_{1:9,\,1:9}=\rho H_9,\qquad
       T\coloneqq A/\rho,\qquad 0\ne\rho\in\mathbb R .
\tag{N}
\]

**Result.** Suppose a real, 19-stage explicit Runge–Kutta tableau of order twelve has the leading block in (N). Assume the [rank-\((5,7)\) branch](../erk12-nine-row-first-profile-departure/README.md), meaning pure ranks five and seven at grades five and six. Then its grade-seven pure rank is **ten**, and its first backward residual vanishes:
\[
                 \mathbf b^{\mathsf T}A=\mathbf b^{\mathsf T}(I-C),
                 \qquad C=\operatorname{diag}(A\mathbf1).
\tag{1}
\]
This is the meaning of *aligned* here. Neither the rank-\((5,8)\) branch nor other nine-row heads are treated. The real ERK12 interval remains 19–20.

The key step rules out grade-seven pure rank nine: two actual rooted-weight identities would prevent the second independent profile from ever appearing. It applies whether the first profile appears immediately at stage ten or later.

## 1. Two identities would lift at pure rank nine

Use \(T\) from (N) and the normalized stage data \(\mathbf x=T\mathbf1\), \(X=\operatorname{diag}(\mathbf x)\) from the first-departure proof. A grade is rooted size minus one; the pure space \(F_j\) is spanned by the weight vectors through grade \(j\) with their nominal polynomial evaluations subtracted. Define the defects and the two profile vectors by
\[
\begin{aligned}
 \mathbf d&\coloneqq T\mathbf x-\tfrac12 X\mathbf x,&
 \mathbf e&\coloneqq TX\mathbf x-\tfrac13X^2\mathbf x,&
 \mathbf z&\coloneqq T\mathbf e,&
 \mathbf w&\coloneqq TX^2\mathbf e,\\
 K(u)&\coloneqq u(u-\tfrac12)(u-1),&
 Q(u)&\coloneqq(u-\tfrac13)(u-\tfrac23),&
 P(u)&\coloneqq -30+(586u-1220u^2+815u^3)/3,\\
 \mathbf h&\coloneqq(X-\tfrac12I)(X-I)(\mathbf x+27\mathbf e),&
 \mathbf v&\coloneqq K(X)Q(X)\mathbf1,&
 \mathbf u&\coloneqq\mathbf h-\tfrac92\mathbf v .
\end{aligned}\tag{2}
\]
On the head both \(\mathbf h,\mathbf v\) vanish. At the [first row where they are not both zero](../erk12-nine-row-first-profile-departure/README.md), their ratio is \(9/2\), the abscissa is \(x_* \coloneqq 90/181\), \(d_i=0\), and \(e_i=-122850/5929741\). The remaining entries \(z_i,w_i\) there coincide with the published exact tenth-row witness: the grade-six identities determine \(z_i\), and \((T\mathbf v)_i=0\) determines \(w_i\), since every earlier entry of \(\mathbf v\) is zero. Thus those entries are fixed even if the first departure occurs later than ten.

The seven basis vectors of \(F_6\), in the order \(\mathbf d,\mathbf e,X\mathbf e,X^2\mathbf e,\mathbf z,X^3\mathbf e,\mathbf w\), together with \(TX^3\mathbf e\), have minor \(1/124937789194027008\) on head rows 2–9. A ninth pure vector of grade seven is
\[
        (X-\tfrac13 I)(X-\tfrac12 I)(X-\tfrac23 I)(X-I)\mathbf e.
\tag{3}
\]
It vanishes on the head but not at the first departure. Hence restriction to the head and that row has pure rank at least nine. At rank nine the restriction is injective. In particular any grade-seven pure identity true there holds on every physical row.

The two needed identities are, with \(N_*(u)\coloneqq(u-\tfrac13)(u-\tfrac12)(u-\tfrac23)(u-x_*)\),
\[
\begin{aligned}
 (X-\tfrac12I)\left(\mathbf w+
           \frac{81X^2-85X+20I}{18}\mathbf e\right)
    &=-\frac{\mathbf d}{729}
      -\frac{67}{90}\left(\mathbf z-\tfrac12X\mathbf e+\tfrac{\mathbf d}{27}\right),\\
 \frac{90500}{273}N_*(X)\mathbf e
    &=\left(\tfrac12 XP(X)+3X\right)\mathbf e
          -\mathbf e\odot\mathbf z-6\mathbf z-\frac{485}{2187}\mathbf d .
\end{aligned}\tag{4}
\]
Their grade budget is exact: \(X\mathbf w\) has grade seven, \(\mathbf e\odot\mathbf z\) has grade \(3+4\), and a quartic clock multiple of \(\mathbf e\) has grade \(4+3\). Extension and rooted sum justify these operations on genuine tree combinations. Both identities are pointwise in \(x_i,d_i,e_i,z_i,w_i\); their verification on the head and the published profile therefore covers any first-departure placement. The replay checks them by rational substitution and independently recomputes the pure ranks of the two prefixes on all 200 rooted trees through eight vertices. It does not solve for a notional moment profile.

## 2. Those identities would prevent a second independent profile

A second independent profile is precisely the first nonzero entry of \(\mathbf u\). At normalized abscissa one both \(\mathbf h,\mathbf v\) are zero. If \(d_i\ne0\), the preceding grade-six reduction fixes \(x_i=1/3\), \(e_i=-1/81\), again making both zero. At the remaining abscissae, \(d_i=0\), \(z_i=x_i e_i/2\), and \(e_i\in\{0,P(x_i)\}\).

If \(e_i=P(x_i)\ne0\), the right side of the second identity in (4) is zero, so \(N_*(x_i)=0\). All four possible clocks give \(u_i=0\), by (2). Thus a nonzero \(u_i\) requires \(d_i=e_i=z_i=0\). In that case
\[
                   u_i=-\tfrac94 x_i^2(x_i-1)^2(2x_i-1).
\tag{5}
\]
Therefore \(x_i\notin\{0,1/2,1\}\). The first identity in (4) forces \(w_i=0\).

Now take the first such nonzero entry of \(\mathbf u\). Strict triangularity gives \((T\mathbf u)_i=0\). But the exact grade-six transitions of the first-departure proof, applied to the combination (2), give at \(d_i=e_i=z_i=0\)
\[
           (T\mathbf u)_i=-\tfrac34 x_i^3(x_i-1)^3+\tfrac{81}{4}w_i .
\tag{6}
\]
This cannot vanish at \(w_i=0\) and \(x_i\notin\{0,1\}\). Thus at pure rank nine no second independent profile can occur. The order conditions require such a profile. To see this directly, apply the two linear combinations of elementary weights \(\mathbf b^{\mathsf T}\! T\mathbf u\) and \(\mathbf b^{\mathsf T}\! T^2\mathbf u\). These use trees of sizes at most seven and eight, respectively. The nominal polynomial of \(\mathbf u\) is (5), and its primitive is \(-3x^3(x-1)^3/4\). Rescaling the two integrals to the original clock gives
\[
 \mathbf b^{\mathsf T}\! T\mathbf u=-\frac{3}{4\rho^6}I_0,
 \qquad
 \mathbf b^{\mathsf T}\! T^2\mathbf u=-\frac{3}{4\rho^7}I_1,
 \qquad
 I_j\coloneqq\int_0^1 t^3(t-\rho)^3(1-t)^j\,dt
 \quad(j=0,1).
 \tag{6a}
\]
If \(\mathbf u=0\), both integrals vanish, but
\((1-\rho)I_0-I_1=\int_0^1 t^3(t-\rho)^4\,dt>0\).
Thus \(F_7\) has dimension at least ten.

## 3. The surviving dimension and backward constraint

Let \(E_7\) be the actual span of the normalized Butcher weight vectors through grade seven. Write the remainder of this argument in the original scaling: dilation does not change any of the spaces. The scalar columns of degree at most five are independent modulo \(F_7\). Indeed, if \(p(C)\mathbf1\in F_7\) and \(\deg p\le5\), purity at the original zero first row entails \(p(0)=0\). Write \(p(t)=tq(t)\), \(\deg q\le4\). The genuine order-twelve product test of \(p(C)\mathbf1\) with \(q(C)\mathbf1\) is paid at \(7+4=11\). It makes the ordinary quadrature of \(tq(t)^2\) zero, so \(\int_0^1 tq(t)^2\,dt=0\) and \(p=0\). Thus \(\dim E_7\ge\dim F_7+6\).

For completeness, let \(L_j\) be the span of actual backward defects of word length at most \(j\): a row \(\mathbf b^{\mathsf T}\) acted on by a word in \(A,I-C\) minus the row \(\mathbf b^{\mathsf T}p(I-C)\) with the same continuous polynomial. Starting at 1, the continuous operations are integration from zero and multiplication by the variable in the reflected clock. Integration by parts and rooted-order tests at grade \(j+k\le11\) give \(L_j\perp E_k\). Also \(L_j A+L_j(I-C)\subseteq L_{j+1}\): for the scalar part subtracted in a defect, expand its polynomial into pure clock powers before advancing. The quartic backward space \(L_4\) has dimension at least \(3+\dim L_1\). Otherwise some \(L_{j+1}=L_j\) for \(1\le j\le3\). Such a space is invariant under \(A,I-C\) and contains the degree-two defect \(\mathbf b^{\mathsf T}(I-C)A-\tfrac12\mathbf b^{\mathsf T}(I-C)^2\). In the quotient the class of \(\mathbf b^{\mathsf T}(I-C)\) is nonzero, because its value on \(\mathbf1\) is \(1/2\) and all defects annihilate \(\mathbf1\). But right multiplication by \(A\) and then by the diagonal that inverts the nonzero entries of \(I-C\) (and is zero at the other entries) maps that class to half itself. The diagonal is a polynomial in \(I-C\), so the map descends, and its matrix is strictly triangular, hence nilpotent. This is impossible.

Consequently the actual disjoint dimensions satisfy
\[
       19\ \ge\ \dim E_7+\dim L_4\
       \ge\ \dim F_7+6+3+\dim L_1\ \ge\ 19 .
\tag{7}
\]
Equality proves \(\dim F_7=10\) and \(L_1=0\), which is exactly (1). The previous rank-six construction, including its explicit rational tenth row, is unchanged. The aligned rank-ten completion problem remains open; there is no order-twelve sufficiency claim here.

## Exact replay

From this packet's directory, with SymPy installed, run:

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B verify.py ../erk12-nine-row-first-profile-departure/verify.py
~~~

The script checks the dependency hash before use. It reconstructs the literal prefixes, computes the minor and all 200 rooted columns, and checks (4)–(6) exactly. The lifting, chronology, and backward rank arguments are written mathematics, not a Lean certification.

An independent exact check recovered the first-departure values, prefix minor, and rooted-column ranks without using the published tenth-row witness. The lift to an arbitrary departure row and the backward quotient argument were audited separately.
