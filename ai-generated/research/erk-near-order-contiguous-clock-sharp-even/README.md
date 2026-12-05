# Contiguous clock limits and the sharp unrestricted exponent at every even order

For a real \(p\)-stage explicit Runge–Kutta tableau define
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
\]
There are two results.

**Theorem 1 (contiguous clock structure).** For every fixed \(p\ge4\), all real explicit \(p\)-stage tableaux satisfy
\[
       \boxed{|c_i(c_j-1)|
          \le C_p\delta(1+|c_i|)(1+|c_j|)\quad(2\le i<j\le p,\ j-i\ge2).}
\tag{1}
\]
In particular along every sequence with \(\delta\to0\), extended-real limits of the clocks, after a subsequence, consist of initial zeros, a first nonzero clock, at most one subsequent arbitrary clock, and then exclusively ones. All nonendpoint clocks (limits other than zero or one) are consecutive if there are two. This sharpens the previous distance-two parity restriction and holds without any coefficient cap.

**Theorem 2 (sharp even-order decay).** For every fixed even \(p\ge8\), every real explicit \(p\)-stage tableau obeys
\[
                              \boxed{M^2\delta^{p-4}\ge K_p>0.}
\tag{2}
\]
Together with the [balanced Hermite constructive rate](../erk-near-order-balanced-hermite-confluent/extensions/README.md), this proves
\[
                         \inf_{M\le R}\delta=\Theta_p(R^{-2/(p-4)})
\tag{3}
\]
at every even order at least six (order six was already proved separately). No exact lower-order hypothesis is needed. We also reduce the analogous odd-order assertion to six contiguous clock-limit geometries, without claiming their exclusion in this packet.

These statements concern approximate order \(p\) with exactly \(p\) explicit stages; they do not change ordinary exact-order stage minima. The proof uses only a short collection of support identities and ordinary polynomial masks, not a numerical search.

## 1. Extend the tall-clock identity from distance two to arbitrary distance

Let \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and
\[
                         \boldsymbol\beta_m^T\coloneqq p!\,\mathbf b^TA^{p-m}.
\tag{4}
\]
The row \(\boldsymbol\beta_m^T\) is supported on stages at most \(m\). Its elementary-weight moments are those of the ideal density \(p!(1-t)^{p-m}/(p-m)!\) acting on the ideal tree weight \(|t_0|\,t^{|t_0|-1}/t_0!\), for rooted trees \(t_0\) of order at most \(m\), up to the relative residual \(\delta\). This follows by unary extension. In particular \(A\) acts on the ideal weight as integration from zero to \(t\), and multiplication by \(C\) corresponds to multiplication by \(t\). Any polynomial combination of allowed moments has error bounded by a fixed constant times \(\delta\) times the sum of absolute coefficients, regardless of individual tableau entries. This is the same moment convention as the [preceding universal linear obstruction](../erk-near-order-general-linear).

The existing tall-clock identity proves (1) for \(j=i+2\). To obtain distance three fix \(2\le i\le p-3\), let \(m=i+3\), \(\mathbf e=A^{i-1}\mathbf1\), and denote the four consecutive clocks by
\[
                     (a,b,c,d)\coloneqq(c_i,c_{i+1},c_{i+2},c_{i+3}).
\]
For this paragraph only, \(a,b,c,d\) are scalars, not tableau matrices or weight vectors. The vector \(\mathbf e\) is supported on stages at least \(i\). Define four moments, with \(\boldsymbol\beta=\boldsymbol\beta_m\),
\[
\begin{aligned}
 P&\coloneqq\boldsymbol\beta^T A^3\mathbf e,&
 Q&\coloneqq\boldsymbol\beta^T(C-aI)(C-bI)(C-dI)\mathbf e,\\
 J&\coloneqq\boldsymbol\beta^T A(C-aI)(C-bI)\mathbf e,&
 L&\coloneqq\boldsymbol\beta^T(C-dI)A^2\mathbf e .
\end{aligned}
\tag{5}
\]
Triangularity and the clock masks give exact single-path factorizations:
\[
\begin{aligned}
 P&=\beta_{i+3}a_{i+3,i+2}a_{i+2,i+1}a_{i+1,i}e_i,\
 Q&=\beta_{i+2}(c-a)(c-b)(c-d)e_{i+2},\
 J&=\beta_{i+3}a_{i+3,i+2}(c-a)(c-b)e_{i+2},\
 L&=\beta_{i+2}(c-d)a_{i+2,i+1}a_{i+1,i}e_i .
\end{aligned}
\]
Hence \(PQ=JL\), with no divisions. Every moment in (5) has grade at most \(m\). The ideal function of \(\mathbf e\) is \(t^{i-1}/(i-1)!\), so their targets are
\[
\begin{aligned}
 P_0&=1,\\
 Q_0&=i(i+1)(i+2)-p i(i+1)(a+b+d)\\
 &\qquad{}+p(p-1)i(ab+ad+bd)-p(p-1)(p-2)abd,\\
 J_0&=i(i+1)-p i(a+b)+p(p-1)ab,\
 L_0&=i+2-pd.
\end{aligned}
\]
Their difference is
\[
                J_0 L_0-P_0Q_0
                   =-p(d-1)\bigl[2(p-1)ab-i(a+b)\bigr].
\tag{6}
\]
Thus, writing \(N_x=1+|x|\), the actual product equality gives
\[
 |(d-1)[2(p-1)ab-i(a+b)]|=O_p(\delta N_aN_bN_d).
\]
The error is uniform for unbounded clocks because \(Q_0\) is multilinear in \(a,b,d\), \(J_0\) bilinear in \(a,b\), and \(L_0\) linear in \(d\). We may assume \(\delta\le1\), since the desired normalized inequality is trivial for larger residuals.

The distance-two identity already gives \(|b(d-1)|=O_p(\delta N_bN_d)\). If \(|b|\le i/[4(p-1)]\), write
\[
                 2(p-1)ab-i(a+b)=a(2(p-1)b-i)-ib .
\]
The factor \(|2(p-1)b-i|\) is bounded below by \(i/2\), and \(N_b\) is bounded. Combining the two estimates gives \(|a(d-1)|=O_p(\delta N_aN_d)\). If instead \(|b|>i/[4(p-1)]\), the distance-two identity directly bounds \(|d-1|/N_d=O_p(\delta)\). This proves (1) for distance three, including all repeated or zero clocks.

For the remaining distances put \(\alpha(x)=|x|/(1+|x|)\), \(\lambda(x)=|x-1|/(1+|x|)\); both are at most one and their sum is at least \(1/2\). Induct on \(j-i\ge4\). The already established inequalities give
\(\alpha(c_i)\lambda(c_{i+2})=O_p(\delta)\) and
\(\alpha(c_{i+2})\lambda(c_j)=O_p(\delta)\).
One of \(\alpha(c_{i+2}),\lambda(c_{i+2})\) is at least \(1/4\), so one of \(\alpha(c_i),\lambda(c_j)\) is \(O_p(\delta)\). Their product is therefore \(O_p(\delta)\), completing the proof.

The limiting classification follows immediately, including infinite clocks: a clock with nonzero limit forces every clock at least two stages later to equal \(1+O_p(\delta)\); a clock with limit not one forces all clocks at least two stages earlier to be \(O_p(\delta)\). The same uniform inequality gives the product of deviations of any slow zero and slow one separated by at least two stages as \(O_p(\delta)\).

## 2. Reduction of the optimal exponent problem to contiguous geometries

Suppose now \(p\ge7\) and seek to exclude a sequence satisfying
\[
                 M^2\delta^{p-4}\to0,\qquad
                 q\coloneqq\lceil(p-4)/2\rceil .
\tag{7}
\]
In particular \(M\delta^q\to0\). We use the [general clock-mask and separated-prefix Newton reductions](../erk-near-order-eight-sharp-half), Section 1. For clarity their needed consequences are recalled.

First, \(c_2\to0\). Indeed, if it stayed away from zero on a subsequence, the large-second-clock conditional exclusion applies with \(\tau=\delta(1+|c_2|)/|c_2|=O(\delta)\); the incompatible product is \(O(M^2\delta\tau^{p-5})\to0\). Unless every clock after stage three tends to one, the same implication enforces \(c_2=O(\delta)\).

An endpoint clock is called regular here if its deviation from its limiting zero or one is \(O(\delta)\). The elementary mask arguments imply:
* No geometry with exclusively endpoint limits is possible under (7), by multiplying the endpoint top-mask estimates and using the paired slow-clock product. This is the already proved two-parity case, regardless of the strengthened classification.
* With \(e\in\{1,2\}\) nonendpoint clocks, any endpoint having at least \(q+e+1\) regular clocks is impossible. The mask \((t-z)^q\prod_{\text{outside regular cluster at }z}(t-c_j)\) (normalizing infinite factors) loses its evaluation moment by the cap, has degree at most \(p-1-e\), and multiplying by the limiting nonendpoint polynomial forces a nonzero square integral.
* For one nonendpoint with limit \(a_*\), a regular endpoint cluster of size \(r_z\) with \(r_z-1\ge q\) forces \(a_*=n_0/p\) at zero or \(a_*=(n_0+1)/p\) at one, where \(n_0\) counts all limiting zeros. These are the two distinct beta means. Thus infinite nonendpoint values cannot satisfy such a critical mask.
* If the first \(h\ge3\) clocks tend to zero, the next stays away from zero, and the prefix includes \(q+1\) regular zeros including the second clock, the separated-prefix Newton estimate contradicts (7): it requires \(M|c_2\prod_{j=3}^h(c_2-c_j)|\gtrsim1\), whereas the product is \(O(\delta^q)\).

Now Theorem 1 shows that the only geometries with a nonendpoint, denoted by letters \(a,b\), are the following four types (\(0^h\) denotes \(h\) zeros and \(1^s\) denotes \(s\) ones). Since \(c_1=c_2\to0\), \(h\ge2\).

| Geometry | Regular zero count | Regular one count | Potentially slow clocks |
|---|---:|---:|---|
| \(0^h a 1^s\) | at least \(h-1\) | at least \(s-1\) | last zero, first one |
| \(0^h a 0 1^s\) | \(h\) | \(s\) | extra zero after \(a\) |
| \(0^h 1 a 1^s\) | \(h\) | \(s\) | extra one before \(a\) |
| \(0^h a b 1^s\) | \(h\) | \(s\) | none |

Here \(h+s=p-1\) in the first line and \(h+s=p-2\) in the other lines. The regularities follow by comparing with the nonendpoint clock(s) or the first nonzero clock in (1). A missing cluster is covered by the excessive-count or prefix exclusion. Whenever the prefix argument needs \(c_2\) regular, \(h\ge3\), and the displayed regular prefix indeed includes the second clock. Additional regularity only strengthens these exclusions.

### Even orders

Write \(p=2m\), \(q=m-2\). In the first line of the table, \(h\ge m\) would give \(h-1\ge q+1\) regular head zeros, excluding it by the prefix lemma; \(h\le m-2\) gives \(s-1\ge m=q+2\) regular ones, also impossible. Thus \(h=m-1,s=m\).

In the second or third line, \(h\ge m-1=q+1\) regular head zeros are excluded by the prefix lemma, while \(h\le m-2\) gives \(s\ge m=q+2\) regular ones. Neither type is possible.

In the fourth line, the prefix lemma again requires \(h\le m-2\). The excess-count exclusion with two nonendpoints requires \(s\le m=q+2\), hence \(h=m-2,s=m\). There are therefore exactly two possible types still to analyze:
\[
                         0^{m-1}a1^m,\qquad 0^{m-2}ab1^m .
\tag{8}
\]

### Odd orders

Write \(p=2m+1\), \(q=m-1\), \(m\ge4\). The same inequalities leave only the six types
\[
\begin{gathered}
 0^{m-1}a1^{m+1},\qquad0^m a1^m,\\
 0^{m-1}a0 1^m,\qquad0^{m-1}1 a1^m,\\
 0^{m-2}ab1^{m+1},\qquad0^{m-1}ab1^m.
\end{gathered}
\tag{9}
\]
Indeed the first type family requires \(m-1\le h\le m\), the next two families require \(h=m-1\), and the two-nonendpoint family requires \(m-2\le h\le m-1\). In the first and fourth listed one-nonendpoint types, the one-cluster top mask forces \(a_*=m/p\); in the third it forces \(a_*=(m+1)/p\). In the second type, both critical masks would be nonzero unless \(a_*=m/p\) or \((m+1)/p\); if both nonzero, multiplying their estimates and using the single slow-pair product contradicts (7). This reduction is general, but this packet only proceeds to close the even orders.

## 3. An alternative effective row and the ideal integration moments

For a prefix ending at stage \(r\), suppose the remaining \(p-r\) clocks all tend to one. Define
\[
 \boldsymbol\beta'{}^T\coloneqq
   \frac{p!}{(p-r)!}\mathbf b^T\prod_{j=r+1}^p(c_j I-C),\qquad
 \boldsymbol\beta^T\coloneqq\boldsymbol\beta_r^T.
\tag{10}
\]
The primed row is supported on stages at most \(r\), and its effective moments through grade \(r\) have the same limits as the unprimed row. This follows by expanding the polynomial mask and the ordinary order moments, since it tends coefficientwise to \((1-t)^{p-r}\). The ideal integral density for either row is
\[
                              \frac{p!}{(p-r)!}(1-t)^{p-r}.
\]
In particular their ideal ordinary clock-power moments are
\[
                      I_j=\frac{p!j!}{(j+p-r+1)!}\quad(0\le j\le r-1).
\tag{11}
\]
Pair both rows with the tall vector \(A^{r-1}\mathbf1\), supported at the final prefix stage when evaluated by either row. The shared unique-path factor and the common tall target 1 show
\[
                              \beta'_r/\beta_r\to1 .
\tag{12}
\]
This does not require a bound on either individual effective weight or a lower bound on clock differences. The relevant tail chain factor is nonzero eventually. If all clocks at and after stage \(r\) are regular ones, it follows that
\[
                               \beta_r=O_p(M\delta^{p-r}).
\tag{13}
\]

All polynomial masks used below have coefficients bounded whenever the indicated limits are finite. Their evaluation by \(A\), or by multiplication with another polynomial in \(C\), yields the corresponding ideal integrated polynomial moments by the rooted-tree conditions. We will use the actual head clock factors, ensuring exact triangular support even when clocks coincide. No divisions by differences between head clocks are needed.

## 4. Exclude the even two-nonendpoint geometry

Here let \(h=m-2\), so \(p=2h+4\). There are \(h\) regular initial zeros, followed by nonendpoints with observed clocks \(a,b\) at stages \(h+1,h+2\), then \(h+2\) regular ones. In this section take \(r=h+3\), let \(w=c_r\) be the first one, and use (10)–(13).

The mask \(t^h(1-t)^h\) times the two normalized nonendpoint factors \((t-a)/(1+|a|)\), \((t-b)/(1+|b|)\) has degree \(p-2\). Its ordinary moment and its moment multiplied by \(t\) tend to zero, since the values are zero at the exceptional nodes and \(O(\delta^h)\) at the regular nodes, while \(M\delta^h\to0\). The limiting nonendpoint polynomial cannot have degree below two: if a normalized factor became constant, the resulting polynomial of degree at most one would be orthogonal to itself against the positive density \(t^h(1-t)^h\). Thus both limits are finite. Orthogonality to \(1,t\) for the monic quadratic gives
\[
               a_*+b_*=1,\qquad a_*b_*=\frac{h+1}{2(2h+3)}.
\tag{14}
\]
These follow by the first three beta moments and symmetry. The two roots are distinct and lie strictly between zero and one.

The following polynomials kill successive head prefixes:
\[
        F(t)\coloneqq\prod_{j=1}^{h-1}(t-c_j),\qquad
        H(t)\coloneqq(t-c_h)F(t).
\tag{15}
\]
Since \(\boldsymbol\beta=\boldsymbol\beta_r\) is supported through \(r=h+3\), the three scalars
\[
\begin{aligned}
 D_0&\coloneqq\boldsymbol\beta^T(C-aI)(C-bI)AF(\mathbf c),\\
 D_1&\coloneqq\boldsymbol\beta^T(C-bI)AH(\mathbf c),\\
 D_2&\coloneqq\boldsymbol\beta^TA(C-aI)H(\mathbf c)
\end{aligned}
\tag{16}
\]
isolate stage \(r\), with respective values
\(\beta_r(AF(\mathbf c))_r(w-a)(w-b)\),
\(\beta_r(AH(\mathbf c))_r(w-b)\), and
\(\beta_r a_{r,h+2}(b-a)H(b)\).
Indeed the input polynomials kill the requisite head indices and the remaining output factors kill the one or two preceding nonendpoint stages. All three moments have grade at most \(r\).

By (13), \(p-r=h+1\) gives \(\beta_r=O(M\delta^{h+1})\). The only surviving head contribution to \((AF(\mathbf c))_r\), weighted by \(\beta_r\), tends to zero:
\[
    L_h\coloneqq\beta_r a_{r,h}F(c_h)=O(M^2\delta^{h+1+h-1})\to0.
\tag{17}
\]
Define \(L_a=\beta_r a_{r,h+1}F(a)\), \(L_b=\beta_r a_{r,h+2}F(b)\). Exact expansions give
\[
\begin{aligned}
 D_0/[(w-a)(w-b)]&=L_h+L_a+L_b,\\
 D_1/(w-b)&=(a-c_h)L_a+(b-c_h)L_b,\\
 D_2&=(b-a)(b-c_h)L_b .
\end{aligned}
\tag{18}
\]
The denominators in (18) stay away from zero by (14). The targets of the three moments follow from \(F(t)\to t^{h-1}\), \(H(t)\to t^h\), and (11):
\[
\begin{aligned}
 D_0&\to (h-1)![(h+1)(h+2)-p(h+1)(a_*+b_*)+p(p-1)a_*b_*]=0,\\
 D_1&\to h!(h+2-p b_*),\
 D_2&\to h!(h+1-p a_*).
\end{aligned}
\tag{19}
\]
The first zero uses (14) and \(p=2h+4\); equivalently it is the orthogonality of the quadratic against \(1-t\) in the mask density.

Equations (17)–(19) yield \(L_a+L_b\to0\). The last equation of (18) bounds \(L_b\), and the first bounds \(L_a\). Consequently eliminating them gives the necessary limiting compatibility
\[
            b_*(h+2-p b_*)=(1-b_*)(h+1-p a_*).
\]
Using \(a_*=1-b_*\), this simplifies to \(b_*=(h+3)/(2h+5)\). But the monic quadratic in (14), evaluated at that number, equals
\[
       -\frac{2h^2+9h+11}{2(2h+3)(2h+5)^2}\ne0.
\]
Contradiction. This excludes the second geometry of (8) uniformly at every even order.

## 5. Exclude the even one-nonendpoint geometry

Now let \(h=m-1\), so \(p=2h+2\). The clocks consist of \(h\) initial zeros, one nonendpoint \(a=c_{h+1}\), and \(h+1\) ones. The last head clock \(v=c_h\) and first tail clock \(w=c_{h+2}\) may be slow; every other endpoint is regular by Theorem 1. Write \(u=c_{h-1}=O(\delta)\) (here \(u\) names this last regular head clock, not necessarily the second stage). Equation (1) gives
\[
           |v|H_0=O_p(\delta),\qquad H_0\coloneqq|w-1|+\delta .
\tag{20}
\]
There are \(h\) regular ones, so the one-cluster top mask requires \(a_*=(h+1)/p=1/2\).

Use the effective row with \(r=h+2\). We first sharpen the bound on its final weight, allowing a slow \(w\). Set \(F_0(t)=\prod_{j=1}^{h+1}(t-c_j)\), and let \(x=c_{r+1}\), the next regular one. The ordinary isolated degree-\((p-1)\) masks for the first two tail clocks are
\[
\begin{aligned}
 N_r&=b_r F_0(w)\prod_{j>r}(w-c_j),\\
 N_{r+1}&=b_{r+1}F_0(x)(x-w)\prod_{j>r+1}(x-c_j).
\end{aligned}
\]
Their difference is exactly
\[
             N_r-N_{r+1}=(w-x)\mathbf b^T F_0(C)
                      \prod_{j>r+1}(C-c_j I)\mathbf1=O_p(H_0).
\]
The polynomial moment is bounded since its degree is \(p-2\) and all clocks are bounded. Also \(N_{r+1}=O_p(MH_0\delta^{h-1})\) by the root differences between regular ones. Because \(F_0(w)\to1-a_*=1/2\), equations (10)–(12) imply
\[
                     \beta_r=O_p((1+M\delta^{h-1})H_0)=O_p(H_0),
\tag{21}
\]
using \(M\delta^{h-1}\to0\) from (7).

Define the successive head input masks
\[
 F(t)\coloneqq\prod_{j=1}^{h-2}(t-c_j),\qquad
 G(t)\coloneqq(t-u)F(t),\qquad J(t)\coloneqq(t-v)G(t).
\]
The following three effective moments all isolate stage \(r\) by exact support:
\[
\begin{aligned}
 \boldsymbol\beta^T(C-vI)(C-aI)AF(\mathbf c)
    &=\beta_r(w-v)(w-a)(AF(\mathbf c))_r,\\
 \boldsymbol\beta^T(C-aI)AG(\mathbf c)
    &=\beta_r(w-a)(AG(\mathbf c))_r,\\
 \boldsymbol\beta^T AJ(\mathbf c)
    &=\beta_r(AJ(\mathbf c))_r .
\end{aligned}
\tag{22}
\]
Their grades are at most \(r=h+2\). Here \(p-r=h\), so (11) gives \(I_h=p h!\), \(I_{h+1}=(h+1)!\). Since the input polynomials tend to \(t^{h-2},t^{h-1},t^h\), the ideal limits of (22) are
\[
      \frac{I_{h+1}-a_* I_h}{h-1}=0,qquad
      \frac{I_{h+1}-a_* I_h}{h}=0,qquad
      \frac{I_{h+1}}{h+1}=h! .
\tag{23}
\]
The first two denominators at stage \(r\) in (22) are bounded away from zero. Define the only three input contributions not killed by \(F\):
\[
 L_u=\beta_r a_{r,h-1}F(u),\quad
 L_v=\beta_r a_{r,h}F(v),\quad
 L_a=\beta_r a_{r,h+1}F(a).
\]
Exact expansion of (22) and (23) therefore gives
\[
\begin{aligned}
 L_u+L_v+L_a&\to0,\\
 (v-u)L_v+(a-u)L_a&\to0,\\
 (a-u)(a-v)L_a&\to h! .
\end{aligned}
\]
The last limit forces \(L_a\) to tend to a nonzero finite value. The second then forces \((v-u)L_v\) to have nonzero limit, and multiplication of the first by \(v-u\to0\) shows \((v-u)L_u\) has nonzero limit as well.

On the other hand every difference between \(u\) and the earlier \(h-2\) regular head clocks is \(O(\delta)\). Consequently (20)–(21) bound
\[
   |(v-u)L_u|
       \le C_p M H_0\delta^{h-2}(|v|+\delta)
       =O_p(M\delta^{h-1})\to0.
\]
Contradiction. Both even geometries have now been excluded under (7), proving Theorem 2. The constructive theorem already attains the exponent in (3).

## Exact replay and scope

The accompanying verification checks the four-stage unique-path identity and its target polynomial factorization, the parity-to-contiguous classification and subsequent reductions for orders 7–30, all formulas for the isolated input masks and ideal integrals, and the two final incompatibilities symbolically in the head length. The arguments in this proof are general, not confined to the replay range. They are written mathematical proofs with exact arithmetic checks, not Lean-native certificates.

Independent mathematical review passed all five sections: the distance-three identity and uniform error estimate, propagation to all gaps, complete contiguous classification and cap reduction, both isolated-input-mask constructions and the even-order incompatibilities. A separate exact replay passed.
