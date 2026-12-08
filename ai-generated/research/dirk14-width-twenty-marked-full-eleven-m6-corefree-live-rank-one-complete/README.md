# Complete M6-double live corefree forward rank one, including repeated and multiple poles

**Theorem.** There is no real ordinary lower triangular twenty-stage order-fourteen RK tableau with original rank tuple
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20)
\]
of zero reverse invariant core, live numerical signed pools, and maximal forward clock-invariant rank one.

The [common live rank dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-live-rank-dispatch/README.md) already excludes a nonliteral rank-one invariant core and earns \(C(2)\), a genuine physical zero row, the literal core \(U=F_3=K\), and a visible fourth in the remaining cell. The coprime allocation was excluded by the [surplus-E8 coprime proof](../dirk14-width-twenty-marked-full-eleven-m6-corefree-live-coprime-full-refund/README.md). The new proof treats every other allocation at once, allowing a quadratic forward factor with one or two distinct active roots, a repeated forward root, a common reflected/forward root with any multiplicity, and arbitrary signs or vanishing ordinary weights at physical heads.

The argument does not treat higher forward ranks, nonzero reverse cores, or other rank tuples. No unrestricted stage-floor change is asserted.

## 1. True spaces and active pole geometry

Retain the genuine anchored spaces of the coprime proof, now without its polynomial coprimality premise:
\[
 \begin{gathered}
 F_6=U+h\mathcal P_4,\qquad F_7=U+h\mathcal P_5,\qquad
 B_8=E_7+CE_7=\mathcal P_7(\mathbf c)+U+h\mathcal P_6,\\
 M_3=\mathbb Rd,\quad M_4=d\mathcal P_1,\quad M_5=d\mathcal P_2,\quad
 M_6=q\mathcal P_4,\quad M_7^0=q\mathcal P_5,\qquad d=qL(C),\quad\deg L\le1 .
 \end{gathered}
\tag{1}
\]
Here \(B_8\) has annihilator \(q\mathcal P_3\), while actual \(E_8\) has annihilator \(qL\mathcal P_2\) and is one dimension larger. The original terminal satisfies \(c_s=1,b_s\ne0,Ae_s=0\), and the actual physical origin has zero row. There are two weighted nonterminal cleans, the origin and one proper clean \(a\), a root of \(D=L_7'/56\). The terminal is the third weighted clean, and these three ordinary weights are the fixed Lobatto weights, as proved by the true anchored cardinals in §1 of the coprime proof.

Let \(P=D/[429(x-a)]\) be the fixed monic complementary quintic. The true visible fourth is \(f=u+hR(C)\), \(u\in U\), \(\deg R\le2\), normalized so \(Lf=P\) at all physical dirty rows. The actual pointwise products are
\[
       df=qP(C),\qquad bf=qL T_1(C),\quad\deg T_1\le1,\qquad bh=qB,\quad
             B\in\mathbb R,\qquad B R=L T_1 .
\tag{2}
\]
For the constant ordinary multiplier \(B\), compare \(bh\) and \(b C^4 h\) in \(M_6=q\mathcal P_4\) using the many distinct live dirty labels. The literal \(U\) contributes nothing to \(b,q\) products. There are exactly sixteen physical dirties (\(q_i\ne0\)), one literal axis, and the three weighted cleans. The real local \(E_7\) trace on dirties at any clock is full in \(1,h\), so at most two physical dirties there; two distinct rows have distinct head values.

Write \(S=LR\) (nonzero, degree at most three), and cancel **exactly one** copy of each common fixed root:
\[
       T=\gcd(P,S),\qquad k=\deg T\le3,\qquad Q_0=P/T,\qquad M=S/T .
\tag{3}
\]
Choose \(T\) monic. As \(P\) is squarefree, all \(k\) roots of \(T\) are distinct fixed proper roots, and \(\gcd(M,Q_0)=1\). The polynomial \(M\) may have a root at a root of \(T\) (a genuinely repeated denominator). The previously closed coprime case is \(k=0\); otherwise \(1\le k\le3,\ \deg M\le3-k,\ \deg Q_0=5-k\).

At normal (off-\(T\)) dirty rows, \(M(c_i)\ne0\) and \(h_i=Q_0(c_i)/M(c_i)\), since the actual undivided relation is \(S(c_i)h_i=P(c_i)\). No two normal dirty rows share a numerical label, by the full local trace. At every root \(\tau\) of \(T\), the genuine signed reads
\[
              \sum_{c_i=\tau}q_i\,[M(\tau)h_i-Q_0(\tau)]=0
\tag{4}
\]
hold separately: the corresponding difference is supported in signed weight only on these \(k\) roots; its products by \(x^j,\ 0\le j\le k-1\), sum to zero by the true \(q\) scalar moments through eleven and headed moments \(qh\) through nine from (1). Indeed their needed degrees are at most four and two respectively. Vandermonde isolates the \(k\) numerical blocks. This uses no \(q\)-square annihilation or division at a pole.

If \(M(\tau)\ne0\), there must be a genuine head mismatch from \(G_\tau=Q_0(\tau)/M(\tau)\) among physical dirties at \(\tau\). Otherwise the contrast \(Q_0(\mathbf c)-M(C)h\), with its one literal mask entry cleared, would vanish at every dirty there (including absence). It is an actual \(E_6\) input, since \(M\) has degree at most three and \(h\mathcal P_4\subset F_6\). Pair with the fixed degree-seven Lobatto cardinal of \(\tau\): all other possible support is at other fixed roots of \(T\) or the three weighted cleans, killed by that cardinal. Thus its ordinary evaluation is zero, but its exact scalar-model integral is \(\beta_\tau^0 Q_0(\tau)\ne0\), because Lobatto is exact through thirteen. This contradiction proves mismatch. Equation (4) gives exactly two raw dirty rows at \(\tau\); both heads differ from \(G_\tau\), and their total raw \(q\)-sum is nonzero (two opposite weights with a centered sum zero would force equal heads).

If \(M(\tau)=0\), the same cardinal applied to this contrast forces an actual dirty occurrence at \(\tau\), and (4) makes its total \(q\)-sum zero. Thus again there are exactly two raw dirty rows, with opposite nonzero signed weights, while their headed pool \(\xi_\tau=(qh)_\tau\ne0\) by distinct actual head amplitudes. This covers double and triple denominator roots, without treating either raw weight as divisible by \(M(\tau)\).

Each active pair straddles the **physical** proper clean. Define the original lower contrast with scalar polynomial \(P/(x-\tau)\) and marked part \(-h\,[S/(x-\tau)](C)\), using the polynomial quotient \(S/(x-\tau)\) (no coordinatewise division); clear its literal mask entry. It equals \(\big(T/(x-\tau)\big)(Q_0-Mh)\) on all dirty rows, so is supported only at the three weighted cleans and the pair at \(\tau\). Its first and second clock multiples both are true \(E_6\): the scalar degrees are at most six, and the marked degrees at most four. If both pair members were after the proper clean, these multiplied inputs would be zero throughout its strict prefix, so the same actual diagonal at \(a\) and their exact grade-seven primitives there would force
\[
                    J\!\left[x(x-a)\frac{P}{x-\tau}\right](a)=0.
\]
This is the [fixed ordered cross-contact](../dirk14-m6-corefree-affine-reflected-double-active-exclusion/README.md), §1, nonzero for every distinct proper \(a,\tau\). For the converse, let \(V=P(\mathbf c)-L(C)f\) with the literal mask cleared. It is true \(E_5\) and supported exactly on the three weighted cleans; \(CV=aP(a)e_{i_a}+P(1)e_s\), and its true \(A\)-image has scalar
\[
                              K_1(x)=J(xP)(x)
\]
and pure head cap \(h\mathcal P_5\). If both active pair members preceded the clean, their two distinct \(h\)-values and actual zero \(A(CV)\) there force \(K_1(\tau)=0\), excluded by the same fixed proper guards. Hence exactly one member \(e_\tau\) precedes and the other \(\ell_\tau\) follows the proper clean. Its earlier amplitude \(h_{e_\tau}\ne0\), also because \(K_1(\tau)\ne0\). No dead normal dirty can precede the clean either (its clock is a fixed root of \(P\), and \(A(CV)=0\) with zero head would again force \(K_1=0\)).

In particular every earlier physical dirty is a live head, all their dirty clocks are distinct, and all \(k\) active roots have precisely one such earlier head. There is no required order between different active pairs.

## 2. One sharp signed measure for simple or repeated denominator roots

Use numerical pooled weights at each actual dirty clock. Define a measure \(\lambda\) by \(q/M\) on all normal and simple-active labels, and at a repeated active root \(M(\tau)=0\) use the synthetic but genuinely measured weight \((qh)_\tau/Q_0(\tau)\). These weights are nonzero, and (4) gives
\[
                        q=M\lambda,\qquad qh=Q_0\lambda
\tag{5}
\]
as **pooled numerical measures**, not pointwise at active pairs. Hence
\(\lambda(M\mathcal P_{11}+Q_0\mathcal P_9)=0\).
Because \(M,Q_0\) are coprime, these spaces of dimensions twelve and ten have intersection \(M Q_0\mathcal P_{6+k}\), dimension \(7+k\). Their sum is therefore \(\mathcal P_{14-k}\) by the degree caps. There are exactly \(16-k\) distinct numerical dirty labels, each of nonzero \(\lambda\)-weight: sixteen raw rows, minus one collision per active pair. The sharp signed law is
\[
               \lambda_i=\eta/(T Q_T K_0)'(c_i),\qquad \eta\ne0 ,
\tag{6}
\]
where \(Q_T\) is the hull of present normal head-zero roots of \(Q_0\), \(t=\deg Q_T\), and \(K_0\) is the hull of normal head-live rows, of degree \(16-2k-t\). This is ordinary Lagrange interpolation for a nonzero measure killing all degrees through \(14-k\). The hull is monic, roots simple, and the synthetic pole value is only used in this exact numerical formula.

The actual constant ordinary coupling \(B\) in (2) leaves two cases.

* If \(B=0\), every head-live dirty has ordinary weight zero. Any other ordinary-weighted dirty has \(h=0\), hence \(P(c_i)=0\) by \(Sh=P\). Ordinary quadrature is supported on the fixed eight-node Lobatto grid, whose unique scalar degree-seven weights are the fixed \(\beta^0\), positive and nonzero. At every root \(u\) of \(P\) there is exactly one actual weighted head-zero dirty (full local trace excludes two equal heads there). At an active pair this is the later member, since the earlier has nonzero head; \(b_{\ell_\tau}=\beta_\tau^0,h_{\ell_\tau}=0\). Every root of \(Q_0\) is a present head-zero row, \(Q_T=Q_0,\ t=5-k\).
* If \(B\ne0\), all dirties have both \(b_i,h_i\ne0\) by \(b_i h_i=Bq_i\), so no \(Q_0\)-root is present and \(t=0,\ Q_T=1\). At the normal heads \(b_i/q_i=B M(c_i)/Q_0(c_i)\). Their exact ordinary scalar deviation from Lobatto is the residues of
\[
                               \frac{\eta B M^2}{P K_0}.
\tag{7}
\]
They agree at every normal head by (6), including a head at the same numerical clock as a weighted clean (that clean's fixed ordinary weight already cancels). The numerator degree is at most \(6-2k\), denominator degree \(21-2k\), so these residues have zero polynomial moments through thirteen. The actual deviation has the same property. The difference is supported only at the five fixed roots of \(P\) and hence zero. Thus for a simple active root \(\tau\), with \(Q_\tau\) denoting its nonzero pooled \(q\)-weight, the actual ordinary pool satisfies
\[
          b_e+b_\ell-BQ_\tau/G_\tau=\beta_\tau^0,\qquad
          \beta_\tau^0=-\frac{BQ_\tau}{G_\tau}
                      (1-G_\tau/h_e)(1-G_\tau/h_\ell).
\tag{8}
\]
The second follows from the first by the raw ordinary ratios \(b_i=Bq_i/h_i\) and centroid \(q_e h_e+q_\ell h_\ell=Q_\tau G_\tau\). At a repeated active root \(M(\tau)=0\), residue (7) is zero, so \(b_e+b_\ell=\beta_\tau^0\); also \(q_\ell=-q_e\) and \(\xi_\tau=q_e(h_e-h_\ell)\ne0\). The raw ordinary ratios give
\[
                          \frac{b_\ell}{q_\ell h_e}
                                      =-\frac{\beta_\tau^0}{\xi_\tau}.
\tag{9}
\]
Equation (9) also holds when \(B=0\), since then \(h_\ell=0,b_\ell=\beta_\tau^0\). At a simple pole with \(B=0\), (4) instead gives \(q_\ell=Q_\tau(1-G_\tau/h_e)\). All these are actual raw later-row formulas, not assignment of a signed numeric pool to one member.

## 3. The same fixed quartic despite any number of active poles

Split \(K_0=\Omega\Lambda\) into strict-predecessor and later normal head hulls across the actual proper clean, and let \(j=\deg\Omega+k\) be the number of actual earlier dirty heads. Define
\[
                    I_1(x)=\int_x^1(1-y)P(y)\,dy,\qquad
                    N=M K_1+Q_0 W_5=\Omega A_*,
                             \quad\deg A_*\le10-j .
\tag{10}
\]
Here the actual \(W_5\) (degree at most five) comes from \(A(CV)\). Its actual strict-prefix zeros at normal heads give the divisibility. At each root \(u\) of \(P\) we have \(N(u)=D_u K_1(u)\), where
\[
 D_u=
 \begin{cases}
     M(u),&Q_0(u)=0,\\
     M(u)-Q_0(u)/h_{e_u},&T(u)=0 .
 \end{cases}
\tag{11}
\]
The active formula uses the actual earlier raw head zero \(K_1(u)+h_{e_u}W_5(u)=0\). Every \(D_u\) is nonzero: normal denominator guards, simple-pole nonstandard amplitudes, or repeated-pole \(M(u)=0\) with \(Q_0(u),h_{e_u}\ne0\). Thus \(N\) is nonzero.

The genuine reverse grade-six input \(b(1-C)V\) has exact output \(b I_1(C)+qQ_5(C)\), \(\deg Q_5\le5\), by the actual integration-by-parts and marked advance as in the coprime proof. Its true output is the nonzero multiple of the **actual physical row** at the proper clean: origin row zero, terminal factor zero. Hence it vanishes on all physical dirties later than that clean. Define
\[
 R_*=
 \begin{cases}
     B M I_1+Q_0 Q_5,&B\ne0,\\
     Q_5,&B=0.
 \end{cases}
\]
The actual ordinary ratios off active poles give \(R_*=\Lambda B_*\), with \(\deg B_*\le j-6\). In detail for \(B\ne0\) the polynomial degree cap is \(10-k\) and \(\deg\Lambda=16-k-j\); for \(B=0\) its cap is five and \(\deg\Lambda=11-j\).

We verify the exact compensation at all five fixed roots:
\[
           N(u)R_*(u)
             =-\frac{\beta_u^0 P'(u)K_0(u)K_1(u)I_1(u)}{\eta}.
\tag{12}
\]
At a normal root \(u\) of \(Q_0\), if \(B\ne0\) it is absent; ordinary deviation (7) gives \(-\beta_u^0=\eta B M(u)^2/[P'(u)K_0(u)]\), while \(N(u)=M(u)K_1(u)\) and \(R_*(u)=B M(u)I_1(u)\). If \(B=0\) the actual normal head-zero row has \(b_u=\beta_u^0\), lies later than the proper clean, and its nonzero signed weight by (6) is \(q_u=\eta M(u)/[P'(u)K_0(u)]\); the real reverse zero gives \(R_*(u)=Q_5(u)=-\beta_u^0 I_1(u)/q_u\). These prove (12) without a read at an absent physical weight.

At a simple active root \(u\) with \(M(u)\ne0\), write \(G=Q_0(u)/M(u)\), \(Q=(q)_u\) pooled. Equation (11) gives \(N(u)=M(u)(1-G/h_e)K_1(u)\).
* If \(B\ne0\), the raw later reverse zero and ordinary ratio give \(R_*(u)=B M(u)(1-G/h_\ell)I_1(u)\). By (8) the product is \(-\beta_u^0 M(u)^2G K_1(u)I_1(u)/Q\). The pooled weight by (6) is \(Q=\eta M(u)/[T'(u)K_0(u)]\), so \(P'(u)=T'(u)Q_0(u)\) gives (12).
* If \(B=0\), \(q_\ell=Q(1-G/h_e)\) and \(R_*(u)=-\beta_u^0 I_1(u)/q_\ell\), with \(Q=\eta M(u)/[P'(u)K_0(u)]\). This gives the same (12).

At a repeated active root \(M(u)=0\), \(N(u)=-Q_0(u)K_1(u)/h_e\). If \(B\ne0\), \(R_*(u)=-Q_0(u)b_\ell I_1(u)/q_\ell\); (9) gives product \(-\beta_u^0 Q_0(u)^2 K_1(u)I_1(u)/\xi_u\), with \(\xi_u=\eta Q_0(u)/[T'(u)K_0(u)]\) by (6). If \(B=0\), replace that \(R_*\) by \(-b_\ell I_1(u)/q_\ell\), and \(\xi_u=\eta/[T'(u)K_0(u)]\) because \(Q_T=Q_0\). Both give (12). These computations cover each repeated root independently of all other poles.

Cancel \(K_0(u)=\Omega(u)\Lambda(u)\ne0\) at the five fixed roots. The degree caps of \(A_*,B_*\) sum to four. We conclude
\[
                       \eta A_* B_*=F_a,\quad
                  F_a(u)=-\beta_u^0 P'(u)K_1(u)I_1(u),\quad P(u)=0 .
\tag{13}
\]
This is the fixed quartic of the [exact cofactor arithmetic](../dirk14-m6-corefree-fixed-quintic-seven-head-chronology/README.md), of genuine degree four and nonzero at each of its five sample roots. Thus \(6\le j\le10\), and both degree caps are exact.

## 4. All three middle counts: one anchored map with actual pole constraints

For \(7\le j\le9\), take \(p\in\mathcal P_6\) anchored at \(0,a\), \(W\in\mathcal P_4\), and impose the \(k\) actual earlier-head conditions \(p(u)+h_{e_u}W(u)=0\) at \(T(u)=0\). These are independent by interpolation of the \(W\)-values at distinct proper roots, with nonzero \(h_{e_u}\). The map
\[
      (p,W)\longmapsto M p+Q_0 W\in\mathcal P_{9-k}
\]
on this domain of dimension \(10-k\) is an isomorphism. Its kernel has \(p=Q_0 H,\ W=-M H\), \(\deg H\le1+k\), by coprimality. The two scalar anchors and \(k\) actual earlier-head conditions give \(k+2\) distinct zeros of \(H\), since \(Q_0(u)-M(u)h_{e_u}\ne0\) by (11). Thus the kernel is zero.

Set its value to \(\Omega\), whose degree \(j-k\le9-k\) is paid. The actual \(E_6\) stage input \(p(\mathbf c)+hW(C)\) with the literal mask cleared vanishes through the proper clean. At every root \(u\) of \(P\), the equation for the map and its genuine early-pole condition give \(\Omega(u)=D_u p(u)\); comparing (10),(11) gives \(p(u)=K_1(u)/A_*(u)\). The actual \(A\)-image has scalar \(Jp\) and head multiplier of degree at most five, and is zero on the strict prefix. Its normal polynomial is divisible by \(\Omega\), with quotient of degree at most \(10-j\). At every fixed root, including actual earlier pole conditions where the same \(D_u\) factor occurs, its quotient sample is
\[
                              A_*(u) Jp(u)/K_1(u).
\]
The unique anchored \(p\) is the scalar interpolant with the five displayed fixed samples and the two anchors. This is exactly the earlier degree-three, degree-two and degree-one fixed cofactor fit (13); it does not invoke a primitive at a fictitious pole. The [linear/cubic exact gate](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md), §4, and the [quadratic gate](../dirk14-m6-corefree-constant-reflection-complete/README.md), §3, exclude all three counts.

## 5. Maximum count ten: surplus E8 is paid in every pole geometry

The true \(E_8\) is \(\mathcal P_7+U+h\mathcal P_6\) plus one numerical direction, with annihilator \(qL\mathcal P_2\). We identify the extra part and show that all its \(b\mathcal P_5\) pairings vanish, so that the true pure scalar part is the \(H_8=L_6+L_7\) line: the actual pure scalar part is orthogonal to \(\mathcal P_5\) by order, and vanishes at the literal origin. In all three cases below, the \(U+h\mathcal P_6\) terms already pair to zero with \(b\mathcal P_5\) by \(bh=Bq\) and scalar moments through eleven. Every chosen surplus term is zero on both endpoints and the proper weighted clean.

### A. Constant reflected factor

Normalize \(L=1\). The exact annihilator is \(q\mathcal P_2\), so \(E_8=B_8+CB_8=\mathcal P_7+U+h\mathcal P_7\) by the one-degree clock drop (a numerical equality with the true \(E_8\), not a grade-nine refund). The extra \(C^7h\) has zero ordinary pairing with \(b\mathcal P_5\): trivial if \(B=0\); otherwise (2) implies \(\deg R\le1\), hence \(q=M\lambda\) has its needed degree-twelve moment zero by \(\lambda\mathcal P_{14-k}=0\) and \(\deg M\le1-k\).

The actual commutator \(CA-AC-A^2\) applied to \(CV\) is true \(F_8\), zero throughout the strict prefix. Its first-current value at the proper clean is \(-\delta_a^2 aP(a)\ne0\), where \(\delta_a=K_1(a)/(aP(a))\) is the genuine physical diagonal. Thus its scalar \(H_8\) coefficient is nonzero and can be normalized to one (fixed \(H_8(a)\ne0\)). The normal polynomial \(M H_8+Q_0 W_7\) for that normalized commutator has degree at most \(12-k\) and is divisible by \(\Omega\), with quotient \(C_*\) of degree at most \(12-j\). At all five fixed roots its samples give
\[
                            C_*(u)K_1(u)=A_*(u)H_8(u),
\]
using the actual earlier-pole zeros at active roots, with precisely the same \(D_u\) factors as (11). For \(j=10\), \(A_*\) is constant, \(C_*\) degree at most two, impossible since the fixed interpolation \(H_8/K_1\) has degree four.

### B. Affine reflected factor coprime to P

If \(L\) is affine and coprime to \(P\), it is nonzero at every dirty row by \(Lf=P\). Define the actual numerical \(Z_i=h_iP(c_i)/L(c_i)\) there, zero elsewhere. The three \(qL\mathcal P_2\) pairings vanish by the sharp moments \(\lambda(Q_0 P\mathcal P_2)=0\), but \(q^{\mathsf T}Z=\lambda(Q_0 P/L)\ne0\): the polynomial division has nonzero remainder at the root of \(L\), and \(\lambda(1/L)\ne0\) by (6), since otherwise \(\lambda/L\) kills all \(L\mathcal P_{14-k}+1=\mathcal P_{15-k}\). Thus \(E_8=B_8+\mathbb R Z\). If \(B=0\) its \(b\mathcal P_5\) pairings are zero; otherwise (2) gives \(R=L T_1/B\), and since \(T\mid P\) is coprime to \(L\), \(L\mid M\). Its ordinary pairing is \(\lambda(B M P\mathcal P_5/L)=0\), with degree at most \(12-k\). At active roots \(P=0\) this \(Z\) is zero, also when \(M=0\).

The normalized actual commutator just used has the normal polynomial
\[
                      L M H_8+L Q_0 W_6+\zeta Q_0 P .
\]
Its degree cap is \(12-k\), hence after \(\Omega\), quotient \(C_*\) of degree at most \(12-j\). At normal fixed roots its scalar term is \(L M H_8\); at active ones the actual earlier raw zero (surplus \(Z=0\) there) gives \(L D_u H_8\). Thus at all five fixed roots
\[
                      C_*(u)K_1(u)=L(u)A_*(u)H_8(u).
\]
When \(j=10\), the [fixed centered affine ratio check](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md), §5, excludes this degree-two interpolation for every possible affine \(L\), including any common inactive factors.

### C. Affine reflected factor dividing P

Write \(L=x-\rho\) after normalization, \(P_0=P/L\) (quartic). If \(R(\rho)\ne0\), on all dirties except \(\rho\), \(f=P_0\), and the two distinct actual \(f\)-values at \(\rho\) have nonzero centered-square signed read: their centered linear sum is zero by the true \(qf,qP_0\) moments, distinct amplitudes and both nonzero raw weights. The centered square cannot also sum to zero (subtract one amplitude times the linear identity from the square). Thus \(q^{\mathsf T} f^{\odot2}\ne0\) after comparison with the scalar \(qP_0^2=0\). The **true** grade-eight \(f^{\odot2}\in F_8\) gives the extra \(E_8\) direction, with its ordinary \(b\mathcal P_5\) pairings zero. If \(R(\rho)=0\), the reflected root is a repeated denominator; the vector \(Z=h\) localized to its two raw dirty rows is in \(E_8\) because \(L=0\) there, has nonzero \(q\)-read, and ordinary pairings zero by \(bh=Bq\) and pooled \(q_\rho=0\). This proves the stated \(H_8\) scalar line in either case without using \(q\perp E_8\).

On all normal heads, the normalized commutator has polynomial \(M H_8+Q_0 W_6+\zeta M P_0^2\) in the first case, or \(M H_8+Q_0 W_6\) in the second (localized surplus absent). Its degree cap is \(11-k\); the quotient \(C_*\) by \(\Omega\) has degree at most \(11-j\). For every fixed root of \(P\) **other than \(\rho\)**, the surplus actual and normal terms are zero, including any active forward-only root, since \(f=P_0=0\) there. Hence at these four fixed roots the earlier raw head equations give \(C_*K_1=A_*H_8\) with precisely the same \(D_u\) factors. At \(j=10\) this would fit \(H_8/K_1\) by a linear polynomial on the four off-reflected fixed roots. The [single-reflected-pole exact ratio check](../dirk14-m6-corefree-affine-reflected-active-single-pole-exclusion/README.md), §5, verifies its cubic coefficient on those four roots is nonzero for every distinct proper pair \(a,\rho\). No ratio at the reflected pole is used. This excludes the largest count in all three geometries.

## 6. Minimum count six: actual next explicit row and the seven-moment obstruction

There remain exactly six earlier dirty heads, one from each active pair. Work in the actual retained triangular principal matrix \(T_A=\pi A E\) obtained by deleting the single literal \(U=F_3\); all scalar bases are one, the zero origin and terminal retained, and write \(g=\pi h\). Its true scalar primitive laws through degree six and marked \(g\mathcal P_4\) advances have error cap \(g\mathcal P_5\), because original omitted-axis advances cost at most grade four. True combined grade-five inputs \(Y=p+g R A_1\), \(p\in x\mathcal P_4,\ A_1\in\mathcal P_1\), have first primitive error \(g\mathcal P_4\), clocked and second primitive errors \(g\mathcal P_5\), and commutator in \(g\mathcal P_5\). These follow from \(f,Cf\in F_5\) and the exact omitted-axis correction; no grade-eight claim is required.

Let \(\Pi=T\Omega\) be the monic hull of the six earlier dirty clocks, all distinct. The true proper clean row annihilates \(g\mathcal P_4\), so its dirty taps \(a_i\) satisfy
\[
                         a_i g_i=\gamma/\Pi'(t_i),\qquad\gamma\ne0 .
\tag{14}
\]
Vandermonde gives this form and \(\gamma\ne0\) because otherwise its exact scalar moments on \(x,x^2\) would require distinct incompatible diagonal values at nonzero \(a\). On \(P,xP\) its dirty tap sums vanish: at active roots \(P=0\), at the \(6-k\) earlier normal heads \(P/g=T M\). Cancel \(T\) in their hull derivatives, leaving polynomial numerators \(M,x M\) of degrees at most \(3-k,4-k\), respectively, against the normal derivative of \(\Omega\). Thus its actual fixed scalar residual
\[
 \mathcal I(p)=Jp(a)-a_o p(0)-\delta_a p(a),\qquad
 \delta_a=K_1(a)/(aP(a)),\quad
       a_o=\big(JP(a)-\delta_a P(a)\big)/P(0)
\]
annihilates \(P\mathcal P_1\) on \(\mathcal P_6\). Write its five fixed residues as \(W(u)/P'(u)\) at \(P(u)=0\), where \(W\) has degree at most four. The rational function \(\gamma M p/(P\Omega)\) has at its normal roots exactly the actual scalar tap residues (14) times \(p\), and no infinity residue for \(\deg p\le6\) (numerator degree at most \(9-k\), denominator degree \(11-k\)). Therefore
\[
                         W(u)\Omega(u)=-\gamma D_u
                                      \quad(P(u)=0).
\tag{15}
\]
At a normal fixed root only the negative rational residue enters, yielding \(-\gamma M(u)\). At an active root additionally the actual earlier raw tap is \(\gamma/[h_{e_u}T'(u)\Omega(u)]\); multiply by \(P'(u)=Q_0(u)T'(u)\) to add \(\gamma Q_0(u)/h_{e_u}\), producing (11),(15). This includes any repeated poles without division at \(M(u)=0\).

Choose now a genuine nonzero grade-five combined input \(Y\) vanishing at the six earlier heads. If \(L\) is coprime to \(P\) (constant included), the map \((p,A_1)\mapsto Lp+P A_1\) is an isomorphism onto \(\mathcal P_6\): it has dimension seven, and its kernel is killed by \(p(0)=0,P(0)\ne0\) and coprimality. Set its value to \(\Pi\); on all earlier dirty heads \(f=P/L\) physically (including active forward roots, where \(f=0\)). If \(L\) divides \(P\) at its root \(\rho\), use instead the true earlier reflected condition \(p(\rho)+f_{e_\rho} A_1(\rho)=0\). This is independent, and \((p,A_1)\mapsto p+P_0 A_1\) now maps the resulting six dimensions bijectively to \(\mathcal P_5\), \(P_0=P/L\): in a kernel \(p=-P_0 A_1\), the origin anchor and \(f_{e_\rho}-P_0(\rho)\ne0\) force an affine \(A_1\) to vanish at zero and \(\rho\). Set its value to \(\Pi/(x-\rho)\). At every earlier dirty off \(\rho\), including any active forward root, \(f=P_0\), so again the true \(Y\) vanishes there. Both choices have \(p\ne0\): their target hull omits all nonactive fixed roots (there are at least \(5-k\ge2\)), so it cannot be a multiple of \(P\) or \(P_0\) if \(p=0\).

The actual commutator of this \(Y\) is identically zero on the retained array, since its \(g\mathcal P_5\) multiplier has six distinct live-head zeros (all actual earlier inputs and both intermediate outputs vanish there by causality). At the proper clean the actual nonzero diagonal then gives \(p(a)=0\); both first and clocked primitive outputs are zero there, so \(Jp(a)=J(xp)(a)=0\). Consequently
\[
                       H=J^2p=x^3(x-a)^3(\alpha+\beta x),
                                   \qquad(\alpha,\beta)\ne(0,0).
\tag{16}
\]
This is a nonzero polynomial of degree at most seven.

The next retained dirty after the proper clean exists. It cannot be a later member of an active pair: all previous retained inputs vanish, so its own first-current commutator zero gives either its input zero or its diagonal zero. In both cases the actual first and clocked primitive outputs there are zero. At the earlier peer with the same clock those outputs were also zero; distinct head amplitudes with the same scalar and multiplier values give \(Jp=J(xp)=0\) at their proper active clock. Then \(H'=Jp\) and \(H=xJp-J(xp)\) vanish there, giving an extra double root of (16) distinct from zero and \(a\), impossible by degree.

It follows that the next dirty has a distinct normal label \(v\). Its input \(Y\) is nonzero: the matching hull \(\Pi\) (if \(L\) coprime) or \(\Pi/(x-\rho)\) (if \(L\) active) has exactly its earlier roots and is nonzero at this new label. Thus the zero commutator forces its actual diagonal zero. The first and clocked primitive outputs remain zero. Its head cannot be zero, because then its label would be a fixed proper root of \(P\) and the same two primitive zeros would give an extra double root of (16). Therefore it is an actual seventh live dirty with zero real diagonal, following precisely the six earlier dirties and the proper clean (the deleted literal mask is harmless); no later pole peer is silently included.

By the true first and clocked primitive laws, at all seven selected head rows \(H'=Jp=-gQ_4\) and \(H=-gQ'_5\) with the indicated degree caps. At the six earlier heads the polynomials
\[
                    M H'+Q_0 Q_4=\Omega A',\qquad
                    M H+Q_0 Q'_5=\Omega B'
\]
are divisible by \(\Omega\) with quotient degrees at most three and four. At every fixed root of \(P\), the actual earlier-head zeros at active poles give the same \(D_u\) factors as (11), so (15) implies
\[
          \gamma A'=-\operatorname{rem}_P(W H'),\qquad
          \gamma B'=-\operatorname{rem}_P(W H).
\tag{17}
\]
Both vanish at the new normal pivot label \(v\) because their true outputs there vanish and \(\Omega(v)\ne0\). The older endpoint writes the complementary quintic as \(D/(x-a)=429P\); scaling it does not change \(\mathcal I\), scales \(W\) and both remainders by 429, preserves all their zero and determinant-root conditions, and scales the later \(P,xP\) moment tests by that same nonzero constant. These are precisely the fixed polynomial conditions of the [seven-moment endpoint](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-complete/README.md), §4, with (16) and the fixed \(\mathcal I,W\) re-earned from the real row.

For clarity the numerical moment transfer is independent of \(k\). Put \(\Pi_7=(x-v)\Pi\), and \(n_j=\sum_{i=1}^7 t_i^{j+1}/[g_i\Pi_7'(t_i)]\), using all seven distinct live labels including the selected active peers. The vector \(n_0,\ldots,n_6\) is nonzero by Vandermonde (at most one clock zero). The corresponding seven-point barycentric row annihilates \(g\mathcal P_5\); its product with the actual retained \(T_A\) is supported only at the six earlier dirties, origin and proper clean because the seventh actual diagonal is zero. Its dirty restriction annihilates \(g\mathcal P_4\), hence is a multiple of the six-point barycentric row. On the actual scalar powers \(x^j,\ 1\le j\le6\), the true primitive law thus gives
\[
                    n_j/(j+1)=\vartheta(n_j-v n_{j-1})+\mu a^j.
\tag{18}
\]
The moment functional \(\mathcal M(x^j)=n_j\) has \(\mathcal M(P)=\mathcal M(xP)=0\): active terms have \(P=0\), and at the \(7-k\) normal nodes the numerator \(xP/g=xT M\) cancels the \(T\) factor of the selected hull derivative, leaving degrees at most \(4-k,5-k\), within the barycentric zero budget. The actual zero first primitive on all seven heads gives \(\mathcal M(H')=0\) by the degree-four \(gQ_4\) law. Equations (16)–(18), with these three homogeneous moment zeros, are exactly the fixed resultant premise and its nine homogeneous equations on eight unknowns in the cited seven-moment endpoint. Its rigorous finite checks include all real \(\vartheta\) and every reciprocal resonance, and prohibit any nonzero moment vector. This is the required contradiction, for the actual six-earlier-head chronology with any active allocations.

All counts \(6\le j\le10\) have now failed for every active allocation, including repeated denominator roots. The earlier coprime and nonliteral rank-one exclusions complete the real M6 live corefree rank-one theorem.

## Replay and scope

The new deductions are signed measure, physical pole chronology, original grade and cofactor transfer arguments. The fixed arithmetic checks are the pinned earlier proper-contact, fixed-quartic, maximal-ratio, and seven-selected-moment proofs. No whole-tableau Lean formalization or unrestricted stage-count upgrade is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
