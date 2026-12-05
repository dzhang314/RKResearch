# First-ghost fixed-Legendre chart: complete dead-fifth exclusion

**Scoped theorem.** Consider the actual real width-20 ordinary order-fourteen \(C(2)\) tableau in the nonterminal \((e_6,e_7,e_{11})=(13,15,19)\) window, with fifteen live numerical \(d\)-labels, all dirties singleton, five literal joint-zero ghosts of which the first physical row is one, and no weighted cleans. The [fixed-Legendre prefix reduction](../dirk14-fifteen-live-first-ghost-fixed-legendre-prefix/README.md) pays four other literal pure ghost axes \(K_0\subset F_6\), silent \(f_5=3\), the fixed rational head with numerator shifted \(L_7\), and an uninterrupted first-five proper exterior prefix with live fourth, implicit fourth and explicit fifth.

We prove that the fifth proper head cannot be zero. This closes **every dead-fifth case** of this particular first-ghost, fifteen-live-label chart, leaving the live-fifth case separate.

## 1. Exact normalized donor mesh and a later-origin guard

Assume the fifth head is zero. Its clock \(r\) is an actual root of shifted \(L_7\), and \(0<r<1\). Use the actual normalization and head scaling of the preceding prefix packet: the first four proper clocks \(t_i=c_i/r\) have fixed monic hull
\[
 U(X)=X^4+aX^3-\frac{120a+150}{70}X^2
       +\frac{60a+100}{70}X-\frac{8a+15}{70},
\]
where
\[
 a=-15/8+1/(2P(r)),\quad
 P(r)=13728r^6-44352r^5+55440r^4-33600r^3+10080r^2-1344r+52.
\]
The fifth proper clock is one, and \(U(0),U(1),P(r)\ne0\) by the earlier proof. Put
\[
 \begin{split}
 N(X)&=\frac{210X^3+(210a+140)X^2-(220a+345)X+45a+84}{420},\\
 H(X)&=L_7(rX),\qquad
 D(X)=\operatorname{rem}_U\big(N(X)H(X)/X\big),\\
 V(X)&=(X-1)U(X),\qquad f(X)=XV(X).
 \end{split}
\tag{1}
\]
The division by \(X\) is its polynomial-quotient inverse, paid by \(U(0)\ne0\). The genuine rescaled denominator \(D\) has degree exactly two by the preceding proof. On the first four true live heads \(h_i=t_i/N(t_i)\), and on every dirty row in these normalized coordinates \(Dh=H\), with nonzero actual denominator. The fifth head is zero by assumption. The literal origin head is zero, independently of \(H(0)\).

The actual four-mask principal array \(T\), obtained by omitting the four actual \(F_6\) axes, satisfies
\[
                     Tp-Jp\in h\mathcal P_2\quad(\deg p\le6),
                 \qquad Th,T(Ch)\in h\mathcal P_2 .
\tag{2}
\]
No order or triangularity assumption on a reordered label system is used. At least fifteen distinct dirty labels exist, so a sixth proper clock must occur. The scalar input \(f\) of degree six vanishes through the first five proper debuts and through any later numeric origin before the sixth. Its ordinary primitive \(Jf\) on the first four live heads has required multiplier
\[
                        R_f\coloneqq\operatorname{rem}_U(NJf/X).
\tag{3}
\]
This is a genuine quadratic, determined by those four donor values, since the actual inputs and images there are zero. Its value at zero is the exact formula
\[
                         R_f(0)=\frac{(8a+15)(98a+205)}{12348000}.
\tag{4}
\]
The replay below checks this value nonzero for all seven fixed \(r\) roles at prime 643, with the required algebraic-place guards. A later dirty at numeric zero has nonzero head (since \(H(0)=-1\) and its actual \(D(0)\ne0\)). If it intervened between the fifth and sixth distinct proper debuts, the scalar input and principal image of \(f\) would still vanish there, as would its scalar primitive \(Jf(0)\). Equation (2) would require \(R_f(0)=0\), contradiction. Dirty labels are singleton, so there is no other repeat in the preceding exterior prefix. Thus the actual next retained row after the fifth is the sixth distinct proper debut.

## 2. Two undivided sixth equations

The fixed polynomial
\[
             W(X)=-\frac{1400}{2a+5}X(X-1)(2X-1)(7X^2-7X+1)
\tag{5}
\]
matches the genuine head at the literal origin, the first four donor clocks, and the dead fifth. Indeed \(2a+5=70U(1)\ne0\), \(NW-X\) is divisible by \(U\), and \(W(0)=W(1)=0\). It has degree at most five. Let \(R_W,R_{XW}\) be the remainders \(\operatorname{rem}_U(NJW/X)\) and \(\operatorname{rem}_U(NJ(XW)/X)\), respectively. The exact formulas, in the generic rational coefficient field of \(a\), are
\[
\begin{split}
 R_f&=\frac{(8a+15)(98a+205)}{12348000}
      -\frac{84a^2+257a+160}{1234800}X-\frac{9a+20}{137200}X^2,\\
 R_W&=-\frac{8a+15}{18(2a+5)}+\frac{3a+5}{9(2a+5)}X,\\
 R_{XW}&=\frac{8a+15}{126(2a+5)}
         -\frac{10(3a+5)}{63(2a+5)}X+\frac{4a+5}{14(2a+5)}X^2.
\end{split}
\tag{6}
\]
In particular \(R_W\) is **affine**, a crucial degree guard for the eventual resultant. Also \(Jf(1)=JW(1)=J(XW)(1)=0\) exactly.

Let \(z\) be the actual normalized sixth proper clock and \(\delta\) its actual diagonal, without assuming its head or diagonal is zero. By §1, the whole preceding retained prefix is precisely the actual origin and first five proper rows. The scalar input \(f\), and the two actual compensated inputs \(W-h,\ XW-Ch\), vanish everywhere in that strict prefix. Their three \(T\)-outputs at \(z\) are therefore exactly \(\delta f(z),\delta(W(z)-h_z),\delta z(W(z)-h_z)\). The genuine laws (2) give
\[
 \begin{split}
 Jf(z)-h_zR_f(z)&=\delta f(z),\\
 JW(z)-h_zR_W(z)&=\delta(W(z)-h_z),\\
 J(XW)(z)-h_zR_{XW}(z)&=\delta z(W(z)-h_z).
 \end{split}
\tag{7}
\]
The scalar degrees are at most six, and the two marked inputs use the genuine head and first clock multiple. The three quadratic multipliers are fixed at the first four live heads by (3), (6), since the compensated numerical inputs and outputs vanish there. No assertion of a pure seventh-grade scalar law has been made.

Using \(D(z)h_z=H(z)\) and eliminating \(\delta\) in (7) gives the two exact polynomial equations \(\mathcal A(z)=\mathcal B(z)=0\), where
\[
 \begin{split}
 \mathcal A&=fD(DJW-HR_W)-(DJf-HR_f)(DW-H),\\
 \mathcal B&=DJ^2W-H(XR_W-R_{XW}).
 \end{split}
\tag{8}
\]
These comparisons are undivided in \(h_z,\delta\) and the multipliers. They also cover a possible dead sixth.

At each first-four proper root of \(U\), (1), (5), and the defining remainders give \(DW-H=DJf-HR_f=DJW-HR_W=0\), and the analogous value for \(J(XW)\). At the dead fifth \(X=1\) these equalities hold because \(H(1)=W(1)=0\) and the three primitive values vanish. Consequently \(\mathcal A\) is divisible by \(V^2\) (each of its two product terms has two vanishing factors at each distinct root); \(\mathcal B\) is divisible by \(V\). These hull factors cannot vanish at a genuine distinct sixth. By (6) and \(\deg D=2,\deg H=7,\deg f=6,\deg W\le5\), the two quotients have degree at most six and four respectively:
\[
                          \overline{\mathcal A}=\mathcal A/V^2,\qquad
                          \overline{\mathcal B}=\mathcal B/V.
\tag{9}
\]

## 3. Exact fixed-place exclusion of the sixth

At prime 643, shifted \(L_7\) splits into seven distinct roots and its leading coefficient is a unit. For each of those possible residues \(r\), construct \(a,U,N,H,D,V,f,W,R_f,R_W,R_{XW}\) in that order from (1), (5), (6). The prescribed denominators \(P(r), U(0), U(1)\) and numerical rational denominators are all units at every role, including the denominator in (4). All polynomial divisions are monic remainder or quotient divisions; the only quotient inverse for \(D\) is \(X\bmod U\), guarded by \(U(0)\). The following exact table gives the two quotients' full degrees (six and four), \(R_f(0)\), and their degree-\((6,4)\) Sylvester resultant:

| \(r\) mod 643 | \(R_f(0)\) mod 643 | resultant mod 643 |
|---:|---:|---:|
| 69 | 227 | 92 |
| 101 | 463 | 294 |
| 265 | 227 | 230 |
| 322 | 441 | 446 |
| 379 | 496 | 65 |
| 543 | 528 | 496 |
| 575 | 104 | 361 |

Every entry is nonzero. Both exact replay modes construct the coefficients independently and check the fixed-degree resultant (ordinary polynomial resultant vs. explicit Sylvester determinant) including the degree and specialization guards. The mod 643 table covers **all** seven residues, not a single chosen real embedding.

This proves a characteristic-zero exclusion. The actual absolute fifth clock \(r\) is an algebraic root of \(L_7\); its minimal polynomial need not be assumed irreducible of degree seven. Normalize \(L_7\) by its leading coefficient, which is a unit at 643, so \(r\) is integral over \(\mathbb Z_{(643)}\). Choose any prime at 643 in \(\mathbb Q(r)\). Its residue for \(r\) is one of the seven tested roots, and the unit guards ensure all the expressions (1)--(9) specialize regularly. Monic polynomial divisions commute with reduction. The resultant of the fixed degrees six and four reduces to the nonzero entry in the table, so is nonzero in characteristic zero. In particular the two quotient polynomials cannot have any common root, even over an algebraic closure of \(\mathbb Q(r)\). No reduction of the unknown real sixth clock was performed.

A genuine sixth proper debut would have to be a common root of (9) by (7)--(8), contradiction. Such a sixth necessarily exists among the fifteen distinct dirty labels. This eliminates the dead-fifth branch entirely, without addressing the distinct live-fifth prefix.

## Replay

The shared verifier pins the finite first-ghost prefix reduction. A short exact symbolic replay over \(\mathbb Q(a)\) verifies (4)--(6), including the affine degree guard and the dead-fifth primitive zeros. Then the all-seven split-prime roles verify the arithmetic in (8)--(9) with all denominators and fixed degrees checked. The proof is mathematical, not a new end-to-end Lean certificate or an unrestricted stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
