# The next-clean singular fit also fails in the q-first eleventh-row pole

**Result.** Retain the original real strict nineteen-stage
ordinary rooted ERK12 nonfixed active pole in the protected
two/five full-spread chart. Consider \(q7,u8\) with the
later pole peer at physical 11. By the
[q-first clean9 theorem](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-third-repeat/README.md),
the sole pole is the old \(t=c_3\) clock and the clean
physical 9 clock is the old fourth dirty \(u\). Normalize
by \(t\), put \(z=q/t,\ r=u/t,\ x=c_{10}/t\), and
\(D(Y)=S_5(Y)+(3+z+r)/5\).
Then \(D(x)=0\) is impossible. Together with the
[old repeated singular fit exit](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-singular/README.md),
only \(D(r)D(x)\ne0\) remains for this q-first eleventh
placement. Both neutral and nonneutral original tableaux
are covered. The regular chart, u-first, and all higher
pole positions remain open; no stage bound changes.

Use genuine rooted grade equal to size minus one.
The exact actual normalized affine \(S_5,S_v,L\),
with \(S_v=-3S_5\), are those of the
[q-first early proof](../erk12-nineteen-protected-two-five-nonfixed-active-pole-ninth/README.md).
The nonzero donor labels \(1,2,z,r\) are distinct.
All first dirty representatives are by 8, the old
repeat is clean 9 at \(r\), and the only later dirty
peer is 11. Thus 10 is clean and
\(x\ne0,1,2,z,r\). The case \(x=1\) is impossible
because every nonterminal at the active nonfixed pole
is dirty. No assumption is made about signed ordinary
weights, the sign of the clocks, or the location of the
singleton \(d\)-clock (its actual tap is zero).

## 1. The two genuine paid comparisons

Write \(J\) for primitive from zero, and set
\[
 \begin{aligned}
 P&=3z^2-15z+20,& \Lambda(Y)&=5S_5(Y)+3+z,&
                 D(Y)&=(r+\Lambda(Y))/5,\\
 K(Y)&=Y(Y-2)(Y-z),& E_r&=(Y-1)K,& E&=(Y-r)E_r,\\
 B_r&=JE_r,& B_1&=J[YE_r],&
                 B_*&=B_1+\Lambda B_r .
 \end{aligned}
\]
At each actual clean row 9 and 10 every scalar tap
is on the old hull \(\{0,1,2,z,r\}\) apart from
the separately zero \(d\)-tap. In particular the extra
clean \(r\)-donor for 10 is still an \(E\)-zero.
The actual fifth primitive gives
\(D(y)W_y=-JE(y)\), and hence
\(D(y)M_y=-B_*(y)\) for \(M_y=W_y-5B_r(y)\).

The honest \(Aw,A(C^2v)\) and reflected model
comparisons of the
[paired eleventh-row computation](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-singular/README.md#2-the-actual-fourth-clean-row-and-the-advancing-pole)
were paid before substituting its singular clocks.
In the notation of that proof they give
\[
 \begin{aligned}
 C_*M_r&=K(r)^2/2,\qquad
 C_*=\frac{z+2+1/[5(r-1)]-V/[5r(r-1)]}{1}
                                      -3(3+z+r)/5,\\
 \tau&=\frac{V(r-2)(r-z)}{M_r},\qquad
 [C_*-(x-r)\tau]M_x=K(x)^2/2,\\
 [C_*-(1+5D(1)-r)\tau]E(x)
       &=D(1)[-\tau M_x-K(x)K'(x)-5C_*E_r(x)] .                \tag{1}
 \end{aligned}
\]
For the exact original scope of the last line, the
advancing pole difference uses two separate actual
taps \(\lambda,\mu\) into clean 9,10, normalized by
the nonzero \(\Delta W\) on the two pole peers.
The genuine \(AE\)-difference gives \(\mu E(x)=D(1)\).
The original \(Aw\) and \(A(C^2v)\) comparisons
give respectively
\(\lambda M_r+\mu M_x=1+5D(1)-r\) and
\(C_*=\lambda V(r-2)(r-z)+\mu[-K(x)K'(x)-5C_*E_r(x)]\).
Eliminating those two actual taps gives (1), without
assigning an ordinary order to a cleaned subtableau.

## 2. Original finite reduction of the singular branch

Now assume \(D(x)=0\), whence \(r=-\Lambda(x)\).
The actual slope \(S_5'=-(z-2)^2/P\ne0\), so
\(D(r)\ne0\) and \(D(1)\ne0\) by \(r,x,1\)
distinct. Then \(B_*(x)=0\). Factoring the genuine
primitive gives
\(B_*(x)=x^2(x-2)(x-z)Q(x,z)/(12P)\), where
\[
 Q=-6x^2z^2+18x^2z-8x^2+9xz^3-21xz^2-8xz+20x
                                    -18z^3+66z^2-60z .
\]
Thus \(Q(x,z)=0\) on the original real tableau.
We may solve the remaining actual values in (1):
\[
 \begin{aligned}
 M_r&=-B_*(r)/D(r),\qquad C_*=K(r)^2/(2M_r),\\
 V&=r+r(r-1)(2z+1-3r-5C_*),\\
 M_x&=K(x)^2/[2(C_*-(x-r)\tau)] .
 \end{aligned}
\]
The \(M_r\) and clean denominator are genuinely
nonzero by the first two lines of (1), since
\(K(r),K(x)\ne0\). These are divisions in the original
real equations; no division by singular \(D(x)\)
or by \(W_x\) occurs.

Substitute these rational expressions (including
\(r=-\Lambda(x)\)) into the last line of (1).
The exact numerator is a nonzero constant times
\[
      x(x-1)(x-2)(x-z)z
               (2xz-5x-3z^2+11z-10)\,A(x,z),
\]
where \(A\) has degrees \((9,25)\) in \((x,z)\).
The replay constructs \(A\) from the displayed
exact equations, not a modular guess.
Every removed factor is nonzero on actual data:
the first five are literal clock guards and the
last linear factor in \(x\) is a nonzero rational
multiple of \(r-x\) because \(r=-\Lambda(x)\).
The clean rational denominators listed above
are paid by actual (1) and \(D(r)\ne0\).
Thus \(A(x,z)=0\).

The original resultant in \(x\) of \(Q,A\) factors,
up to a nonzero rational constant, as
\[
 z^7(z-2)^2(3z-5)^2(z-3)^3(3z^2-9z+4)
                           (9z^2-46z+60)^3\,G_{45}(z).
\]
A finite common \(x\) implies the padded determinant
zero even if a specialization drops the leading
coefficient in \(x\).
The original \(z=0,2\) guards and the negative
discriminant of \(9z^2-46z+60\) eliminate those
factors over the reals.
At \(z=3\), \(Q=-2(x-4)(4x-9)\); \(x=4\) would
give \(r=x\), and \(x=9/4\) gives the original
last-line residual \(1080783/5218304\ne0\).
At \(z=5/3\), \(Q=2x(8x-15)/3\);
\(x=0\) is disallowed and \(x=15/8\) gives
\(11625821375/61033414656\ne0\).
At a root of \(3z^2-9z+4\) the quadratic in \(x\)
really becomes linear, with the coefficient a unit
in its quadratic rational quotient.
The solution there is \(x=(12z+36)/29\), and
\(A((12z+36)/29,z)\) is coprime to \(3z^2-9z+4\)
by the exact rational check. Thus no leading-degree
drop is discarded. The only remaining condition is
the genuine degree-45 factor, of leader
188286357654 in the replay's primitive normalization.

## 3. Original marker gates on the whole degree-45 factor

At actual clean \(p5,q7,r9\), the nonzero marker
\(Q_{\rm marker}\) is linear with root \(t\).
Use \(W_p=-4/3,\ W_q=-z^3P/12\), and the true
\(W_r=M_r+5B_r(r)\) just earned. The original scalar
marker equalities on those three clean probes give
\[
 \begin{aligned}
 &8D_5(zt)-z^2(z-1)P D_5(2t)=0,\\
 &rD_5(rt)-2(r-1)(W_r/W_p)D_5(2t)=0 .
 \end{aligned}
\]
Only the actual \(t,z\ne0\) and fixed \(p\)-amplitude
were canceled. These two quintics in \(t\) must
have zero padded determinant at the original
candidate.

Run `python -B replay.py`. It constructs the
characteristic-zero numerator, degree-45 factor,
and all small-factor checks. At primes 17 and 41
the degree-45 leading coefficient is a unit and
the polynomial is squarefree, with respectively
irreducible degrees \(2,4,18,21\) and \(18,27\).
The \(x\)-leading coefficient of \(Q\) is a unit
on every factor. Therefore any actual \(x\) is
integral at a place over the prime containing
the actual \(z\), since \(Q\) can be made monic
there. The reductions of \(Q,A\) then have one
common root in \(x\) in every factor field:
the replay explicitly verifies that their gcd
is linear, so the reduced \(x\) is determined
even in an extension of that residue field.
All required rational marker coefficient denoms
(\(P,D(r)\) and those used to build \(r,W_r\))
are units on those roots, checked using exact
field inverses. The padded marker determinant
is nonzero in every factor. Its signed
leading/constant residues are
\((-5,5),(-4,-6),(4,-6),(-8,-1)\) at 17,
and \((16,-4),(-19,20)\) at 41.
Thus an original determinant zero cannot occur;
neither any free real \(t\) nor an unguarded
actual clock was directly reduced.

The proof is written and replayed arithmetically
only for this complementary singular subcase.
