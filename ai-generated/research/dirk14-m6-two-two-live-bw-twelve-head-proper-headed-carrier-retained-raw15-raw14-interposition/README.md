# Real DIRK14: the retained raw15 carrier requires a pure or literal-unit raw14

**Theorem.** Consider the original real order-14 width-19 \(M_6(2,2)\) case with full \(E_{11}\), both live numerical pools, twelve heads, an escaping fourth, a unique proper formal headed mark, and a shared proper headed carrier \(\theta\) with four distinct amplitudes and unique weighted inverse retained root at physical raw15. Retain literal raw19 and compensate only raw18. The next actual raw14 must interpose: it is either pure at \(\theta\) or an additional literal unit \(c_{14}=1\). No conclusion about either surviving interposition, other carrier positions, or an unrestricted stage bound is asserted.

The first three weighted nonzero distinct clocks \(1,x,y\), at raws \(17,16,15\), have \(y\) on the carrier. Use the normalized \(p_3,p_4,p_5,L,\phi,\alpha,D,\mu,H\) and first-four parameters of the [actual raw15 fourth/fifth calculation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-consecutive-fifth-zero-diagonal/README.md). In particular, \(H=\ell R\); the possible \(H_{15}/\beta_{15}=0\) is **allowed**. The [physical retained-root traces](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) make an off-carrier repeated nonzero clock in this prefix a genuine formal repeat and leave only raw2 and possibly the root as original nonterminal zero ordinary weights. A literal extra original unit is weighted, off \(U\), and has nonzero \(H\) by the full unit trace: a second zero-head unit would be indistinguishable from literal raw19 in that trace, because the only possible other distinguishing singleton is raw2.

## 1. Neither early formal repeat is possible

Suppose either raw14 is a proper formal repeat or raw13 is such a repeat following a new exterior raw14. There is still only **one** carrier row on the prefix, with \(U_{15}\ne0\) by the actual four-amplitude support. At most two other distinct nonzero exterior labels \(s\) have appeared besides the repeated mark \(a\). Set
\[
                 g(X)\coloneqq X(X-a)\prod_{s\ne a,\ \mathrm{exterior}}(X-s)^2 .
\]
This is anchored and has degree at most six. Its actual \(\beta g\) is zero off the carrier on the entire prefix, so it agrees there with a multiple of \(U\), with the coefficient fixed by the true weighted raw15. The two physical formal rows have unequal head ratios by full trace. A functional supported on them with \(\Lambda H=0,\ \Lambda\beta=1\) also kills \(U\). By triangularity, applying \(T\) to the matched inputs agrees where \(\Lambda\) is supported. The [true grade-six scalar error and the advance of \(U\)](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations) are in \(H\mathcal P_3+\mathbb R U\), so \(\Lambda\) gives \(Ig(a)=0\). But \(X(X-a)\) is strictly negative in the open interval between 0 and the nonzero real \(a\); the squared factors vanish at only finitely many points. The oriented integral is strictly nonzero (negative for \(a>0\), positive for \(a<0\)). Thus both such formal repeats are impossible.

## 2. Two actual scalar equations exclude delayed pure raw13 after a proper raw14

Suppose raw14 is the actual new exterior fourth \(u\), with nonzero normalized diagonal \(\delta\), \(\omega=\delta/(u-y-\delta)\), and \(N=H_{14}/\beta_{14}\ne0\). The true fourth commutator on \(\beta p_4\) has normalized exterior head multiplier \(-c(X)\), where
\[
                       c(X)\coloneqq\delta^2u(u-y)(X-1)(X-x)/N .
\]
Its carrier coefficient is determined by its zero earlier value at raw15. Suppose raw13 is pure at \(y\). In the actual block, \(U=F\beta+G H\) with \(F,G\ne0\), the pure \(H_{13}\ne0\), and the weighted \(U_{15}/\beta_{15}=F-G L(y)\ne0\). The actual third primitive and third commutator give \(T(\beta p_3)_{13}/H_{13}=1\) and \(\nu=T_{13,13}=D(y)=-(1+\omega)\alpha(y)\). To see the diagonal read, let \(A,B\) be the strict \(y,u\) contributions to this advance divided by \(H_{13}\). Then \(A+B=1\), \((u-y)B=\alpha(y)\), and the third commutator is \(-(1+\omega)(u-y)B-\nu\). The actual \(p_4\) advance is \(\alpha(y)H_{13}\).

Let \(J_y\coloneqq y-u-\delta-\nu\) and \(r\coloneqq G/F\). The fourth commutator's **local** value at raw13 is \(J_y\alpha(y)H_{13}\), using the actual advance at \(u\) and the literal diagonal. Its calibrated **global** value is \(-c(y)H_{13}/(1-rL(y))\), by the zero weighted-carrier value at raw15. Thus
\[
                     (1-rL(y))J_y\alpha(y)+c(y)=0 .             \tag{1}
\]
Since \(c(y)\ne0\), \(J_y\alpha(y)\ne0\). This earns the later \(\alpha(y)\) guard without requiring \(L(y)\ne0\).

For the second equation, let \(f\) be the anchored cubic interpolating the three measured head ratios \(B_1=-L(1),B_x=-L(x),N\) at \(1,x,u\). In coordinates it is
\(f=-L+ (X/4+\omega(u-y)-u/4)p_3\).
The actual inputs \(\beta(X-y)f\) and \(H(X-y)\) agree everywhere through raw13: by construction at the three exterior readings, by the factor \(X-y\) at **both** carrier rows, and by anchoring at literal raw19. Put \(j=I[(X-y)f]\). By the true degree-four error and \(T(H\mathcal P_1)\subset H\mathcal P_2+\mathbb R U\), \(\beta j\) fits \(H\) times one quadratic plus a multiple of \(U\) on the whole prefix. Let \(q\) be the quadratic fitted by \(j(s)/B_s\) at \(1,x,u\). The pure and weighted readings at \(y\) then show \(q(y)+r j(y)=0\): the pure reading fixes \(q(y)+\kappa G=0\) and the weighted one gives \(j(y)=\kappa F\).

Both are affine equalities in the same actual \(r\). Their undivided two-by-two determinant cannot be zero. The [exact identity](checks.py) verifies that its reduced polynomial numerator, up to a nonzero rational factor, is
\[
 x^2(x+1)(x-1)^2\,\mathrm n(u-y)^3\,\mathrm n(\alpha(y))^2 ,
\]
where \(\mathrm n\) is the polynomial numerator of the corresponding reduced earlier rational function. All are nonzero at the actual bank, including the guards from (1). This excludes the delayed pure raw13 for **either** zero or nonzero actual third carrier ratio.

## 3. The delayed literal unit raw13 after a proper raw14 is impossible

For a literal unit at actual raw13 (\(z=0\)), the same local third calculation gives \(\nu=D(0)\), and the actual fourth commutator gives
\[
                           (u+\delta+D(0))\alpha(0)=c(0).        \tag{2}
\]
Its right side is nonzero since \(x,u,u-y,\delta,N\) are nonzero, so \(\alpha(0)\ne0\).

Let \(K=I(Xp_4)\), and let \(\psi\) be the quadratic interpolating \(u\alpha(0),K(1)/L(1),K(x)/L(x)\) at \(0,1,x\), respectively. These are the three actual exterior values of the \(Xp_4\) error multiplier: the unit value comes from the true zero \(p_5=(X-u)p_4\) history through the unit, and the other two from the earlier zero histories. The true fourth read is
\[
                        K(u)+N\psi(u)-u p_4(u)\delta=0.         \tag{3}
\]

For one more actual head advance, take the anchored quartic
\[
              h(X)\coloneqq-X L(X)+[X/4+u(\omega-1/4)]p_4(X).
\]
The two highest possible terms cancel. The physical equalities \(\beta h=H Z\) hold throughout the prefix, with \(Z\) the clock diagonal: at \(1,x,y\) this is \(H=-\beta L\) on the earlier bank, at \(u\) it uses \(N=\omega p_4(u)-L(u)\), and at the two literal zero clocks both inputs vanish. Thus \(Ih(s)/B_s\) at the four exterior samples \(0,1,x,u\) is a quadratic fit with zero value at 0. The true \(T(HZ)\) bound and the scalar degree-four error are the same paid bands as in the pure proof. Reading its remaining affine fit gives
\[
 (x-1) I h(u)+\frac{u(u-1)N I h(x)}{x L(x)}
                      -\frac{u(u-x)N I h(1)}{L(1)}=0.           \tag{4}
\]
No division by the actual head ratio at the carrier \(y\) is made.

The exact reduced guarded numerator degrees in \((x,\omega)\) of (3),(4),(2) are \((10,5),(10,5),(12,6)\). Their three padded pairwise \(\omega\)-resultants, with only earlier nonzero guards removed, have joint primitive gcd \((x^2-3x+1)^3(x^2-x+1)^6\). The latter factor is positive. In the original golden quadratic quotient the three original \(\omega\)-polynomials have constant gcd, excluding the former. The actual \(\alpha(0)\) and original earlier \(x\)-clock gap guards suffice; no case of a lost projected leading coefficient is discarded.

If raw14 were proper, the next physical raw13 must be new exterior, repeated formal, pure, or literal unit. The new exterior is excluded by the [consecutive-fourth/fifth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-consecutive-fourth-fifth-exclusion/README.md), and the other three have just been excluded. A proper raw14 is therefore impossible. The same early sign argument excludes a formal repeat at raw14, leaving exactly the two stated pure or unit interpositions.

## Replay

Fast/direct rebuild the pure match in expanded or interpolated form, verify the determinant with actual guards, and independently check the unit projections by sparse padding or the full-degree-bound univariate integer identity. The exact original quadratic gcd and strict-sign argument are not numeric tests of a tableau or native Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
