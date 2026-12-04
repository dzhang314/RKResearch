# Eighteen-site seed-only upper capacity is excluded without a fourth-rank floor

Consider the original real strictly explicit width-26, order-16 tableau with \(f_8=10\), zero first reverse seed, actual \(L_6=E_8^\perp=P\) of rank seven, and seed-supported \(P\). Suppose it has eighteen physical quadratic seed sites on at least fifteen numerical clocks, actual \(f_5=5\), and a nonzero uniform polynomial fifth seed trace of rank \(q\). The **upper capacity** \(q=h-3\), where \(h\) is the number of physically living offseed stages, is impossible. In particular this part of the [older seed-only saturation](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-saturation/README.md) does not require \(f_4=4\). We do not claim that the seed-only case with zero uniform fifth trace, or the distinct lower capacity, has been disposed of here.

## 1. Original forward ingress and a common weighted error

The same ordinal Gram and trace-count proof as in Sections 1 and 3 of the old saturation applies: \(h+z=8\) where \(z\) is the number of silent offseed sites, the \(h=q+3\) living offseed clocks are distinct, and the true uniform \(F_5\) trace is \(J\mathbb R[X]_{\le q-1}\), \(\deg J\le6-q\). Here \(H\) is the monic hull of those \(h\) living offseed clocks and it has the true terminal factor \(X-1\). The scalar identity \(\int_0^1 JHR=0\) for \(\deg R\le6\) follows from the actual marked ordinary fit degrees.

In the polynomial/divided forms the fit of \(J\) is a signed base row times a polynomial of degree at most \(5-q\) and the base moments are paid through fourteen. In the localized form its polynomial fit part has degree at most \(4-q\), the \(\mathbf d\)-moments are paid through thirteen, and the genuine localized extra has zero scalar moments. These are exactly the actual \(P\) forms from [early reverse classification](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands). They also give the useful identity, writing \(L\) for the original physically live offseed set,
\[
 \sum_{i\in L}b_i J(c_i)R(c_i)=\int_0^1 J(X)R(X)\,dX
                          \qquad(\deg R\le q+9).
\tag{1}
\]
For these products the ordinary degree is at most fifteen and the signed degrees at most fourteen or thirteen, respectively. In particular, with no division by a weight or a polynomial read,
\[
 M_i\coloneqq\int_0^1 J(X)\frac{H(X)}{X-c_i}\,dX
                            =b_iJ(c_i)H'(c_i).
\tag{2}
\]

All actual \(F_7\) reads are zero at \(L\) by seed support of \(\mathbf b\odot F_7\subseteq P\). Let \(S\) be the silent offseed coordinate space and \(K=F_5\cap S\) its actual seed-zero part. The old direct first-left test removes the case \(S\subseteq F_6\) on a fixed grid and the corresponding full-silent-kernel case; hence, on the fixed-grid residues below, \(K\) has codimension one in \(S\), is invariant under \(C\), and \(F_6\cap S=K\). Indeed the first actual \(C\)-mark of a noninvariant codimension-one \(K\) would give all \(S\) in \(F_6\). This uses only the original pure rows and the ordinary degree-\(\le6\) first positive left primitive, not any grade-four lift. If the physical origin is silent offseed instead, \(K\) consists of all other silent offseed axes (and the origin is handled by an \(X\)-mask). These are the same true support properties as in the old upper-capacity ingress.

For an actual \(F_5\) seed lift \(u\) of \(J\), put \(\mathbf f=J(\mathbf c)-\mathbf u\in E_{\max(5,\deg J)}=E_5\). It is seed-zero and its values at \(L\) are exactly \(J(c_i)\). Let \(I_j(t)=\int_0^t X^j J(X)\,dX\). On genuinely live offseed sites use
\[
 E_j(i)=\sum_{\ell\in L,\ \ell<i} a_{i\ell}c_\ell^j J(c_\ell)
                                  + \eta_i\zeta^j-I_j(c_i),
\tag{3}
\]
when \(S/K\) is used on the fixed grid. Here \(\zeta\) is the actual scalar clock action on \(S/K\), and \(\eta_i\) is the original \(A\)-read of the silent restriction of \(\mathbf f\) modulo \(K\); \(AK\subset F_6\) has zero read at \(L\). The error is the offseed read of \(A C^j\mathbf f-I_j(\mathbf c)\). Its pure grade follows from the actual scalar primitive and the chosen pure advance, as specified below. No vanishing of individual off-diagonal entries or a per-clock choice of primitive values is assumed.

## 2. All fixed-grid small upper cases

When \(JH(0)=0\), the actual positive Gram shows that \(JH\) is the fixed simple nine-point Lobatto hull; in particular \(J\) is nonzero at every live offseed clock. An actual live origin is necessarily clock zero. With \(a,b\) the first two nonzero offseed live clocks, use the following degree payments.
* **\(q=2\), live origin.** Choose actual \(F_5\) seed lifts \(u,v\) of \(J,XJ\). Since \(v-Cu\in F_6\cap S=K\), each \(A C^j u\) for \(1\le j\le3\) can be replaced by \(A C^{j-1}v\) modulo a quiet kernel advance. Thus \(E_1,E_2\) are quiet in \(F_6,F_7\); \(E_3\) is an actual \(F_8\) error. The three true probe rows \(\mathbf f,C\mathbf f,C^2\mathbf f\in E_7\) give three vanishing weighted moments; the physical origin is pure-zero. On five distinct live clocks this means \(M_i E_3(i)=\lambda c_i\).
* **\(q=1\), live origin.** There are four live clocks. The same three true \(E_7\) probes, together with the anchored origin, earn all \(F_8\) quiet on these clocks by ordinary Vandermonde: the other three values \(b_i J(c_i)w_i\) must vanish for every \(w\in F_8\). Thus \(E_1,E_2\) are quiet (degree-six and degree-seven inputs). The degree-eight input and actual \(A C^3u\) place \(E_3\) in \(F_9\); two true probes \(\mathbf f,C\mathbf f\in E_6\) and the anchored origin once more give \(M_i E_3(i)=\lambda c_i\). This uses the actual order payment \(1+9+6=16\).
* **\(q=1\), seed origin.** No offseed live clock is zero, so the first two quiet errors \(E_0,E_1\) may use degree-five and degree-six inputs without an origin mask. The degree-seven error \(E_2\) is in \(F_8\), with three true \(E_7\) probes on four distinct live clocks; hence \(M_i E_2(i)=\lambda\), with no zero-origin restriction.

Here the one- or two-dimensional null spaces of the raw moment matrix are precisely the Lagrange top-coefficient profiles \(P(c_i)/H'(c_i)\) of the indicated degree. In each case take \(s=1\) for live origin and \(s=0\) for seed origin. At \(a\) all earlier live terms in the two quiet tests are zero. Thus \(\eta_a\zeta^s=I_s(a)\) and \(\eta_a\zeta^{s+1}=I_{s+1}(a)\). The fixed replay verifies \(I_s(a)\ne0\), so \(\zeta=I_{s+1}(a)/I_s(a)\). At \(b\) the only nonzero possible predecessor in those tests is \(a\). A sum of two geometric sequences with bases \(a,\zeta\) obeys the same two-root recurrence even if \(a=\zeta\) or a coefficient is zero. Consequently the next paid errors are
\[
 \begin{split}
 E_{s+2}(a)&=\zeta^2 I_s(a)-I_{s+2}(a),\\
 E_{s+2}(b)&=(a+\zeta)I_{s+1}(b)-a\zeta I_s(b)-I_{s+2}(b).
 \end{split}
\]
The ratio equality from (2) and the moment null space is \(M_a E_{s+2}(a)/a^s=M_b E_{s+2}(b)/b^s\). Clear \(I_s(a)\), \(a^s\), \(b^s\), with actual nonzero \(a,b\). The exact replay gives nonzero residues for 210, 42 and 210 ordered choices in the three cases, at both split primes 1033 and 100483. It also checks the nonzero \(I_s(a)\) guards. All denominators in the polynomial moments are units and the seven simple proper roots reduce bijectively, so the residue computation excludes the characteristic-zero fixed cases.

The other fixed cases in the [old upper-capacity analysis](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-saturation/README.md#5-the-live-origin-and-seed-origin-upper-capacity) use only the marked uniform \(F_6\) traces and quiet \(F_7\) rows: seed-origin \(q\ge2\) and live-origin \(q\ge3\) are excluded by its exact two-by-two forward determinants. They require no actual fourth-rank hypothesis.

## 3. Silent-origin moving upper quintic

If the origin is silent offseed and \(JH(0)=0\), the first properly masked \(XJ\) primitive already contradicts the fixed-grid replay, since all other silent axes are in \(K\). Otherwise \(G=JH/(X-1)\) is orthogonal through degree six for \(1-X\), and has degree seven or eight. The old fixed \(K_7\) Radau test and its moving \(q\ge2\) tests use only forward primitives on the actual \(F_6\) marks \(X^jJ\), so do not use \(f_4=4\). Leave only \(q=1\), degree-five \(J\), and \(G=K_8+\eta K_7\) of degree eight, where \(K_j\) are monic for \(1-X\).

Write \(0\ne a,b,c\) for the three distinct nonunit live offseed clocks in physical order; the live terminal is one. No live site is at zero because \(JH(0)\ne0\). In (3) the silent term vanishes for every \(j\ge1\): all nonorigin silent axes are in \(K\), and the actual origin is masked. The first degree-six primitive gives \(I_1(a)=0\); at \(b\) the quiet \(E_1\) gives \(a_{ba}aJ(a)=I_1(b)\). The degree-seven error \(E_2\) has the three actual \(E_7\) probes on four live clocks, so \(M_iE_2(i)=\lambda\); hence
\[
                         M_a I_2(a)-M_b[I_2(b)-aI_1(b)]=0 .
\tag{4}
\]
None of these steps reflects a primitive or divides by an ordinary mass.

For the exact elimination, the left norm is the symmetric product of \(I_1(a)/a^2\) over a distinguished moving root and a quintic \(J\) from the other seven roots. It has degree at most 210 by the one-large-root estimate. The second norm is the product of (4) over ordered distinct \(a,b,c\) among the eight moving roots, with \(J\) their quintic complement. It has degree at most 1134: as \(|\eta|\) tends to infinity, seven roots stay bounded near the simple roots of \(K_7\), and just one may grow linearly by the root sum. A factor of (4) then has growth at most degrees \(8,8,1,2\) when that large root is respectively \(a,b,c\), or a root in \(J\), since \(M_i\) is linear in each retained hull root and independent of the omitted live root. The respective occurrences are \(42,42,42,210\). Both products are symmetric polynomials in the full root multiset, with coefficients integral at 4001 (all moment denominators are units there); their identities also hold with repeated roots.

The exact interpolation at 1135 distinct values in the prime field, computing finite splitting-field products, gives left residue degree 210, second residue degree 588, and gcd one. The left residue degree reaches its characteristic-zero bound and thus supplies a unit leading coefficient. Any common characteristic-zero zero would give a nonconstant common monic factor over the rationals, integral at 4001 because it divides the left polynomial with unit leading coefficient. Its reduction remains monic of the same positive degree and divides both residues, contrary to the exact gcd. The second degree need not be preserved. Thus the remaining moving upper case is impossible.

Together with the cited genuine forward tests, this closes the stated upper capacity without any fourth-rank floor or reverse port. The lower capacity and original \(f_5=5,q>0\) ingress are separate; no global stage bound or Lean-native theorem is claimed.
