# Real DIRK14 width 19: exclusion of the two-head common clock in the nonzero-\(B\) invariant overlap

This packet closes the last simultaneous two-head residual of the *overlapping-mask* real terminal-one C(2) width-19 \(M_5\) chart with full \(E_{11}\), \(k=1,z=2,F_4=U_f,f_5=4,0\ne d\in U_r\), nonzero numeric pooled \(q\), and nonzero ordinary multiplier \(B\). It uses the counted configurations in [common-root cost](../dirk14-m5-invariant-invisible-common-root-cost/README.md), and the exact chronological reductions [outside-degree-two](../dirk14-m5-invariant-invisible-overlap-outside-two/README.md) and [degree three](../dirk14-m5-invariant-invisible-overlap-three/README.md). The new argument requires only their first-six true scalar primitive data and their terminal fits at the four *regular* clocks. It does not treat disjoint masks, \(B=0\), escaping invariance, or a different real width-19 rank chart.

## 1. The same four paid finite observations in both branches

Let \(D(x)=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1\), let \(\tau\) be the overlap clock, and let \(r\ne\tau\) be the other fixed proper common clock, \(D(r)=0\). Write \(P_r(x)=D(x)/(x-r)\). The surviving degree-two outside case has \(\gcd(G,S)=x(x-r)\) and \(\tau\) outside that hull. The degree-three case has \(\gcd(G,S)=x(x-r)(x-\tau)\), with a separate unmasked clean \(\tau\) after sixth. In both cases \(r\) has two distinct unmasked head amplitudes, one among the first three retained rows of the actual compensated bank and the other after the sixth; neither is assigned an ordinary fit. The first six retained rows are distinct: the first three, fifth, and sixth are ordinary proper, and fourth alone is scalar-silent. The fourth state is **either the genuine active zero or the marked later overlap amplitude** at \(\tau\), not a clean retained row.

By the true terminal identity on the regular ordinary head classes in the two reductions, respectively,
\[
             (x-\tau)w(x)\propto P_r(x),
  \qquad     w(x)\propto D(x)/[(x-r)(x-\tau)] .
\]
Multiplying the second by \(x-\tau\) gives the first type of identity, on the same four early regular sites: the two first-three ordinary rows not at \(r\), the fifth, and the sixth. The scalar comparison used by the actual bank identifies \(\widehat w(x/t)\propto (x-\xi_0)w(x)/x\) at these proper sites, all factors guarded, where \(\xi_0=0\) or \(\tau\) is the physical fourth clock and \(t\ne0\) is the fifth. If fourth is active zero, \(P_r(x)\) is a common nonzero scalar times \((x-\tau)\widehat w(x/t)\) there. If fourth is marked, \(P_r(x)\) is instead a common nonzero scalar times \(x\widehat w(x/t)\). Thus an affine fitting line exists in either source, with the intercept zero in the marked case. The exclusion below allows an arbitrary affine intercept, so applies to both without assigning a scalar value to the silent fourth. Nothing is divided by \(x-\tau\) at a masked stage or by a class mass.

Use the six-row scalar parameter \(L\) and put
\[
\begin{gathered}
 J=L+1,\qquad K=3L+5,\qquad M=4L+5,\qquad a=5JKM,\\
 X=x/t,\qquad Y=X/L,\qquad V=r/(tL),\\
 C(Y)=aY^3+bY^2+cY+d_0,\qquad
       (b,c,d_0)=(-12KM,36K,-24),\\
 Q(Y)=aY^4/5+bY^3/4+cY^2/3+d_0Y/2,\quad
 n=35-L,\quad \omega=5L(L+5),\quad a_1=(5-3L)/30,\quad k_0=-L/30 .
\end{gathered}
\]
Here \(C(Y)=a C_3(LY)/L^3\) for the preceding shape's monic cubic \(C_3\), and \(Q(Y)\) equals \(a/L^4\) times its original primitive quotient evaluated at \(X=LY\). In particular the three first proper coordinates in \(Y\) are distinct roots of \(C\), one of which is \(V\ne0\). The fifth is \(Y_f=1/L\), and sixth is \(Y_s=n/\omega\), both distinct from those roots and from each other. The original sixth quotient \(Q_1(u)/A_1(u)\), at \(u=(35-L)/(5(L+5))\), acquires the same overall scaling under the substitution. Specifically define
\[
 Q_s(Y)=a_1 Q(Y)+k_0 Y(LY-1) C(Y).
\]
At \(Y_s\) the paid head value after the common \(a/L^4\) scaling is \(Q_s(Y_s)/a_1\). This follows from \(A_1(u)=a_1\), \(Q_1=A_1 Q_{\rm old}+k_0 X(X-1)C_3(X)\); the constant \(a_1\) replaces \(A_1(LY)\) only for the sixth read.

Put \(P(Y)=V^5 P_r(rY/V)\), which is polynomial in \(Y,V,r\). Changes of nonzero scaling and the dilated clock are absorbed in two real scalars \(e,f\). Write \(Y_i\) for either of the other two roots of \(C\). The four actual observations now say
\[
 \begin{array}{ll}
 P(Y_i)=(eY_i+f)Q(Y_i)& (\text{two regular cubic roots}),\\
 P(Y_f)=(eY_f+f)Q(Y_f),&\\
 a_1 P(Y_s)=(eY_s+f)Q_s(Y_s).&
 \end{array}
\]
The prior real scalar shape guards \(LJKM\ne0,\ L>-5/4,\ L\ne5\); moreover \(L\ne5/3\) since \(Y_s=Y_f\) at \(5/3\). Hence \(\omega\ne0,\ a_1\ne0\). The fifth and sixth head values are nonzero, since their ordinary classes are active and distinct from the fourth scalar-silent clock; this gives \(Q(Y_f)Q_s(Y_s)\ne0\). These are the only moving nonzero requirements in the eliminant. Neither \(Q(V)\) nor a fitted value at \(r\) is used in the algebra.

## 2. Division-free equation at the two regular cubic roots

For a polynomial \(H(Y)=\sum h_iY^i\) write \(H^{[m]}(n,\omega)=\sum_i h_i n^i\omega^{m-i}\) for the usual homogenization to degree \(m\). Form
\[
 p_f=P^{[5]}(1,L),\quad q_f=Q^{[4]}(1,L),\qquad
 p_s=a_1 P^{[5]}(n,\omega),\quad q_s=Q_s^{[5]}(n,\omega),\quad s=nL-\omega .
\]
The endpoint fits give \(p_f=q_f(e+Lf)\) and \(p_s\omega=q_s(en+f\omega)\). Set
\[
 \Delta=Lq_f q_s s,\qquad
 E=(p_s Lq_f-p_f q_s)L\omega,\qquad F=p_f q_s nL-p_s Lq_f\omega .
\]
Then \(E=\Delta e,\ F=\Delta f\), also checked directly by the scalar Lean module. The indicated endpoint guards give \(\Delta\ne0\). Consequently \(T(Y)=\Delta P(Y)-(EY+F)Q(Y)\) vanishes at the two regular cubic roots.

Exactly
\[
 C(Y)=(Y-V)H(Y)+C(V),\quad
 H(Y)=aY^2+h_1Y+h_0,\quad h_1=aV+b,\quad h_0=aV^2+bV+c .
\]
Thus \(H\) has the two distinct regular roots at an actual solution; no equation \(T(V)=0\) has been imposed. Compute the two division-free coefficient numerators of the remainder of \(a^5T\) by \(H\). Start the power pair \(R_0=(1,0)\), and update
\[
 R_{i+1}=(-h_0R_{i,1},\,aR_{i,0}-h_1R_{i,1}).
\]
It represents \(a^{i+1}Y^{i+1}\) modulo \(H\) if \(R_i\) represents \(a^iY^i\). In degrees \(0\ldots 5\), sum \(N=\sum_i [Y^i]T \cdot a^{5-i} R_i\). At the two actual regular roots \(N_0+YN_1\) is zero, so both \(N_0,N_1\) are zero. The recurrence and initial cubic identity do not use a chosen ordering of these roots or any fitting at the two amplitudes of \(r\).

## 3. Exact characteristic-zero eliminant

\(D\) is primitive and irreducible modulo 31, checked by the degree-six Rabin criterion. Thus \(\mathbb Q[r]/D\) is a field, and the algebra applies at every real proper \(r\), by evaluation in its embedding. The code checks that synthetic division of \(D\) by \(x-r\) has zero remainder in this field. It then verifies exact division of both \(N_i\) by
\[
              D_0=L^3 (L+1)(3L+5)^5(4L+5)^3(L-5)(3L-5).
\]
This is allowed only after the chronological/dilation guard above; the factors are not removed by guessing a modular pattern. For each quotient \(T_i=N_i/D_0\), let \(R_i^*=\operatorname{Res}_{V}(C(V),T_i)\), a characteristic-zero polynomial in \(L\). At an actual solution both vanish; this inference requires no specialized degree of \(T_i\). The exact replay finds both resultants of degree 62, verifies exact division by
\[
                   D_1=(L+1)^8(3L+5)^3(4L+5)^6
\]
and computes the gcd of the degree-45 quotients to have degree zero. All factors of \(D_1\) are nonzero. This contradicts the common real \(L\).

The same quotient polynomials are also tested by a separate finite arithmetic path: at each of six split places of each of two good primes, form the monic synthetic quadratic and obtain the two remainders by Horner reduction over the cubic algebra \(\mathbf F_p[V]/C\), not by the characteristic-zero recurrence. Form the cubic multiplication determinants, with powers \(a^{10}\) and \(a^9\) from the respective \(V\)-degrees, and interpolate the known degree-45 quotients. The nonzero leading products are \((93732,66038)\) at 202751 and \((51822,74359)\) at 202987. Every pair is coprime. No reduction of a prospective physical tableau or moving real root is assumed; the conclusion already follows from the exact characteristic-zero resultants and gcd.

The \(j=1\) [common-origin](../dirk14-m5-invariant-invisible-overlap-common-origin/README.md) and \(j=2\) [inside](../dirk14-m5-invariant-invisible-overlap-inside-two/README.md) exits, together with the two exhausted pockets here and the earlier \(S(0)\ne0\) obstruction, now exclude **all nonzero-\(B\) mask overlaps in this particular invariant chart**. They do not improve the unrestricted real DIRK14 stage bound.

## Replay

Run `bash replay.sh` (Python 3 and Singular, tested with Singular 4.4.1), `lean -j1 TwoHeadOverlap.lean` on stock Lean, and `sha256sum -c SHA256SUMS`. Use `SINGULAR=/path/to/Singular` if needed. The module checks the affine clearing, synthetic cubic identity and guarded remainder recurrence as ring identities; the chronological transfer and full characteristic-zero no-root argument are supplied mathematically here and in the linked scoped packets.


## Independent exact replay without Singular

`python3 -B replay_charzero.py` (python-flint 0.9.0) constructs both
entire quotient polynomials in characteristic zero. It first reduces
the coefficients modulo \(D(r)\) over \(\mathbb Q\) and checks both
initial divisions, then computes the two \(V\)-resultants by a
three-column multiplication determinant in the monic cubic algebra.

For a stripped input of \(V\)-degree \(d\), the retained columns
represent \(a^d\) times multiplication on \(1,V,V^2\). The determinant
is therefore \(a^{3d}\) times the norm; dividing exactly by \(a^{2d}\)
gives the resultant with the original cubic, including its leading
coefficient \(a\). The final fixed division is also exact. The script
checks residual degrees 45/45 before reduction, checks that every
rational coefficient denominator is a unit at the two split primes,
and tests the reduced gcd at all six residue maps of each prime.

Indeed after these degree and denominator checks the ordinary
Sylvester determinant of the two exact residuals specializes to the
Sylvester determinant of the reduced pair. A coprime reduced pair
therefore makes the characteristic-zero determinant nonzero in
\(\mathbb Q(r)\), which rules out a common root in any real embedding.
This gives a full exact alternative to the original Singular
`replay.sh`, not a conclusion from unverified modular degrees. The
historical Singular and independent stand-alone prime-interpolation
receipts are preserved unchanged. No moving tableau quantity is
specialized.
