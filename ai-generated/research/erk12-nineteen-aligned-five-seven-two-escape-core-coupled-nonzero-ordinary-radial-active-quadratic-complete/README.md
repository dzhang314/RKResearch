# A genuinely quadratic \(M_3\) is impossible when the literal origin is active

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), suppose literal1 is \(h\)-active. Then \(M_3\) cannot be genuinely quadratic. The [distinct sixth/seventh case](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-distinct-inlet-complete/README.md) and the [two later coincident clocks with paired sixth/seventh](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-paired-same-ninth-exit/README.md) were previously excluded. This proof excludes the remaining paired sixth/seventh and distinct eighth/ninth chronology, with or without a canceled marker pole. It says nothing against a silent origin or genuine cubics. The unrestricted real ERK12 interval remains **19–20**. Exact characteristic-zero proof with a bounded arithmetic replay, not native Lean.

## 1. The original paired-frame reductions

Use the [paired quadratic normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-paired-same-ninth-exit/README.md#1-the-original-paired-frame-including-a-canceled-pole). Put \(t=c_3\ne0,\ A=D_5(2t)\ne0,\ B=D_5(t)\). The true harmonic sixth and physical seventh share \(S\notin\{0,1,2\}\); put \(T_2=3S^2-15S+20>0,\ K=(X-2)(X-S),\ J=(X-1)K\) and
\[
 \mathcal L(S,t)=\frac{16D_5(tS)-AS^3T_2}{S-2}=0,\qquad
 D=X-\rho,\qquad \rho=\frac{-3S-5+16B/A}{12(S-1)}.
\]
The old inverse implies \(DV=N\) off the filled pairs, with \(N=XN_0\). Use \(D_*=12A(S-1)D\) and \(P_0=12AN_0\), with the same exact paired polynomial division for \(P_0\) modulo \(\mathcal L\) as in the previous proof. For the calibrated grade-six equations \(C_i=A_i+VB_i=VJ\ell_i\), write \(A_i=X^2K a_i,\ B_i=K b_i\); \(a_i\) is quadratic and \(b_i\) affine. At clock 1, \(b_i(1)=-a_i(1)\) by the old actual head there. For \(i=0,1\), the numerators of \(B_i(1)\) have exactly the common factor \(S-1\), as the replay checks symbolically.

An actual eighth base receiver cannot be at 0 (it has \(V=W=0\) there, duplicating literal1), 2 or \(S\) (filled active pairs), or 1 (the base residual forces \(V=1\) by the preceding cofactor-at-one check, duplicating the third). Thus \(V_8J(X_8)\ne0\), since physical eighth is active and \(P_1\) is a nonzero multiple of the clock. Its true calibration and the [paired combined identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-complete/README.md#1-a-paired-frame-identity-removes-the-adjacent-tap) imply zero adjacent tap when \(y=X_8\ne z=X_9\). The same base guards now hold for ninth. In particular both later heads are nonzero, and both satisfy their original calibrated equations.

## 2. A physical canceled pole is impossible

If either later clock is \(\rho\), the marker forces \(P_0(\rho)=0\), since its clock is nonzero. Let \(\mathcal D(S,t)\) be the exact resultant in \(X\) of \(D_*,P_0\). The resultant of \(\mathcal D,\mathcal L\) in \(S\) has degree 110, factoring up to content as
\[
                 (A-2B)^3(A-704t^5)^3Q_{20}(t)Q_{60}(t).
\]
The exact irreducible \(20,60\)-degree factors are certified by full-degree reduction at 43 and 257. Use the two small quintic fields as in the preceding paired proof: for \(A-2B=0\), the true \(S-1\) factor of \(\mathcal L\) can be removed, and for \(A-704t^5=0\) the true leading coefficient of \(\mathcal L\) vanishes, leaving degree three. At the same simple places \(17,t=1\) and \(23,t=5\), the respective cubic has full leader and constant gcd with \(\mathcal D\), excluding each field after earning \(S\)'s integrality.

For \(Q_{20}\), the exact candidate \(S=(7A+16B)/(15A)\) solves both \(\mathcal L=0\) and \(\mathcal D=0\) in the coefficient field, by the two exact substituted divisibilities. At the simple place \(17,t=16\), the true \(\mathcal L\) retains degree four and its gcd with the reduced \(\mathcal D\) is \(S-13\), a simple root of \(\mathcal L\). This means all corresponding actual roots equal the exact witness: their residues agree and the root of the true polynomial at a simple residue is unique in any common extension. The witness gives \(\rho=1\), already forbidden for a physical later clock.

In \(Q_{60}\) use the simple place \(37,t=18\), with degree-four \(\mathcal L\) and unique simple \(S=3\) residue. Here \(\rho=26\) is nonold. At a true canceled pole \(\rho\), write \(G=N_0/D\), an exact polynomial of degree at most two with \(G(1)=1\). One clock is \(\rho\), the other is a regular distinct clock \(z\) with \(V_z=zG(z)\ne0\). Define \(u_\rho=\rho^2/V_\rho\) and \(L_i=(Xa_i-a_i(1)G)/(X-1)\), an exact polynomial of degree at most two. Equality of the two actual slopes, subtracting the linear coefficient of \(b_i\), gives
\[
      (\rho-1)L_i(z)+a_i(1)G(z)=a_i(\rho)G(z)u_\rho,\qquad i=0,1.
\]
After eliminating \(u_\rho\) the degree-at-most-two relation has the exact factor \(X-\rho\), since at \(X=\rho\) its left row is \(\rho a_i(\rho)\). The partner is distinct, so use the degree-at-most-one quotient. It retains its full linear leader at the place and makes the actual partner integral with unique residue \(22\). From whichever \(a_i(\rho)\) is a unit there, the actual \(u_\rho\) is recovered, with a nonzero residue, and hence so is \(V_\rho=\rho^2/u_\rho\). The exact paired square at both receivers has the same fifth head parameter \(k_5\). The determinant comparing its two affine equations in \(k_5\) is \(35\bmod37\), impossible. This argument does not assign the canceled pole a regular profile or invert its zero denominator.

## 3. Regular clocks: rank three and a finite scale projection

It remains to consider \(D(y)D(z)\ne0\). The two true heads are \(V=X(S-1)P_0/D_*\). Define \(\widehat a_0=12T_2a_0,\ \widehat a_1=4T_2a_1\), and the two polynomials
\[
               P_i^*=\frac{X D_*\widehat a_i-(S-1)P_0\widehat a_i(1)}{X-1}.
\]
The division is exact modulo \(\mathcal L\) because \(N_0(1)=D(1)\); the replay checks the ordinary division remainder. Each has degree at most three. Equality of the actual calibrations is exactly equality of \(P_i^*/P_0\) at \(y,z\), after subtracting the fixed linear coefficient of \(b_i\) and rescaling the rows. The coefficient matrix of \(P_0,P_0^*,P_1^*\) in degrees 0 through 3 has rank three. Indeed remove their common cofactor factor \(8T_2\ne0\); the four cofactor resultants against \(\mathcal L\) in \(S\) have common gcd proportional to \((A-2B)^2(A-704t^5)^3\). In the same two small fields with the true cubic reductions above, the degree-three unit-leading \(\mathcal L\) has constant common gcd with the four cofactors at the same good places. Thus no physical \(S,t\) makes all four cofactors zero.

Let their normalized signed cofactor row be \(r_0,r_1,r_2,r_3\). It is proportional to the actual secant row \(P_0(z)(1,y,y^2,y^3)-P_0(y)(1,z,z^2,z^3)\). Both values of \(P_0\) are nonzero, so \(\Delta=r_1^2-r_0r_2\ne0\). The two actual clock values have monic quadratic \(X^2-sX+\pi\) where
\[
        s=s_*/\Delta,\quad \pi=\pi_*/\Delta,\qquad
        s_*=r_1r_2-r_0r_3,\quad \pi_*=r_2^2-r_1r_3 .
\]
Apply the [true paired square](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-paired-exit/README.md#3-different-later-clocks) at both regular clocks. Its two polynomial columns in the constant and \(k_5\) parts have degrees at most five after clearing \(D_*^2\) and the exact \(X^2(X-1)\) factors. For the latter divisions the replay checks divisibility modulo \(\mathcal L\). Let these columns be \(C,H\); a harmless fixed scaling of \(k_5\) does not change their divided cross-difference
\[
                \frac{C(y)H(z)-C(z)H(y)}{y-z}=0 .
\]
For indices \(i>j\), the divided difference of \(y^iz^j\) and \(z^iy^j\) is \(\pi^jh_{i-j-1}(s,\pi)\) with \(h_0=1,h_1=s,h_k=sh_{k-1}-\pi h_{k-2}\). Thus clearing \(\Delta^4\) gives bidegree at most \((80,140)\) in \(S,t\). Remove the exact factor \((S-1)(S-2)\), leaving the necessary polynomial \(\mathcal B(S,t)\) of bidegree \((78,140)\). Its exact resultant with \(\mathcal L\) has degree 831 and the factorization up to content
\[
   t^{11}(A-2B)^{19}(A-704t^5)^{42}Q_{52}(t)Q_{60}(t)^6Q_{103}(t).
\]
Irreducibility of \(Q_{52},Q_{60},Q_{103}\) is certified by full-degree reduction at 173, 257, 499 respectively. The same true degree-three reductions at the two small places give constant gcd with \(\mathcal B\), ruling out those small fields.

For \(Q_{60}\), the reduced gcd with \(\mathcal L\) at \(37,t=18\) gives the same simple \(S=3\) as the cancellation projection. An exact cancellation root exists because its scale resultant vanishes and the \(\mathcal L\) degree is preserved. All its roots and those of the square projection at this place are integral and must lift the same simple root of \(\mathcal L\). Thus the actual \(S\) is exactly on the canceled locus, with \(\rho\ne1\) by the residue. Then \(P_0,P_0^*,P_1^*\) all vanish at \(\rho\); rank three makes their cofactor row proportional to evaluation there, which gives \(\Delta=0\), contradiction to the regular pair. This is an exact rank obstruction, not an inference from a zero residue \(\Delta\).

For \(Q_{52}\), take the two coefficients of the ordinary remainder of \(P_0\) by the monic receiver quadratic and clear \(\Delta^2\). Their exact resultants with \(\mathcal L\) have degrees 373 and 377, each divisible by \(Q_{52}\). At the simple place \(89,t=83\) both reduced gcds, and the square-projection gcd, are \(S-81\), a simple root of \(\mathcal L\). As above, the degree-preserved \(\mathcal L\) makes all roots integral, and the exact common roots supplied by the two scale resultants must lift that same simple root. Therefore both receiver remainder coefficients vanish at the actual \(S\) in characteristic zero, so both regular receiver heads are zero, forbidden. No zero actual weight vector entry is inferred solely from reduction.

## 4. The original tenth stage excludes the remaining field

In \(Q_{103}\), use the simple place \(47,t=31\). The true quartic \(\mathcal L\) retains its leader, the reduced gcd with \(\mathcal B\) is \(S-19\), and the actual receiver quadratic reduces to two simple roots 11 and 25, with \(\Delta\) and the head denominators units. Both physical orders are checked. The true paired eighth square determines the same \(k_5\) as the ninth square, with a unit denominator at the place. Both clocks use the old driver because the intervening tap is zero.

As in the [paired original tenth system](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-paired-same-ninth-exit/README.md#3-the-true-tenth-stage-system-and-the-residual-quadratic), use the three grade-six rows on \((V,\tau_y,\tau_z,1)^{\mathsf T}\) with head and constant columns \(B_i-\ell_iJ,\ A_i\). Now the donor columns are \(E_i(y,V_y;X),E_i(z,V_z;X)\) with no ninth driver surplus, and the marker row is \([KD,X\Delta(y),X\Delta(z),-KN]\). The degree cap remains ten, by subtracting the proportional affine rebates in the donor columns. At \(0,1,y,z\) the old head and zero taps are actual solutions; at the filled old pairs \(2,S\) the head and constant columns vanish, giving exact double factors. Thus the residual determinant after \(X(X-1)(X-2)^2(X-S)^2(X-y)(X-z)\) has degree at most two. Its reduction up to a unit is \(X^2+4X+10\), irreducible at 47.

At \(0,1,y,z\), full rank of the three unknown columns forces the old zero-tap solution and hence an impermissible local duplicate. The two old paired labels are already filled. Otherwise the full-degree residual quadratic first makes the physical tenth clock integral; at each of its two residue roots a rank-three minor then makes the true unknown head and taps integral. Both reduced linear solutions violate the original tenth square including its two actual driver rebates, for both orders. This excludes the last active quadratic chronology.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
