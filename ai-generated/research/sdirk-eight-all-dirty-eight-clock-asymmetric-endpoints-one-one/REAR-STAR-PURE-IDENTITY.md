# Centered rear star: no identically zero pure squared-gap equation at full rank

**Result (2026-11-28).** In the characteristic-zero all-dirty eight-clock strict ten-stage SDIRK order-eight chart with D/S endpoint multiplicities, one doubled label in each actual end triple, different visible doubled labels, a true front arithmetic triple and genuine rear star, suppose the centered pure fit is nonsingular, \(\Delta\ne0\). The nonlinear equation in \(s=(d-(h-1))^2\) from the three paid rear quartic rows cannot be the zero polynomial in \(s\). This covers both constant and affine \(F\) and both physical orders of the star pair. It removes only the pure-identity branch, not degree one or two.

With notation in the [centered rank proof](REAR-STAR-CENTERED-RANK.md), write
\[
 P(s)=r(s)\Delta C_2(s)-C_0(s)C_1(s),\qquad r(s)=1-s/2,
\]
with each adjugate numerator \(C_i=C_{i0}+s C_{i1}\). The true unknown \(s\) avoids \(0,1,2\). If \(P\) vanishes identically as a polynomial, we may nevertheless evaluate that identity at \(s=2\); this is **not** a specialization of a physical tableau to the excluded \(r=0\) case. It yields \(C_0(2)C_1(2)=0\), hence at least one of \(C_{00}+2C_{01}=0\) and \(C_{10}+2C_{11}=0\) over a field. Both possibilities are retained. Since actual \(\lambda,J\) are nonzero, the first corresponds to \(C_0\) being a nonzero scalar multiple of \(r\) and \(\lambda\) constant as a formal function of \(s\); analogously the second makes \(J\) constant. The proof does not divide by either scalar.

In each branch combine that necessary specialized polynomial with the three exact coefficient equations \(P_0=P_1=P_2=0\), guarding \(\Delta\ne0\). The replay removes only the supported true guards and projects \(u\). The resulting \(h\) supports have degrees 11 and 72, respectively:

| Branch | Irreducible \(h\)-degrees with multiplicity | Exact terminal checks |
|---|---|---|
| \(C_0(2)=0\) | \(3,1^8\) | Cubic stable two-tier place \((p,\bar h,\bar u)=(19,7,13)\); linear factor exact true guards |
| \(C_1(2)=0\) | \(7,24,12^2,4^3,1^5\) | Degree 7 place \((13,4,8)\), degree 24 place \((11,7,2)\); remaining factors exact true guards in their coefficient fields |

At each place retained nominal \(u\)-degree makes \(u\) integral and a linear joint \(u\)-gcd gives the unique residue displayed. The original \(d\)-polynomials have a retained full nominal degree and joint residue gcd one. This excludes roots in every algebraic residue extension, not just the prime field. The exact guard alternatives use the coefficient-field checks from the other centered packets; no finite congruence of a true guard is treated as an exact guard zero.

Use Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python rear_star_pure_rank.py

Optional `RK_MP_LIB` is the same bounded exact CRT backend. The verified native scalar interpolation is in the centered rank packet; the high-degree field checks here are exact arithmetic rather than kernel proofs.
