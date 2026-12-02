# The actual eighth primitive excludes the repeated-bank pure ninth failure

**Result.** In the original real strict width-nineteen ordinary ERK12
nonneutral escaping \((r,q)=(4,3)\) setting of the
[repeated-sixth/seventh prefix reduction](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-repeat-pure-e9/README.md),
assume the later fixed \(a\)-fibre is nonbinary, \(c_4=c_5=a\), and
\(c_6=c_7\). The earlier \(e\)-failure cannot be physical 9 with zero
actual \(F_6\)-read. The proof uses only §§1–2 of the prefix reduction,
not its harmonic branch elimination or its local fit for \(V_5\).

Indeed let \(S=x_6=x_7,\ Z=x_8,\ E=e/t,\ A_0=A/t\) with \(t=a/2\),
and use its actual \(W,V,\mathfrak D,g,P_n,M_2,D,N,R\). The prefix proof
earns \(Z=N(S)/D(S)\), \(D(S)\ne0\), \(D(S)^2-N(S)R(S)=0\),
\(V_8=P_n(Z)\), and
\[
 \lambda_8 B_S(Z)=D(S),\qquad
 B_S(X)=X(X-1)(X-2)(X-S),\qquad \lambda_8=(A_0)_{98}.
\]
All \(\mathfrak D\) entries through 7 are zero, and actual stage 8 is
nondirty. The exact grade-six \(A_0^2g\) primitive at pure ninth gives
\(\lambda_8\mathfrak D_8=(5/4)M_2(E)\) with
\(M_2(E)=\int_0^E(E-X)X^2(X-2)^2\,dX\). The definition of the corrected
input on this nondirty row therefore gives the necessary read
\[
 W_8=W_0(Z)+W_1(Z)P_n(Z)+\frac{5M_2(E)B_S(Z)}{4D(S)}.              \tag{1}
\]

There is also a **different physical primitive**, from actual row 8.
The quartic \(B_S\) vanishes at every nondirty donor before it,
namely at literal origin, old 3 at 1, old 4/5 at 2, and old 6/7 at
\(S\). This is not an assertion about raw 2 or its tap in row 8.
Use the four original compensated rows
\[
 \begin{gathered}
 M_1=(Z^2-V_8)/2,\quad M_2^{\rm row}=(Z^3-V_8)/3,\quad
 M_3=(Z^4+(Z-2)V_8)/4,\\
 M_4=(Z^5-W_8+(Z^2+Z-3)V_8)/5 .
 \end{gathered}
\]
They subtract the actual dirty contribution \((x_2^{j-1}/2)V_8\)
to \(A_0x^j\), not the entire row-8 tap. The compensated evaluation
of \(B_S\) is identically zero, so
\[
 M_4-(S+3)M_3+(3S+2)M_2^{\rm row}-2SM_1=0.
\]
Substitution and \(V_8=P_n(Z)\) give
\[
 W_8=5\int_0^Z B_S(X)\,dX+
    \left[Z^2+Z-\frac{19}{3}-\frac54(S+3)(Z-2)\right] P_n(Z).       \tag{2}
\]
In particular this uses a true quartic model and its true grade-five
primitive at row 8. It is not another expression of the same ninth
constant/pure condition.

In the characteristic-zero quadratic algebra with defining polynomial
\(D(S)^2-N(S)R(S)\), use \(Z=N/D\) and compare (1) and (2).
The replay checks the original leader is nonzero, the determinant of
multiplication by \(D\) is nonzero, and the determinant of multiplication
by the difference of (1) and (2) is nonzero. Thus that difference
cannot vanish at any root of the genuine quadratic, a contradiction.

## Exact replay

Run `node replay.js` here. For each of the split primes 787 and
1373 the five simple roots of the original \(D_5\) split, giving all
twenty ordered orientations. The leader \(132\), the common rational
denominators, \(P(t)\) and \(P_n(0)\) are units. After embedding the
characteristic-zero splitting field into the \(p\)-adic field using
Hensel lifts, each actual orientation is covered by one of the
replayed orientations. In each specialization the quadratic is made
monic using its original unit leader; the algebra is free of rank two
and the multiplication determinants specialize literally. A nonzero
determinant there proves nonzero before reduction, hence a unit in the
characteristic-zero quadratic algebra. This method tests every root
image and does not reduce any free real receiver, tap or stage clock.
It also does not require the quadratic itself to split or be
irreducible modulo the chosen prime. The products in order
(leader, \(D\) determinant, gate determinant) are
\[
                (95,173,632)\pmod{787},\qquad
                (483,752,162)\pmod{1373}.
\]
No native Lean or unrestricted width-nineteen exclusion is claimed.
In particular a nonpure ninth \(e\)-failure, distinct physical 6/7,
and a later \(e\)-failure remain outside this leaf.
