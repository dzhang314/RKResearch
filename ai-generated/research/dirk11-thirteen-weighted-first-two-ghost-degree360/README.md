# One necessary degree-360 clock field for actual K2 and K3

**Result.** In the normalized characteristic-zero weighted-first DIRK11/13 chart, if the literal first two rows after fourth proper weight \(b=1\) are \(h\)-only ghosts \(r,s\) and the fifth proper weight \(a\) is later, the actual unscaled fourth clock \(z\) is a root of the irreducible degree-360 polynomial specified here. Its candidate field is **not** the reverse-terminal alias degree-360 field. Thus the actual **K2** chart (exactly two such intervening ghosts) and the actual **K3** chart (exactly three) are separately impossible over \(\mathbb Q\), or any characteristic-zero field with no root of this polynomial. This is a necessary field restriction, not existence in that field, nor an unrestricted rational DIRK11 exclusion. Both generic real charts remain open and unrestricted real DIRK11 stays 13–14.

## 1. Two actual roots of a small literal quadratic

Use the [actual second diagonal theorem](../dirk11-thirteen-weighted-first-second-ghost-zero-diagonal/README.md), whose proof uses only the two consecutive ghost rows, not a third row or the K3 Radau assumptions. Keep the common monic \(P,G,V\) gauges and \(T_4=(X-1)S,\ \delta=IR-I(XR),\ H_c=XJ_4(zX)\). Set \(t=(r-1)/B(r)\), \(Q=10(2p+3)\). Then
$$
L_2(X)=(X-1)B(X)-(1+t)C(X)
$$
has the two different actual roots \(r,s\) and live degree-two leader. Put \(D=p+6,\ H=12L_*,\ \widehat B=HB,\ \widehat C=HQ C,\ b_*=\widehat B(1)\). The cleared genuine quadratic in a donor number \(Y\) is
$$
L^\#(Y)=Q\widehat B(r)(Y-1)\widehat B(Y)
 -(\widehat B(r)+H(r-1))\widehat C(Y)
 =QH^2B(r)L_2(Y).
$$
Its coefficients \(l_0,l_1,l_2\) are all **affine in \(r\)** and \(l_2\) is live at actual points. The two actual roots therefore give \(r+s=-l_1/l_2\) and \(rs=l_0/l_2\).

From the same weighted \(R,XR\) read at the first two physical ghosts \(\Gamma(r)=\Gamma(s)=0\), in both K2 and K3. Use the [symmetric complementary-minor wedge](../dirk11-thirteen-invisible-weighted-first-k3-old-contact/README.md#1-same-coordinate-symmetric-biquadratic-with-no-formal-inverse) of \(H_c,\delta\) in the four-sample algebra, with coefficients \(w_{ij}\) computed after the exact polynomial removal of common \(b_*\). Its formula is polynomial and symmetric in the two evaluation numbers and does not require either to be an ordinary label. The genuine equality at the two calibrated roots yields \(\Psi(r,s)=0\), since \(r\ne s\) and the actual \(\Delta,b_*\) are live. Substitute the sum and product and clear \(l_2^2\). The resulting necessary polynomial in \(r\) has **degree at most two**:
$$
R_2(r)=w_{01}l_2^2-w_{02}l_1l_2+w_{03}(l_1^2-l_0l_2)
 +w_{12}l_0l_2-w_{13}l_0l_1+w_{23}l_0^2=0 .
$$
No third ghost, fifth diagonal, or pure-forward Radau data was used. No variable \(s\)-division is used in the formal projection.

## 2. Complete exact projection and guard occupancy

Take the fixed \((3,2)\) Sylvester resultant of the genuine first ghost \(F^\#=10(2p+3)H^2F\) and \(R_2\), then the full monic \(p\)-cubic and \(a\)-quartic norms. This retains all formal roots, multiplicities and leader losses. The sole variable inverse is the live ordinary quartic leader, with exact powers of \(z,J_4\) separately normalized. Exact reduced degrees are **2100/3084**. Remove only the [known impossible ordinary factors](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#2-a-complete-exact-ordinary-clock-projection). The degree-618 positive primitive physical support is exactly **D30,D60,D168,D360**, with ascending coefficients in **physical.txt**.

D30 and D60 are the same precise \(H=0\) and \(b_*=0\) guard fields as previously. At \(H=0\) on D30 the full old \(p(p+6)\) norm and ordinary \(H_z(1)\) are live, so \(b_*\ne0\) on the guard and the quartic multiplication matrix has rank at most one by the earlier exact factor argument. All \(b_*\)-deflated minor coefficients are zero. At \(b_*=0\) on D60, \(F^\#(1)=0\) and all \(l_i\) at \(r=1\) are zero directly from their cleared formula. Thus \(R_2(1)=0\) on that guard even after the polynomial minor deflation. Both genuine exceptional guard fibres are retained.

The complete dimension-12 residue ranks of the new relative resultant are 10 and 11 at \(103,z+100\) and \(107,z+85\); both monic derivative norms are live. The **exact** ordinary gcd degrees with the respective \(p\)-norm guard are 2 and 1. The [guard-occupancy proof](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#3-the-two-exceptional-fields-are-exactly-occupied-by-forbidden-guards) shows these guard tuples fill the entire exact kernel in each field. This uses neither a local-zero inference for the actual parameters nor any reduction of tableau coefficients.

## 3. An actual second mark rejects D168; D360 remains explicit

In each regular irreducible field, the transposed multiplication cofactors on the quartic for \(a\), conditional cubic for \(p\), and conditional genuine first-ghost cubic for \(r\) have nonzero zeroth cofactors using the first 3,2,2 rows. The filters are the \(p\)-norm of the resultant, the relative resultant, and \(R_2\), respectively. The same [exact cofactor argument](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#4-the-regular-degree-612-field) gives unique exact \(a,p,r\) in each whole clock field for any actual tuple. Then \(s=-l_1/l_2-r\) follows with live \(l_2\), also checked at the chosen good places.

At \(103,z+24\) of D168 the recovered residues are \((a,p,r,s)=(42,44,44,6)\). The actual second marker \(\mathcal H(s)\) from the two-row ingress has nonzero residue **77**, excluding the entire exact D168 field for **both** K2 and K3. This uses only the two literal ghost rows. The independent second \(K(XV)\) read gives a nonzero residue 69 as a cross-check; no third-ghost test is used.

At \(109,z+66\) of D360 the recovered residues are \((96,61,54,16)\). The remaining root of the genuine \(\Gamma\) at this place is 42; it need not be a physical row in K2 and is the actual third intervening ghost only in K3. The prior second mark and K3 affine read both give zero residues here. These are checks of the arithmetic, not claims of exact identities on this field or a realized method. The exact irreducible **two-ghost** D360 has primitive coefficient SHA256 **5e721fa98d5d2dbbc9303e065f8c9ff317a1688ac1b1a7681f5c02def0c06a9b**. Its full projection and the earlier reverse-terminal alias projection have only D30,D60 in their exact gcd, as shown in **terminal-factor-comparison.txt**. In particular the older terminal conclusion does not dispose of the new remaining field.

## Replay

With SymPy and python-flint:

    python3 project.py
    python3 project.py --prime 1009 --sample 2
    python3 check-guards.py physical.txt --factor 30
    python3 check-guards.py physical.txt --factor 60
    python3 check-regular.py physical.txt --factor 168
    python3 check-regular.py physical.txt --factor 360

The exact projection takes tens of seconds and **--output** reproduces the canonical coefficient file. **DIRK11WeightedFirstTwoGhostDegree360.lean** certifies the cleared two-root symmetric identity and the kept fourth guard over commutative rings. The actual ingress, field descent and residue use are the separate characteristic-zero proof above.
