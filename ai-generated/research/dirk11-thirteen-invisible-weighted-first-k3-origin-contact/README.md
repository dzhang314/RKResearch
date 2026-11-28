# No intervening ghost can reuse the original origin clock in K3

**Result and scope.** In the normalized characteristic-zero weighted-first DIRK11/13 chart with **exactly three** reverse \(h\)-only ghosts between fourth proper number \(b=1\) and fifth proper number \(a\), the true hull satisfies \(\Gamma(o)\ne0\) at the original forward origin number \(o=1/z\) in the reverse scaled coordinate \(X=(1-c)/z\). Thus neither later ghost can reuse that number. This is not the reverse terminal \(X=0\). Generic K3, other chronologies, and unrestricted DIRK11 remain open. The real stage interval remains 13–14.

## 1. The literal origin tap and the ordinary cardinal products

Use the [actual exactly-three ingress and forward Radau cut](../dirk11-thirteen-invisible-weighted-first-three-before-fifth/README.md#1-literal-clean-row-c5-cap-and-the-three-ghost-radau-cut). The actual first proper pure forward row \(a\) has clock \(c_a=1-za\ne0\), diagonal zero, and zero tap from the sole cubic-dirty row. Its two preceding \(h\)-ghost clocks are \(xc_a,yc_a\), with \(x+y=6/5,\ xy=3/10\). Apply its paid degree-two row to the normalized cardinal \((Y-x)(Y-y)/(xy)\), \(Y=c/c_a\). Its values at the three possible donors are \(1,0,0\), and its primitive at 1 is \(1/9\). Thus the actual origin tap is \(A_{a,O}=c_a/9\), or
$$
N_{O,a}=(o-a)/9.
$$
The endpoint here is the literal first forward row, not a row with a merely coincident number.

Write \(R=XS,\ T_4=(X-1)S,\ \delta=IR-I(XR),\ H_c=XJ_4(zX)\), and \(Q_5=(X-a)T_4\) for the proper ordinary hull. Set \(D_6=(X-o)Q_5\), the hull of the six pure numbers other than reverse terminal 0. The pure barycentric vector satisfies \(L_O D_6'(o)=L_a D_6'(a)\), and \(L_a=w_aH_c(a)\) at the proper fifth row. Ordinary quadrature is exact on degree-six cardinals, with scaled integral \(z I(\cdot)(o)\). The cardinal denominators give
$$
w_a D_6'(a)=\frac{z}{a}I(X(X-o)T_4)(o),\qquad
w_O D_6'(o)=z^2 I(XQ_5)(o).
$$
These are weight products; no division by the physical origin weight is used.

Since \(\delta'=-XT_4\) and \(\delta(0)=0\), write \(U=I\delta(o)\). Integration by parts gives
$$
I(X(X-o)T_4)(o)=U,\qquad I(XQ_5)(o)=U-(o-a)\delta(o).
$$
In particular \(U\ne0\) from the live proper weight \(w_a\) and the distinct ordinary clock derivatives. Also \(w_a(a-1)R(a)=zU/(a-o)\) and \(L_OD_6'(o)=zJ_4(za)U\). The actual origin diagonal is zero because it is the literal first forward row at forward clock zero.

## 2. An independent true origin calibration

Suppose \(\Gamma(o)=0\). In the genuine weighted difference \(NW((X-1)R)+W(\delta)=\Gamma(X)G+\varepsilon L\), the source at the origin can have taps only from proper \(a\) and itself, with origin diagonal zero. Thus its actual row reads \(N_{O,a}w_a(a-1)R(a)+w_O\delta(o)=\varepsilon L_O\). Multiply by \(D_6'(o)=Q_5(o)\), substitute the cardinal products, and cancel the live \(z\):
$$
\varepsilon J_4(za)U=-UQ_5(o)/9+z\,\delta(o)[U-(o-a)\delta(o)].
$$
This uses the actual \(1/9\) tap, not a guessed endpoint value of \(G_O\). The factor \(J_4(za)\) is live by the ordinary pencil and \(J_4,J_5\) coprimality.

For an inverse-free circuit put \(d_o=z^6\delta(o),\ u_o=z^7U,\ q_o=z^5Q_5(o)\), writing them by their coefficients, e.g. \(u_o=\sum_{i=0}^6[\delta]_i z^{6-i}/(i+1)\). Then
$$
A_o=9z^5J_4(za)u_o,\qquad E_o=-u_o q_o+9d_o[u_o-(1-za)d_o]
$$
satisfy \(\varepsilon A_o=E_o\) with \(A_o\ne0\). The [common weighted-first gauge and fit](../dirk11-thirteen-invisible-weighted-first-three-before-fifth/README.md#4-explicit-inverse-free-arithmetic-circuit-and-norm) use \(P_\gamma=P+\kappa S\) and \(W_\gamma=(p+6)b_*P_\gamma\). If \(M_\gamma\) is multiplication by \(W_\gamma\) modulo \(T_4\), define
$$
\Phi_o=\operatorname{adj}(M_\gamma)(A_o\delta-E_oH_c)\pmod{T_4}.
$$
The degree-at-most-three representative is a live multiple of \(\Gamma\) at every actual contact, by \(\Gamma P_\gamma=\delta-\varepsilon H_c\) and the live four sample ratios. Thus \(\Phi_o(o)=\Phi_o(r)=0\) for the actual first intervening ghost \(r\). No formal inverse of \(M_\gamma\) is needed.

## 3. Rank-12 projection and exact guard occupancy

Take the full monic \(p\)-cubic and \(a\)-quartic norms of \(R_o=z^3\Phi_o(o)=\sum_{i=0}^3[\Phi_o]_i z^{3-i}\), without adjoining \(r\). The exact reduced numerator and denominator degrees are **492/636**. The ordinary quartic leader is the only variable formal denominator. Remove only the [proved impossible ordinary factors](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#2-a-complete-exact-ordinary-clock-projection). The positive primitive degree-186 physical support is exactly **D30,D60,D96**; its ascending integer coefficients are in **physical.txt**. The projection is exact over \(\mathbb Q(z)\), not a modular projection.

D30 and D60 are the same primitive factors as in the fifth-alias proof. Use the [exact guard-support argument](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#3-the-two-exceptional-fields-are-exactly-occupied-by-forbidden-guards) with the **new** relative element \(R_o\). At \(H=0\) on D30 and \(b_*=0\) on D60, the corresponding cubic divisor of \(W_\gamma\) makes the four-sample adjugate zero, so these guard coordinates annihilate \(R_o\). The exact characteristic-zero ordinary gcd degrees are 2 and 1, respectively; the complete dimension-12 residue ranks of \(R_o\) are 10 and 11 at \(103,z+100\) and \(107,z+85\). The two derivative norms are live and \(p(p+6)\) is a unit on D30. Thus the exact guard coordinates exhaust the exact kernels, not just their residue analogues. No live fibre was silently discarded.

## 4. The independent first ghost rejects D96

The good place of the exact degree-96 field is \(103,m(z)=z^2+47z+10\). On the full quartic for \(a\), the conditional \(p\)-norm of \(R_o\) gives a nonzero zeroth cofactor in the first three transposed multiplication rows. The same holds in the first two conditional \(p\)-rows. The [cofactor descent](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#4-the-regular-degree-612-field) recovers the actual \(a,p\) in the whole exact field, not just residue branches. Their residues are \(45z+78,\ 68z+44\); the actual origin and four-sample guard operands are verified live.

The first ghost \(r\) cannot be \(o\) by the [first-ghost contact exclusion](../dirk11-thirteen-invisible-weighted-first-fixed-contacts/README.md). Thus \(\Phi_o(X)/(X-o)\) must vanish at \(r\). Its full multiplication determinant in the monic first-ghost cubic of the resulting exact field has residue **\(14z+47\ne0\)** modulo \(m\) over 103. The known factor is removed by exact synthetic division with its top cap intact. A nonzero residue proves the exact determinant nonzero, contradicting any actual first-ghost evaluation. No reduction of tableau coefficients is assumed.

## Replay

With SymPy and python-flint:

    python3 project.py
    python3 check-guards.py physical.txt --factor 30
    python3 check-guards.py physical.txt --factor 60
    python3 check-regular.py physical.txt

The exact projection takes seconds and can rebuild the coefficient file with **--output**. **DIRK11WeightedFirstK3OriginContact.lean** certifies the actual anchored origin weight once the Radau numbers are paid, and the denominator-free origin row calibration over commutative rings. The field and chronology proof is separate.
