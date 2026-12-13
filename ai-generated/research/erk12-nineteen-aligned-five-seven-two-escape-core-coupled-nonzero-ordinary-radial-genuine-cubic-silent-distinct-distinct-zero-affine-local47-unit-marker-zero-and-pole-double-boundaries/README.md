# Exact zero and pole boundaries for the two new doubles

**Proposition.** Retain the paid real regular zero-affine \(F\) chart at a place over \(47\), with integral \(r\), unit \(t\), a unit filled marker value, and unit primitive fixed-marker remainder. The original oriented double-pair equation gives the following necessary classification when the true reflected doubles either both reduce to zero or have at least one pole. It gives exact depth conditions, symmetric tests, and linear common-kernel signatures where the common matrix has residue rank two. No old-square or old-pivot integrality is assumed. This is not a lift, a closure of any whole class from the stated tests, or a new unrestricted stage bound. Source only.

## 1. Ingress and pole orientations

Put \(D=D_5\). Let \(\rho\) be the actual \(15/16\) reflected match and \(y\) the actual other reflected double. The [literal reverse theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-thirteenth-reverse/README.md) makes them distinct and nonzero in characteristic zero, with
\[
       D(y)=D(\rho) W(y/\rho),\qquad W(s)=6s^5-15s^4+10s^3 .
\]
The [unit-marker reduction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-marker-complement-and-reverse/README.md) gives unit \(D(x)\) at either double **if that clock is integral**: the primitive inverse cubic is an integral unit modulo the fixed quintic, and reflection preserves its fixed-root set. At a pole \(x\), the valuation is \(v(D(x))=5v(x)\) with \(D(x)/x^5\) reducing to \(132\). This uses the exact unit leading coefficient at \(47\), not reduction of the pole itself. For positive \(v(s)\), \(W(s)/s^3\) has residue \(10\); for negative \(v(s)\), \(W(s)/s^5\) has residue \(6\).

* If only \(\rho\) is a pole, comparison gives \(v(y)= -2v(\rho)/3>0\). The true product \(\rho^2 y^3\) is a unit, with residue \(-1/1320\), because \(D(y)\) reduces to \(-1\).
* If only \(y\) is a pole, comparison gives \(v(\rho)=0\). Dividing by the true \(y^5\) gives the necessary residue equation \(\bar D(\bar\rho)=22\bar\rho^5\); this does not make \(y\) integral.
* If both are poles, let \(s=y/\rho\). Positive \(v(s)\) would compare \(5v(s)\) and \(3v(s)\). Negative \(v(s)\) would give respectively \(1\) and \(6\) for the reductions after dividing the two sides of \(D(y)/D(\rho)=W(s)\) by \(s^5\). Thus their pole depths are equal. In that case \(W(\bar s)=\bar s^5\), so \(\bar s=1\) or \(2\).

In the last case use the true reciprocals \(u=1/\rho,\ v=1/y\) and \(J(U)=U^5D(1/U)\). They have the same positive valuation and are distinct in characteristic zero. The [reciprocal divided identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate/README.md) is
\[
                  u^2 J[v,u]=5(2v-u)J(u).
\]
Here \(J[v,u]\) is the polynomial divided difference, with residue \(-330\). If \(\bar s=1\), then \(2v-u\) has valuation \(v(u)\), incompatible with the exact identity whose left side has valuation \(2v(u)\). Thus \(\bar s=2\), and both \(u,v\) lie in \(u\mathcal O\). The identity pays
\[
      \frac{2v-u}{u^2}=\frac{J[v,u]}{5J(u)}
                      \equiv-\tfrac12\pmod{u\mathcal O},
        \qquad v=u/2-u^2/4+O(u^3).
\]
Here and below an \(O(g)\) denotes membership in the exact ideal \(g\mathcal O\) of the common valuation ring. With the symmetric reciprocals \(S_\infty=u+v,\ P_\infty=uv\), the paid next coefficient gives
\[
  v(S_\infty)=v(u),\qquad
  v(P_\infty-2S_\infty^2/9)=3v(u),\qquad
  \overline{\frac{P_\infty-2S_\infty^2/9}{S_\infty^3}}=-2/81 .
\]
Indeed the \(u^3\)-coefficient of the numerator is \(-1/12\) and \(\overline{S_\infty/u}=3/2\). This test uses only the reciprocal unordered double quadratic.

## 2. Both reflected residues zero

Now suppose \(v(\rho),v(y)>0\). The units \(D(\rho),D(y)\) force \(s=y/\rho\) to be a unit, so the two positive clock depths are equal, say \(e\). The reduction satisfies \(W(\bar s)=1\), and
\[
              W(s)-1=(s-1)^3(6s^2+3s+1).
\]
Thus \(\bar s=1,6,17\) at \(47\). In the non-one cases let \(s_0\) be the exact simple lift of that root of \(W-1\) in a common henselian valued field. The polynomial divided difference at the **true** pair gives
\[
          \frac{W(s)-1}{\rho}
                  =\frac{(s-1)D[y,\rho]}{D(\rho)}
                    \ \equiv\ -20(\bar s_0-1)\pmod{\mathfrak m}.
\]
The unit derivative \(W'(s_0)\) pays \(v(s-s_0)=e\) and the corresponding first coefficient
\[
             \overline{(s-s_0)/\rho}
                         = -20(\bar s_0-1)/\overline{W'(s_0)} .
\]
Equivalently, with \(S_0=\rho+y,\ P_0=\rho y,\ \gamma_0=s_0/(1+s_0)^2\) only in this paragraph,
\[
       v(P_0-\gamma_0 S_0^2)=3e,\qquad
       \overline{\frac{P_0-\gamma_0 S_0^2}{S_0^3}}
             =\frac{2}{3\bar s_0^{\,2}(1+\bar s_0)^4}.
\]
For this formula take the divided difference of \(s/(1+s)^2\), whose derivative at \(\bar s_0\) is \((1-\bar s_0)/(1+\bar s_0)^3\), and use the preceding slope. These denominators are units for both \(6,17\). No equality \(s=s_0\) or exact reality of the auxiliary lift is used.

If \(\bar s=1\), the actual \(s-1\ne0\). Divide the same exact equation to get
\[
                 \overline{(s-1)^2/\rho}=-2,\qquad 2v(s-1)=e,
\]
using \(D[y,\rho]\equiv20\), \(D(\rho)\equiv-1\) and \(10+15(s-1)+6(s-1)^2\equiv10\). Put \(m=(\rho+y)/2,\ h=(y-\rho)/2,\ z=h^2\). Since \(m/\rho\) is a unit with residue one, this gives \(v(z)=3v(m)=3e\) and \(\overline{z/m^3}=-1/2\). For the next symmetric test set \(b=h/m\), actual nonzero of valuation \(e/2\). The exact finite central divided difference \(A=D'(m)+zD'''(m)/6+z^2D^{(5)}(m)/120\) satisfies
\[
 \frac{A}{z/m^3}
   =\frac{4D(m-h)}{(1-b)^3}
       \left(10+\frac{30b}{1-b}+\frac{24b^2}{(1-b)^2}\right).
\]
Here \(m\) is nonzero even though it is not a unit; \(m\in b^2\mathcal O\). Thus \(A\equiv20\), \(D(m-h)\equiv-1\) modulo \(b^2\mathcal O\), and clearing the unit \(1-b\) in the last formula gives
\[
            z/m^3\equiv-\tfrac12+3b\pmod{b^2\mathcal O},
        \qquad
            2v(z+m^3/2)=7v(m).
\]
This is a strictly deeper unordered necessary test than the ratio root \(1\).

For completeness if both clocks are integral and exactly one has zero residue, the original undivided equation rules this out immediately: at \(\bar\rho=0,\bar y\ne0\) the nonzero side is \(-6\bar y^5\), while at \(\bar y=0,\bar\rho\ne0\) it is \(-\bar\rho^5\). The nonzero same-residue and distinct nonzero integral charts are not changed here.

## 3. Direct common-matrix ingress for these edge shapes

In physical \(Z\), the exact inverse cubic has the filled factor \(Z-2t\). Divide by this **true** monic factor. In the unit-marker chart its quadratic quotient is primitive integral, and reducing it counts the two actual new doubles: every pole contributes a unit times the constant polynomial, since \(1-Z/x\) is a primitive scaled factor at a pole \(x\). All finite factors use the true finite reduction. The reflection from double residue to this forward coordinate is \(Z=1-\text{reflected clock}\).

If the common \(M\) has rank two after reduction, the [paid unit kernel transfer](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate/README.md) gives the coefficients of that quadratic quotient, up to a nonzero scalar, as its reduced kernel in \(1,Z,Z^2\). Thus the two-pole kernel is \(1\), the only-\(\rho\)-pole kernel is \(Z-1\), and the both-zero kernel is \((Z-1)^2\). In the two-pole case the recovered \(\bar L\) in the [adjugate chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-capsule-adjugate-support/README.md) must be a nonzero constant (multiplying the kernel \(1\) projects to zero). In the only-\(y\)-pole case the kernel is linear \(q_0+q_1Z\) with \(q_1\ne0\), and the necessary equation from §1 is the homogeneous polynomial
\[
        q_1^5D((q_0+q_1)/q_1)-22(q_0+q_1)^5=0 .
\]
These signatures use no Cramer coefficient reconstruction, and a rank-zero reduction is not said to recover the kernel. Coincident actual roots are never assumed. Any candidate passing a signature or valuation test still has all other original lifting and physical equations to satisfy.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
