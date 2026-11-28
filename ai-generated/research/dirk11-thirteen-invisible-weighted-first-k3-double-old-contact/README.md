# The two later K3 ghosts cannot both reuse old proper clocks

**Result and scope.** In the normalized characteristic-zero weighted-first DIRK11/13 chart with exactly three \(h\)-only ghosts between fourth and fifth proper reverse weights, the two later intervening ghosts cannot both take numbers from the three earlier proper ordinary weights. The first ghost was already proved foreign. This rules out **double old proper-clock reuse**, not single old reuse or generic K3. It does not change the unrestricted real DIRK11 interval 13–14.

## 1. A driver-free condition on the two actual contacted clocks

Use the [actual K3 ingress and three-root hull](../dirk11-thirteen-invisible-weighted-first-three-before-fifth/README.md). The three old ordinary proper numbers are distinct roots of \(S\), and the actual intervening ghost numbers \(r,s,\tau\) are distinct. In this chart the genuine hull is the cubic \(\Gamma\). Suppose the literal second and third ghosts have old proper numbers \(x,y\) in either order. The first ghost \(r\) is distinct from all three old numbers. Let \(\xi\) be the omitted third old proper number, so
$$
S=(X-x)(X-y)(X-\xi).
$$
Use \(T_4=(X-1)S,\ R=XS,\ \delta=IR-I(XR),\ H_c=XJ_4(zX)\). The four actual sample congruence is
$$
\Gamma P_\gamma=\delta-\varepsilon H_c\pmod{T_4}.
$$
At the two contacted pure numbers \(x,y\) it gives \(\delta(x)=\varepsilon H_c(x)\), \(\delta(y)=\varepsilon H_c(y)\). Both \(H_c\) values are live by the ordinary pencil and Jacobi coprimality; no order or sign of these numbers is assumed.

Reduce \(H_c,\delta\) modulo \(S\) to quadratic columns \(h,d\), and define \(w_{ij}=h_i d_j-d_i h_j\) for \(0\le i<j\le2\). Their wedge at \(x,y\), divided by the actual live \(y-x\), is
$$
w_{01}+(x+y)w_{02}+xy\,w_{12}=0.
$$
Using \(x+y=-s_2-\xi\) and \(xy=s_1+s_2\xi+\xi^2\) gives a quadratic condition \(K(\xi)=0\) in the one omitted clock. It does not distinguish the two contacted placements. The quadratic expression is computed with both formal degree bounds intact and no division by a potentially coincident formal pair.

Take the full monic old \(\xi\)-cubic norm of \(K\), then its full monic \(a\)-quartic norm. No driver \(p\) and no first ghost \(r\) occur yet. The exact reduced degrees are **96/168**. Remove only the [known impossible ordinary factors](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#2-a-complete-exact-ordinary-clock-projection). The physical polynomial is one irreducible **D48**. **physical.txt** contains its positive primitive ascending coefficients. This projection uses exact arithmetic, not sampling.

## 2. An independent true first-ghost incompatibility

At the good place \(103,z+44\) on D48, the first three transposed multiplication rows of the \(a\)-filter (norm of \(K\)) and the first two rows of the conditional \(\xi\)-filter have nonzero zeroth cofactors. Thus the actual evaluation kernel forces each first/zeroth cofactor ratio in the entire exact D48 field. The analytic proof is the [exact cofactor descent](../dirk11-thirteen-invisible-weighted-first-k3-a-contact/README.md#4-the-regular-degree-612-field), not a choice among modular roots. The recovered residues are \(a=55,\ \xi=6\).

Let \(Q_2=S/(X-\xi)\), retaining both true contacted ordinary numbers. In its monic quadratic algebra \(H_c\) is a unit (verified at the place). At any actual point the two sample equations imply that \(\delta/H_c\) is constant there, equal to \(\varepsilon\). Thus we may compute its constant coefficient and use it to recover the actual \(\varepsilon\) in the exact field. Its residue is 27. The replay checks the linear coefficient zero and computes the fixed polynomial quotient of \(\delta-\varepsilon H_c\) by \(Q_2\). Exact divisibility at actual data is the two contacted ordinary equations, not a conclusion from cancellation modulo 103.

The same actual two roots divide \(\Gamma\). Cancel \(Q_2\) from the original congruence modulo \(T_4=Q_2(X-1)(X-\xi)\). The remaining two true pure sample numbers are \(1,\xi\), with \(P_\gamma\) live at both. Put \(W_\gamma=(p+6)b_*P_\gamma\); in the quadratic quotient \(T_2=(X-1)(X-\xi)\) define the degree-at-most-one word
$$
\phi=\operatorname{adj}(M_{W_\gamma})\bigl((\delta-\varepsilon H_c)/Q_2\bigr)\pmod{T_2}.
$$
This is a live multiple of \(\Gamma/Q_2\) on the actual branch. The first ghost \(r\) is distinct from both contacted numbers, so \(\phi(r)=0\). The program uses the \(2\times2\) adjugate and the true cleared first-ghost \(F^\#=10(2p+3)H^2F\) to form the fixed \((3,1)\) resultant without dividing by the linear leader. Its **full** multiplication determinant in the old monic \(p\)-cubic has nonzero residue **47**. This certifies nonzero exact determinant in the whole D48 field and rules out all actual driver roots. Neither ordering of the two contacted numbers is discarded and no tableau reduction is required.

## Replay

With SymPy and python-flint:

    python3 project.py
    python3 check.py physical.txt

The source can regenerate the exact coefficient file with **--output**. **DIRK11WeightedFirstK3DoubleOldContact.lean** checks the quadratic divided wedge, omitted-clock substitution, and cleared linear/cubic word over commutative rings. The whole-field proof and literal induction on chronology are separate.
