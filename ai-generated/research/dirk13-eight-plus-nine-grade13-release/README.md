# Minimal order-13 release on two order-12 real eight-plus-nine tableaux

Take either exact real tableau from
[`dirk13-eight-plus-nine-real12`](../dirk13-eight-plus-nine-real12/README.md).
Use new-site abscissae x, y=1−x, Wj=w y^j, and the predecessor's
B,F,sigma,G. Write Jk=NᵀWk−W_(k+1)/(k+1), Hk=Nᵀ(y^k G).
The previous construction already has J3,H0 in G P1 and J4,H1
orthogonal to B P3. Here P_d is degree ≤d in y or x.

On the same scalar geometry the remaining rank-one direction
Delta N=a₁ b₁ᵀ has input b₁=(−sigma_1/sigma_0,1,0,...), and output
a₁ supported at indices 1,...,8 killing W0,...,W4,G,yG.
The seven-by-seven solve normalized by a₁,8=1 is rigorously
invertible in both boxes. This preserves the full order-12 proof.
Its true full-matrix change is a₁ times the physical input
b₁ dot (z_new−E D z_old), not b₁ acting on new coordinates only.
The slope of the normalized order-13 tree 91 b·[c⁵ A(c⁶)]−1 is
nonzero in both boxes. Setting the coefficient to minus original
residual divided by slope **exactly repairs this tree**. The two
coefficients are approximately −11.7447821318 and −6.86677753525.
The next signed failure in actual full rooted replay is the rooted
tree in `release13.txt`; both repaired schemes are still of exact
order 12, with 6,683 of the 12,486 size-13 residuals definitely
nonzero. One must not infer equality for other residuals from
interval containment of zero.

For either tableau the two independent-of-this-direction reads

    J4 dot x⁴B,     H1 dot x⁴B

are already nonzero by strict intervals. The four numbers are about
−3.01909236e−9, −2.42153276e−9, and +8.21552360e−9,
+3.34466200e−8, respectively. These are true necessary order-13
tests: Z(c⁷) is x⁴B plus a vector in B P3 and use, respectively,
D₄(c⁷) and D₂((1−c) A(c⁷)), where the latter scalar-copy
correction is in B P4 and therefore annihilated by G.

## Complete remaining size-13 projections in this construction

Assuming the established order-12 relations and the specified G, a
sufficient and necessary set is the above two scalars, together with

    J5, H2 perpendicular to T=(B,xB,x³B).

Sigma paired with J5,H2 is automatic from N sigma=F, scalar integration
by parts and G annihilating B P6. In the 8 proper new coordinates,
the barycentric expression for G identifies the annihilator of B P_d
with G P_(6−d) for d=3,4,5 (and the terminal component of every
listed defect vanishes). Thus the new reads are exactly J4,H1 in
G P2, and J5,H2 in G P3. Necessity follows by taking D₅(Phi) and
D₂((1−c)² A Phi) on the spanning true grade-seven images B P3,
and the two degree-seven scalar witnesses above.

To see sufficiency, put V_m=span of Z(Phi) for trees of size m.
Through m=10 every nonlinear product has at most one child of size
≥7. A tree with no such child gives a polynomial in B P_(m−4); for
a heavy child of size l and k=m−l−1, one gets x^k N V_l plus another
polynomial in B P_(m−4). The latter vanishes at the physical old
copies, with degree bound from x^k J(D z_old), or from the pure
product when no heavy child is present. All the necessary D₀,D₁ are
universal. For j≥2, D_j is in G P_(j−2), j≤5. If m+j+1≤13 then
(j−2)+(m−4)≤6, so it kills the scalar part by G perpendicular to
B P6. The remaining x^k N V_l piece pairs against
Nᵀ(x^k G P_(j−2)), a subspace of G P_(j+k−1) by H0,H1,H2;
here j+k≤11−l≤4 because m=l+1+k and m+j+1≤13. Thus the pairing
vanishes recursively since each descent has l+(j+k+1)+1=m+j+1.
This proves all needed D_j conditions; the same weighted rooted
induction as in the predecessor proves order 13.

Equivalently, the inverse problem is a finite reverse interpolation
problem on 1,y,...,y⁵,g,yg,y²g, with g=G/w. This packet proves a
literal one-tree improvement and isolates the unpaid geometric gates.
It does not exhibit a 17-stage order-13 method or improve the real
17–18 bound. Run `python -B release13.py` with the predecessor folders
and their listed dependencies.
