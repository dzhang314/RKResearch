# Seven original active evaluations exclude a nonzero \(A_{9,8}\)

**Scope.** In the protected real width-nineteen
[nonzero-origin affine regular quartic](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-quartic-donor-cut/README.md),
the assumption of a nonzero **actual** \(A_{9,8}\) is impossible.
This is an independent structural exclusion for that tap branch.
It makes no exclusion of the zero-tap branch and does not
claim a new general width bound.

Use \(u=v/v_3\), \(t=c_3\ne0\), \(p=c_4=c_5=2t\),
\(x,y,z,w,v_{10}=c_6,c_7,c_8,c_9,c_{10}\),
monic quartic \(P\), \(g=P/P(t)\), and \(f=X^2(p-X)/t^3\).
The original
[two-row inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-full-eight-donor/README.md)
gives \(g=f\) at \(t,x,y\), and the
[through-nine exit](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-ninth-donor-off-cubic/README.md)
gives actual honest \(i\ge11\).
Consequently all seven original active clocks
\(t,p,x,y,z,w,v_{10}\) through physical 10 are individually
distinct with nonzero \(g\), including an active actual raw at \(T=0\);
the active honest \(T\)-root, if any, is strictly later than \(i\).
Here only active distinctness is needed, not all physical
clock values, any prescribed output weight sign, or a nonzero
assumption on the three tested numerical clocks.

## 1. The nonzero edge delays both literal advances

Use the genuine pair \(Q=(C-p)(u-f(c))\) corrected at
literal raw 2, with scalar model \(-(X-p)f\), from the
[full-tableau commutator](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-third-compensated-commutator/README.md).
It is zero through physical 7. At physical 8 and 9 its true
numerical reads are \((z-p)(g(z)-f(z))\) and
\((w-p)(g(w)-f(w))\).
The commutator gives \(5(z-w)A_{9,8}Q_8=0\).
For nonzero \(A_{9,8}\), this forces \(Q_8=0\),
so \(g(z)=f(z)\) and \(AQ=ACQ=0\) through physical 9.
The monic quartic \(B_\star=P-P(t)f\) now has the four
distinct roots \(t,x,y,z\).
The next active clock \(w\) cannot be another root.
Thus \(Q_9\ne0\), even if \(w\) is numerically zero.

By the
[actual operator identity](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-tenth-donor-ingress/README.md#4-the-extra-actual-causal-identity-for-a-tenth-donor-receiver),
\(A^2Q=(CA-AC)Q\) with all raw and honest corrections included.
It has zero numerical left side at actual 10 by strictness
and \(AQ=0\) on 1 through 9.
Only original column 9 can still have a nonzero \(Q\)-read before 10.
Thus its true right side is
\((v_{10}-w)A_{10,9}Q_9=0\).
Since \(v_{10}\ne w\) and \(Q_9\ne0\), this forces
the original \(A_{10,9}=0\), and hence
\[
                        AQ=ACQ=0 \quad\text{through physical 10}.
\]
No new through-seven stage order at the honest receiver
is being asserted.

## 2. Seven exact evaluations exceed the true polynomial room

Set \(H_5=J[(X-p)f]\), \(H_6=J[X(X-p)f]\), with \(J=\int_0^X\).
The genuine \(AQ+H_5(c)\in F_5\) and \(ACQ+H_6(c)\in F_6\)
now read just \(H_5,H_6\), respectively, on the seven
actual active clocks through 10.
The \(F_5\) active restriction divided by \(g\) is contained
in \(P_3\), by its actual \(d,vP_2,m\) generators.
The real \(F_6/U=w_{\rm def}P_4(C)\), with
\(w_{\rm def}\) a nonzero scalar multiple of \(g\)
on active sites, gives the second restriction in \(P_4\).
Thus \(H_5/g\) fits a cubic \(J_3\), and \(H_6/g\) a quartic,
on all seven actual active labels.
The exact scalar relations
\[
 H_5=-X^3 R_+/(15t^3),\quad R_+=3X^2-15tX+20t^2,\qquad
 H_6=(5/6)XH_5-(2/3)R_5,\quad R_5=X^4(X/(20t^2)-1/(6t))
\]
give a quartic \(J_4\) for \(R_5/g\) on the same clocks.
There the polynomial
\[
                  R_+J_4+\tfrac{t}{4}X(3X-10t)J_3
\]
vanishes by multiplying out the two scalar numerators,
including at a possible numerical zero.
It has degree at most six and seven distinct roots, so it is
identically zero.

Over the reals \(R_+\) is strictly positive, with discriminant
\(-15t^2\). Therefore it is coprime to the product
\(X(3X-10t)\), all of whose roots are real.
The polynomial identity implies \(R_+\mid J_3\).
But the same actual \(F_5\) read on the first five active clocks
in the tenth-donor ingress fixes
\(J_3=4(\mathcal M-a_8)/5\), where
\(a_8=13t^2/6-5tX/4-X^2/4\).
As in the earlier shape derivation, with
\(D_3=(X-t)(X-x)(X-y)\) and \(V=D_3 L\),
\[
                  (p-X)J_3=\tfrac45(D_3 L-XR_+/12).
\]
The real polynomial \(L\) has degree at most one and
is nonzero since \(L(p)=t^3/[3D_3(p)]\ne0\).
As each real factor of \(D_3\) is coprime to \(R_+\),
the last equation would make \(R_+\mid L\), impossible.
This contradiction excludes the nonzero true tap.

The portable Init receipt checks the nominal polynomial coefficients
and discriminant only, not the original tableau deduction.
