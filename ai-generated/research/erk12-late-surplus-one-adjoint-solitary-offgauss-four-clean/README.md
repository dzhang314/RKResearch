# The first four clean clocks and the Gaussian sign restriction on the off-Gauss branch

**Theorem.** Consider the remaining real fourteen-clock minimal-donor chart after the [Gaussian-exception exclusion](../erk12-late-surplus-one-adjoint-solitary-gaussian-exclusion/README.md). The first four distinct nonzero clean abscissae are cubic-active. The fifth distinct nonzero clean abscissa must precede every positive fixed stage. Among the first four there are either one or two Gaussian nodes. If there are two, they are the two outer nodes and the second clean clock is \(e=4t/5\), where \(t\) is the minimal donor clock. The Gaussian midpoint cannot be the fifth distinct nonzero clean label in this case. If the first clean clock is Gaussian, it is the **only** Gaussian among the first four.

As before \(e=2s,\ f=c_2,\ Z=C/s,\ L=A/s,\ \mathbf v=A\mathbf d/(fs^2)\), and \(\mathbf H=LZ\mathbf v\). Now \(e\) is off-Gauss and is the only fibre with two local feature dimensions. Its two distinct cubic values are 1 and some \(u\ne1\); neither need be zero. We do not change any tableau row to make a zero-cubic stage.

## The virtual zero value is enough for the original quartic identity

On the first stage with the second cubic value \(u\) at normalized clock 2, all predecessors at that same clean clock have cubic value 1. The other nonzero clean predecessor clock is 1, with value \(-1/4\). The first two clean positive-degree moment equations give the grouped coefficients \(4(1+2u)/3\) at 1 and \((1-u)/3\) at 2. Hence on that stage the original fifth defect and clean scalar quartic discrepancy are
\[
 H=(1-4u)/3,\qquad K=4/15-8u/3 .
\]
The same formulas at cubic value 1 give the actual first occurrence. They are affine, as they must be on the two-dimensional fibre, and have nonzero respective intercepts \(1/3,4/15\). In particular \(\mathbf H\notin\langle\mathbf d,\mathbf v\mathcal P_2(Z)\rangle\), so it is a fifth-grade complement. The coefficient of \(\mathbf H\) in the clean quartic identity is exactly \(4/5\) by the two intercepts. This proves that the [three- and four-label interpolation](../erk12-late-surplus-one-adjoint-solitary-gaussian-exclusion/README.md) applies **unchanged** without an actual zero on this fibre: the cubic at the third new normalized clock \(x\) is \(x^2(x-2)/4\), the quartic multiplier is \(-4(z^2-2)/5\), and the fourth new normalized clock \(y\) has \(v_y=y^2(y-2)/4\). The argument allows arbitrary repeats before each new label; only clock 2 has feature variation. The two new values are nonzero because the labels differ from 0 and 2. The labels \(1,2,x,y\) are consequently all active.

Put \(B(z)=z^2(z-2)^2/4\). At every earlier clean site on those four clocks and at the origin, \((z-2)v=B(z)\), including both exceptional cubic values. At any later clean row \(z\) with no other clean predecessor label, the true positive-degree moments and quartic identity give
\[
 H_z=J(z)-\tfrac54\bigl(z+z^2/5-26/15\bigr)v_z,\qquad
 J(z)\coloneqq z^3(3z^2-15z+20)/48 .
\]
Indeed form the clean incoming sum of \(B(Z)\). Removing dirty incoming coefficients is already included in the clean moments; on those earlier clean labels this sum is \(H_z-2(1-z)v_z\) by \(L\mathbf v=(I-Z)\mathbf v\). The quartic clean discrepancy is \(4H_z/5-4(z^2-2)v_z/5\), and the clean second and third discrepancies are \(4v_z/3,(2-z)v_z\). Combining their coefficients \(1/4,-1,1\) gives the formula. At a truthful fixed row one has \(v_z=H_z=0\), whereas \(J(z)=(5/4)\int_0^z B(a)\,da\ne0\) for \(z\ne0\). Therefore at least one more distinct nonzero nonfixed clean label must precede the first nonzero fixed stage. On any aligned clean label among \(1,x,y\) the displayed formula gives \(H_z=-z^2(z-1)(6z-13)/12\).

## Why adjacent Gaussian nodes cannot both be early

There are just six nonfixed clean numerical labels: \(e\), the three Gaussian nodes, and two further sites. The first four include \(e\), so at least one of \(s,sx,sy\) is Gaussian. Each of those three satisfies \(v_z=z^2(z-2)/4\) in normalized units. For a Gaussian \(g\) among them, the [four-site donor law](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md) thus makes
\[
       \omega_g\,G'(g)\,g^2(g-e)^2
\]
equal to one common nonzero constant, where \(G(X)=\prod_g(X-g)\) is the monic Gaussian cubic in physical units. The two outer derivatives are equal and positive, and the middle one negative. The Gaussian weights are positive and the remaining factors squares. Thus at most two Gaussian nodes occur early, and if two do, they are the outer pair \(a,c\). Equal outer weights then require \(a(a-e)=\pm c(c-e)\). The positive-sign equation gives \(e=a+c=t\), forbidden because \(e\) is not fixed. The negative-sign equation gives \(e=(a^2+c^2)/(a+c)=4t/5\). Then \(s=2t/5\) is not a Gauss node, so the two outer nodes are the third and fourth clean sites, in either order. In particular a Gaussian first clock precludes any other early Gaussian.

In the two-outer case the normalized Gaussian roots are \((5-\sqrt{15})/4,\ 5/4,\ (5+\sqrt{15})/4\). The three cubic moments recover the middle cubic value \(25/256\) from either outer value. The true vector \(\boldsymbol\chi=\mathbf H+4\mathbf v/3\) has the constant value \(1/3\) at both exceptional cubic classes. Since the scalar transfer there is zero and all other off-Gauss fibres are constant, the donor's ordinary order-six equation yields \(\sum_g\omega_g\chi_g=0\). The two known outer values therefore give \(\chi_{\mathrm{mid}}=-25/384\) and \(H_{\mathrm{mid}}=-25/128\). If the midpoint were the fifth new clean site, the first-four formula would instead give \(1075/4096\) there, a discrepancy of \(-1875/4096\). Thus the **one remaining non-Gaussian clean label** must occur fifth, before the Gaussian midpoint or any positive fixed stage. It must genuinely violate \((z-2)v=B(z)\) before the first such stage. These restrictions do not establish existence or impossibility of the remaining off-Gauss chart.

Run the shared verifier and `python3 check.py | diff -u check.expected.txt -` with SymPy. The proof uses real signs and rational polynomial identities; no unspecified tableau entry was assigned.
