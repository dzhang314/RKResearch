# The first nonzero clean stage repeats the third dirty abscissa

**Theorem.** Suppose a real explicit tableau has \(c_2\ne0\), forward defect spaces \(F_3=\mathbf d\mathcal P_1(C)\) and \(F_4=\mathbf d\mathcal P_2(C)\), and at least one nonzero clean abscissa. Here \(\mathbf d\coloneqq A\mathbf c-\mathbf c^{\odot2}/2\); a stage is clean if \(d_i=0\) and dirty otherwise. Defect spaces are the genuine spaces of differences from the exact scalar polynomial model, through the indicated grade, not arbitrary subspaces of the right dimensions. Before the *first* clean stage of nonzero abscissa, exactly three distinct dirty abscissae have occurred. Its abscissa is the *third* of those three. Both a dirty and a clean physical stage therefore have this same abscissa.

**Application.** A real explicit nineteen-stage order-twelve tableau in the aligned late-surplus full-spread chart, with a single length-one adjoint escape, single-clock second adjoint and neutrality, cannot have fifteen distinct numerical abscissae. There is no assumption on the number of recipients of any donor. This subsumes the maximal-clock three-recipient exclusions, all four-recipient subcases and their finite projective censuses, and also excludes the cases with five or more recipients. It does **not** exclude all nineteen-stage tableaux. The unrestricted real interval remains 19–20.

## A fourth distinct dirty abscissa cannot precede the clean stage

Let \(w\ne0\) be the abscissa of the first such clean stage. Since \(\mathbf d^{\odot2}\in F_4\), a polynomial \(P^\circ\) of degree at most two equals \(d_i\) on **every** dirty stage. In particular repeated dirty stages at the same abscissa have the same nonzero defect. The [first-three lemma](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md#obtain-a-second-equation-using-only-the-first-three-dirty-clocks) applies without that reference's thirteen-clock specialization: there are three or four distinct dirty predecessors and \(P^\circ(0)\ne0\). Normalize \(P^\circ=\lambda P\), where
\[
                     P(X)\coloneqq 1+pX+qX^2.                         \tag{1}
\]
Write \(x,y,z\) for the first three distinct dirty abscissae in order of first occurrence; \(x=c_2\ne0\), but \(y,z\) need not be nonzero. Suppose a fourth, \(t\), precedes the stage at \(w\). Put \(I(X)\coloneqq\int_0^X uP(u)\,du\). Since \(C(P(\mathbf c)-\mathbf d/\lambda)\) vanishes on all these predecessors and at clean zero, \(I\) agrees with \(P\) times a quadratic at all four dirty labels, and \(I(w)=0\). Only formal polynomial primitives appear here.

Let \(s_j\) be the elementary symmetric functions of \(x,y,z\). The first-three lemma gives an equation on these labels independent of \(t\):
\[
       D\coloneqq q(2q-p^2)s_3-pq s_2-2q s_1-p=0.                    \tag{2}
\]
For clarity, this is 24 times the determinant with rows \((1,p,q),(1/2,p/3,q/4),((s_2+ps_3)/2,(-s_1+qs_3)/3,1/4)\). The third row comes from integrating \((X-x)(X-y)(X-z)+s_3P(X)\): subtraction of \(s_3\mathbf d/\lambda\) makes its input zero on every predecessor of the first stage at \(t\), including repeats and clean zeros. The third divided differences on the four distinct dirty labels yield the determinant; their common null column cannot vanish because that would make \(X^2/P(X)\) constant there, impossible by \(P(0)=1\). If \(q=0\), (2) gives \(p=0\), contrary to \(I(w)=0\). Thus \(q\ne0\).

Use now an *independent equation* from the first three actual rows. Denote \(X=P(x),Y=P(y),Z=P(z)\), all nonzero, and \(d_x=\lambda X,d_y=\lambda Y,d_z=\lambda Z\). Strict triangularity gives \(\lambda=-x^2/(2X)\). Let \(s_0=d_y+y^2/2\). In \(F_3\), the formulas for \(A\mathbf d,A\mathbf c^{\odot2}\) are determined by the rows at \(x,y\): the first row sees only clean zeros, and the second sees only clean zeros and copies of the dirty row at \(x\), with aggregate coefficient \(s_0/x\) on that dirty class. Consequently
\[
 \mu\coloneqq {d_xs_0\over x(y-x)d_y},\qquad
 \nu\coloneqq {xs_0-y^3/3-2xd_y/3\over(y-x)d_y},                    \tag{3}
\]
give \((A\mathbf d)_i=\mu(c_i-x)d_i\) and
\((A\mathbf c^{\odot2})_i=c_i^3/3+(2x/3+\nu(c_i-x))d_i\).
At the first \(z\), the allowable input triples are therefore in the span of \((x,d_x,x^2),(y,d_y,y^2)\); the target is \((d_z+z^2/2,\mu(z-x)d_z,z^3/3+(2x/3+\nu(z-x))d_z)\). The determinant is zero regardless of how many times either abscissa has occurred. This is exactly the original [three-row identity](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/README.md); combining it with (2), rather than a numerical clock census, is the new step.

Specifically, after division by the nonzero factors \(x^2/(12X^2Y(x-y))\) and \(-(x-y)^2(x-z)(y-z)\), this determinant yields \(L=Uz+V=0\). With \(e=x+y,\ m=xy\),
\[
 \begin{aligned}
 U&\coloneqq q(p^2+2q)m^2+(2p^2-4q)m+4pqme+2pe+3qe^2+2,\\
 V&\coloneqq(qm-1)(pm+e).
 \end{aligned}                                                        \tag{4}
\]
For two affine polynomials in \(u\), take the determinant of their coefficients (linear, constant). For \(D,L\) in \(z\) it is
\(2P(x)P(y)E\), where \(E\coloneqq2pqxy+p+3q(x+y)\); hence \(E=0\). For \(D,E\) in \(y\) it is \(-qP(x)((p^2-6q)z-p)\). In particular
\[
                         (p^2-6q)z=p.                                 \tag{5}
\]
No affine leading coefficient was inverted. Moreover \(p^2-6q\ne0\), since otherwise (5) would give \(p=q=0\).

It remains to obtain the *same* linear equation for \(t\). Let \(r,s\) be the roots of \(P\), possibly in the algebraic closure. Both are nonzero. Substituting \(p=-(r+s)/(rs), q=1/(rs)\) into (2) gives
\[
             s^2\prod_{a=x,y,z}(a-r)+r^2\prod_{a=x,y,z}(a-s)=0.       \tag{6}
\]
Every factor is nonzero. Thus \(r=s\) is impossible too. The quartic \(I-PQ\), with \(Q\) its quadratic fit at \(x,y,z,t\), is not the zero polynomial: otherwise \(P\mid I/X^2\), since \(P(0)=1\), but the same-degree \(I/X^2=1/2+pX/3+qX^2/4\) cannot be proportional to \(P\). It is therefore a nonzero constant times the monic polynomial with these four distinct roots. Evaluate at \(r,s\) and divide (6) out of the ratio. Since \(I(r)=r^3(2s-r)/(12rs)\) and \(I(s)=s^3(2r-s)/(12rs)\) are both nonzero by the quartic identity, the result is
\[
 (t-r)s(2r-s)+(t-s)r(2s-r)=0,
 \qquad\text{or equivalently}\qquad (p^2-6q)t=p.                    \tag{7}
\]
Equations (5) and (7) force \(z=t\), contradicting distinctness. Neither zero dirty labels nor zero slopes of intermediate affine equations were discarded.

## The actual abscissa at the first nonzero clean stage

Before that stage there are now just four *classes*: clean stages at zero, and dirty stages with label \(x,y,z\). The classes are distinct even if one of the latter two labels is zero. Every rooted-tree stage weight of grade at most three is constant on each class, since it equals its scalar polynomial in the abscissa plus an element of \(F_3=\mathbf d\mathcal P_1(C)\).

Select the first physical representative of each class. In its original row sum the coefficients over all earlier inputs belonging to each class. These give a strictly lower triangular four-stage matrix: first occurrence of a class sees only earlier classes. Its abscissae are \(0,x,y,z\). The genuine stage weights through grade three of this matrix equal those of the representatives. Indeed for a tree, extend each branch by applying the row to the lower-grade branch vector and then multiply the results entrywise. Each original earlier input equals its class representative on those branch vectors; induction now identifies the compressed result. Perform the same summation in the row of the first nonzero clean stage to obtain output weights. For every tree \(t\) of size at most four its incoming weight on the original tableau has grade at most three. The resulting output is exactly \(w^{|t|}/t!\), because the extension \([t]\) has grade \(|t|\le4\) and every element of \(F_4\) vanishes on this clean stage. Divide both the matrix and output weights by \(w\): homogeneity gives an ordinary four-stage order-four ERK with last abscissa \(z/w\).

Every ordinary explicit four-stage order-four tableau has last abscissa 1, including repeated-abscissa cases. Briefly the tall condition forces \(b_4a_{43}a_{32}a_{21}=1/24\). The rows \(\mathbf b^\top,\mathbf b^\top C\) annihilate \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\) and have evaluation determinant \(1/72\) on \(\mathbf c,\mathbf c^{\odot2}\); \(q_2=-a_{21}^2\ne0\). These three vectors are independent and vanish at stage one; adjoining \(\mathbf1\) gives a basis. The order-four conditions make \(\mathbf b^\top A-\mathbf b^\top(I-C)\) vanish on this basis (equivalently on \(\mathbf1,\mathbf c,\mathbf c^{\odot2},A\mathbf c\)). Its last entry is \(b_4(c_4-1)\). Applying this fact to the compressed tableau proves \(w=z\).

## Why this eliminates the whole maximal-clock chart

Use only the donor-independent first section of the [maximal-clock theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md#the-forward-defect-on-a-maximal-clock-set). On fifteen distinct abscissae the invariant adjoint space equals the entire four-dimensional space of fibrewise zero-sum rows. Thus all actual stage weights through grade six are constant on each numerical fibre, and the seven fixed Lobatto abscissae are clean. The same source shows that the defect has at least five distinct dirty labels and \(c_2\ne0\), *before* specializing to three recipients. The unequal labels make \(\mathbf d\,\mathcal P_1(C)\), \(\mathbf d\,\mathcal P_2(C)\) have ranks two and three, respectively; the actual ranks \(f_3=2,f_4=3\) therefore give the equalities needed above. There are nonzero clean fixed abscissae. Yet the theorem requires two distinct defect values at the same abscissa. This contradicts fibrewise constancy. No hypothesis is asserted here for every real nineteen-stage tableau.

The accompanying check is an exact symbolic replay of the displayed polynomial eliminations over the rationals, not a modular scan or a Lean certificate.
