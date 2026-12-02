# A true first post-origin plain-fifth gate on the quartic-old branch

This is a local exact reduction of the actual three fifth primitive
reads at the **first** nonzero scalar receiver after the active
reverse origin. It applies to the regular after-three one-old
separated F8 chart of the
[order-ten control](../erk12-f8-separated-endpoint-quartic-old-after-three-ten).
It excludes a plain \(P_3\) fifth for that particular rational
early bank, regardless of the later scalar mesh. It does not
exclude moving the early bank, a full contact fifth, or any
overall real width-twenty order-twelve method.

## Actual five input histories, and the rank guard

Assume old effective Euler at local clock 1, then the three
nonzero nonunit scalar labels \(s,t,w\), then the active origin.
The next scalar clock is \(x\). The labels \(1,s,t,w,x,0\)
are distinct, the scalar ratios \(\gamma_i\) are live,
and \(\gamma_i d_i=\delta\ne0\) at scalar stages.
Assume the actual lower outputs
\(\gamma(\mathcal LY-Y^2/2), \gamma(\mathcal LY^2-Y^3/3),
\gamma\mathcal Ld,\gamma(\mathcal LY^3-Y^4/4),\gamma\mathcal L(Yd)\)
have the through-four cofactor degrees \(0,1,1,2,2\).
Cubic excesses are aligned on the original old Euler and
the active scalars; a genuine quartic pure-old input \(Z\),
normalized to one on old Euler, is already available.
Old origins have zero nonconstant values, and any physical
old Euler mate has the same effective input values here.
There are no additional earlier nonconstant donor histories
at \(x\).

On the four actual nonzero donor sites \(1,s,t,w\), let
\(D\) be the unique degree-at-most-three interpolant of the
actual \(d\) values \((-1/2,\delta,\delta/\gamma_t,\delta/\gamma_w)\).
Require \([Y^3]D\ne0\). This is exactly the nonzero
pivot making \(Y,Y^2,Y^3,Yd\) independent on those four sites.
Including the separate zero, where the \(d\) reading is live
and all four other listed readings vanish, gives the true
five-donor frame. The preceding receiving zero and its
original independent actual reads are assumed already paid;
the first next gate below does not infer that from scalar
clock data.

For the three original extra fifth **inputs**
\(W_1=Y^4,\ W_2=Y^2d,\ W_3=Z\), let \(V_j\in P_3\)
interpolate \(W_j(Y)/Y\) on the same four actual nonzero
donors. Put
\[
  \lambda_j=\frac{[Y^3]V_j}{[Y^3]D},\qquad
  q_j=V_j-\lambda_jD\in P_2 .
\]
These give an actual input identity
\(W_j=Y q_j+\lambda_jYd\) on **all** earlier donors, including
the real active zero because both sides vanish there. They
also hold on the old origin copies, without division by
either zero. No such relation at clocks after \(x\) is
assumed.

## The three original primitive conditions

Define \(U_j(Y)=\int_0^Y vq_j(v)\,dv-\mu_jY^5/5\) for
\((\mu_1,\mu_2,\mu_3)=(1,0,0)\). At each actual scalar
recipient up to \(x\),
\[
  \gamma(\mathcal LW_j-\mu_jY^5/5)
                       =\gamma U_j + P_j,\qquad P_j\in P_2 .
\]
Indeed the subtracted \(P_j\) is the fixed linear combination
of the actual already-paid \(Y,Y^2,Y^3,Yd\) excesses,
so this identity uses the receiving rows themselves.
Put
\[
 Q_j=I^{0,s,t,w}_3[\gamma_i U_j(Y_i)] .
\]
The origin contributes exactly zero to this interpolation
because \(U_j(0)=0\); \(\gamma_0\) need not be predicted.
The genuine plain \(P_3\) fifth on these five scalar
recipients requires all three original equations
\[
                            \gamma_x U_j(x)=Q_j(x),
                  \qquad j=1,2,3 .
\]
Conversely, for a row that pays the lower five reads, these
equations pay the three new fifth reads on this prefix.
All other fifth words are covered by the earlier cubic/quartic
alignment and their true clock marks. No higher chronology or
whole tableau is deduced from this local equivalence.

Every cross \(U_iQ_j-U_jQ_i\) has the exact factor
\[
                     Y^3(Y-s)(Y-t)(Y-w).
\]
The order-three zero follows from \(Y^2\mid U_j,\ Y\mid Q_j\);
the other three zeros come from the three original interpolation
equalities. Thus the 2/3 cross has a linear quotient, while
the two involving \(W_1\) have quadratic-or-smaller quotients.
If the linear coefficient is nonzero, it forces the unique
possible \(x\), before any fitting. A zero linear coefficient
with nonzero constant is a veto. If both coefficients vanish,
the other two original equations still apply; no such branch
is discarded. At a surviving \(x\), a nonzero \(U_2(x)\) or
\(U_3(x)\) determines \(\gamma_x\), and all three true equations
must still hold. If both vanish, first check the corresponding
\(Q_j(x)=0\), and use the original \(j=1\) equation whether or
not \(U_1(x)\) is zero. No solution is inferred from a
projected determinant alone.

## Fixed rational early control

For the verified earlier rational front
\[
 (s,t,w,\delta,\gamma_t,\gamma_w)
      =(1/6,1/5,1/4,-1/6,\ 415/459,\ 604/765)
\]
the exact three divided crosses are coprime. The 2/3 quotient
forces \(x=-473/5198\) and their original two ratios force
\(\gamma_x=12675273619/5263759215\). The **first** original
primitive still has residual
\(242882483983139/1021139791980070380\ne0\).
Two exact constructions of the local \(U_j\) prove consistency
with the actual preceding donor images. All stripped factors
are forbidden collisions. No same exclusion is claimed for
other early fronts or genuine nonplain contact directions.

## Replay

Requires Python 3, SymPy and python-flint.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256

Set RK_RESEARCH_DIR to the canonical ai-generated/research
for isolated replay against the two pinned rational-control sources.
