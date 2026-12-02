# The first late real scalar must be exterior on one exact after-both fifth projection

This is a necessary low cofactor result at a **fixed rational
early scalar geometry**, not a higher-order tableau.
It tests the nonplain fifth cofactor \(P_3+\mathbb R\chi\) after
the original
[after-both 20/10 attachment](../erk12-f8-separated-endpoint-cubic-origin-after-both-ten),
using its actual early nonzero sites
\(s,t,w,x=(2/3,1/3,5/39,1/10)\) and genuine normalized
bare ratios \(1,3/2,169/70,33650/12519\).
The remaining Gram polynomial is allowed its entire real
nonzero scale parameter. The original \(\chi\) is arbitrary
at this independent projected step; further compatibility
is needed before any full fifth or sixth payment.

## Eliminate the shared true fifth contrast at the first late receiver

The true cubic rank two earns \(R,YR\) with zero old
correction as in the earlier construction. At the first
late receiver \(v\), its prior nonzero scalar donors
are \(s,t,w,x\), plus the physically active zero and the
true old Euler. On the four actual nonzero scalar donors
the features \(Y,Y^2,Y^3,YR\) have nonzero determinant.
Each of \(Y^4,Y^2R\) is their exact linear combination
there, plus the actual \(d\)-correction at old Euler;
both sides vanish at the active zero. This identity
also applies to all earlier receiving donor lists,
which are subsets of those real rows. The pure
primitive parts of the two true fifth outputs
\(\mathcal LY^4-Y^5/5\) and \(\mathcal L(Y^2R)\)
are denoted \(U,V\), with their corrections using only
the already paid through-four cofactors.
These formulas may be computed in physical \(T\) scale
because the pure ratios are homogeneous.

Let \(A,B\) be the cubic interpolants of \(\gamma U\)
and \(\gamma V\) at \(0,s,t,w\).
Put \(q=(\gamma_x U-A)(x)\) and \(p=(\gamma_x V-B)(x)\),
both exactly nonzero on this rational seed.
Since the same extra \(\chi\) would be used in both
cofactor polynomials, the genuine combination
\(C=pU-qV\) has a plain cubic cofactor \(D=pA-qB\):
its fifth remainder at \(x\) is zero, and a valid
one-extra-dimensional fifth interpolation with
nonzero \(q,p\) makes the normalized remainder of
\(\chi\) at \(x\) live. Thus the original next
compatibility includes \(\gamma_v C(v)=D(v)\),
independent of which genuine front coefficients
produce \(\chi\). This is a single true original
linear combination, not a division by a fifth
residual at \(v\).

## Exact scalar scale elimination

Write \(E=T(T-1)E_4(T)\) for the actual early
endpoint and four-nonzero nodal. The remaining
five-node polynomial is
\(W=J_5/132+\epsilon Q_4\) from the exact Gram
solve with \(g_s=\epsilon\ne0\).
Use the polynomial synthetic-integral function
\[
         \mathcal B(P)(v)=\int_0^1
                    \frac{P(T)-P(v)}{T-v}\,dT.
\]
It is valid also at a contact, with no divided
clock difference left. At an actual late root \(v\)
the bare numerator is
\(\mathcal B(EJ_5/132)(v)+
\epsilon\mathcal B(EQ_4)(v)\).
The genuine shared-fifth cross and \(W(v)=0\)
therefore give, without dividing by \(C\),
\[
 (Q_4\mathcal B(EJ_5/132)-(J_5/132)\mathcal B(EQ_4))\,C
                           +(J_5/132)D=0 .
\]
Exact rational factorization leaves, after the
forbidden actual clock factors \(v,s,t,w,x\),
only \(3603619v^2-5893700v-146055\).
The factor at \(x\) has multiplicity two, but
any repeat of the prior actual scalar is forbidden.
The Gram factor \(Q_4\) is coprime to \(J_5\).
Thus at either actual possible \(v\), one may
solve \(\epsilon=-J_5(v)/(132Q_4(v))\), and using
this exact \(\epsilon\) also suffices for the
single projected scalar equation.

The two simple real roots are strictly exterior,
approximately \(-0.02441701415\) and \(1.65991177650\).
In each case the corresponding actual \(W\) has five
distinct real roots with independent sign brackets
and the four other roots interior. All eleven
scalar labels are distinct and their original
cardinal numerators are nonzero. These are genuine
scalar projection solutions, not full fifth solutions:
the two remaining real \(\chi\)-controlled causal
reads and all sixth debts have not been paid here.

`SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log`
and `sha256sum -c MANIFEST.sha256`.
Set `RK_RESEARCH_DIR` for the pinned rational Gram
source if replaying outside the repository. Requires
Python 3, SymPy and python-flint.
