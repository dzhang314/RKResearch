# A two-contact square obstruction for distinct double-active old copies

This rules out the **distinct-late-clock, two-active-overlap,
local-\(D_2\) frame** for the
[fixed eight-old bank](../dirk13-two-free-copy-eight-bank/README.md).
It does not rule out other twenty-stage DIRK methods. In particular
it does not treat repeated late labels or two independent profiles
at one late label. The earlier
[seven-row prefix](../dirk14-eight-old-two-active-copies-seven-scalar/README.md)
does satisfy every claimed local condition and has a true scalar
attachment. It is not a full method.

## Precise physical scope

Use the original conventions of the
[two-active-copy frame](../dirk14-eight-old-two-active-copies-six-scalar/README.md).
There are twelve late stages with **distinct real labels** \(X=1-c\)
and nonzero individual weights. The three old active-copy labels are
\(1,a,b\), distinct, with \(a,b\ne0\), and old output weights are
supported on these copies. Exactly \(a,b\) are also live late labels.
The old three-copy decoder is regular with \(Z_7=BP_3\),
\(B=(X-1)(X-a)(X-b)\), in the literal fold, where \(P_d\) is the
space of real polynomials of degree at most \(d\). Require true
\(D_0=D_1=0\) and true \(D_2\) supported on the two shared late
rows with nonzero entries at each. Its actual transpose \(S\) has a
nonzero off-overlap part. These are assumptions on this frame,
not assumptions on all ordinary order-fourteen tableaux.

For a putative order-fourteen method the original weights pay
\(P_{13}\) exactly on \([0,1]\). The necessary frame derived in the
predecessor gives \(S\perp BP_6\), with \(BP_6\) denoting
actual evaluation on the late rows. On reversing and conjugating
only the twelve nonzero physical late weights, let \(A\) denote the
actual causal reverse matrix, \(s=S/w\), and \(s_a,s_b\) its actual
shared-row height values. At a non-overlap row with label \(v\), its
two overlap taps are \(s_v\ell_a(v),s_v\ell_b(v)\) for affine
\(\ell_a,\ell_b\). For every polynomial \(p\in P_5\), the action on
the **off-overlap taps** is
\[
  {\cal M}_{v,s}(p)=Jp(v)+s K(p)(v),\qquad
  Jp(v)=\int_0^v p(t)\,dt,\qquad
  K(p)=\sum_{j=0}^5[t^j]p\,T_j-\ell_a p(a)-\ell_b p(b).
\]
Here \(T_0=T_1=T_2=0\) and \(\deg T_j\le j-3\) for \(3\le j\le5\).
In particular \(K(P_4)\subseteq P_1\) and
\(K(P_5)\subseteq P_2\). The two **actual** marked actions off the
overlaps are \(As=sR_0\) and \(A(Xs)=sR_1\) with
\(\deg R_0\le1,\deg R_1\le2\).

These equations are necessary in the physical chart, not a
prescribed fit to four early rows: \(W_{10}\) contains the two
independent local axes and \(S\). Their clock pads span \(W_8\)
by the two original primitive contacts and diffuse support
bound in the predecessor. The off parts of \(W_9,W_{10}\) are
\(SP_1,S\), respectively. Applying the true transpose to these
spaces gives the overlap taps and both marked actions; the true
\(D_3,D_4,D_5\) give the scalar degrees. No centered choice for
the overlap rows or assertion \(N^\top(XD_2)=XS\) is used here.
An overlap that has not yet occurred just has a zero actual tap.
In particular this proof needs no fixed placement of the two
overlap rows among the proper off rows.

The first reverse row has \(X=0,A_{00}=0,s_0=0\): its two
first scalar equations give \(A_{00}=X\) and \(A_{00}X=X^2/2\).
There are nine further proper off labels. The **first three**
proper off heights cannot vanish. At the first, height zero
means just origin and self on the scalar tests; degree two is
impossible at \(v\ne0\). At the second, height zero gives exact
\(P_5\) integration on \(0,u,v\); the polynomial
\(t(v-t)(t-u)^2\) vanishes on the taps but has nonzero oriented
integral between \(0\) and \(v\), even if \(v<0\). At the third,
height zero and the two true marked actions force both previous
proper taps to be zero, by the two nonzero heights and their
distinct labels. Again the degree-two test on origin and self
fails. Beyond these first three contacts, no nonzero off-height
hypothesis is needed.

## A denominator-free square, before either new contact

Let \(C\) be the hull (monic product of linear factors) of the
previous off donor labels, including zero, and \(H\) the true
height interpolant there. We use this with \(\deg C=4\) and \(5\).
Define the following polynomials; \(V\) denotes the running
output label and \(t\) the input to \(J\) or \(K\):
\[
\begin{aligned}
 E&=JH,& F&=K(H)+\ell_a s_a+\ell_b s_b-R_0,\\
 b_0&=J(tH)-VE=-J^2H,&
 B_1&=K(tH)+\ell_a a s_a+\ell_b b s_b-R_1-VF,\\
 p&=JC,&q&=K(C).
\end{aligned}
\]
Then \(F\in P_1\), \(B_1\in P_2\). At every prior off label,
the original two marked actions and its scalar action on \(C\)
give three divisibilities:
\[
         E+HF=kC,\qquad b_0+HB_1=LC,\qquad p+Hq=RC,
\]
where \(k\) is constant and \(L,R\) are affine, by degrees.
The equality for \(C\) uses its zero off taps on each of those
physical rows.

At a candidate new proper off label \(v\notin C^{-1}(0)\) with
actual height \(s\), the off mark profile interpolants are
\(H+\vartheta C\) and \(tH+v\vartheta C\), where
\(\vartheta=(s-H(v))/C(v)\).
For the fifth proper contact these have degree at most five
and give the actual values on every allowed off donor.
For the fourth, the actual scalar hull
\((t-v)C(t)\) is degree five and has zero off action.
Consequently \(tH+\vartheta tC\) gives the same row value as
the lower-degree second interpolant just displayed.
In both cases the two actual marks give
\[
 b_0+s B_1=0,\qquad
 C(E+sF)+(s-H)(p+s q)=0
\]
at \(v\). Thus a solution, **also when \(B_1(v)=0\)**, requires
\[
\begin{aligned}
 0 &=C(E B_1-F b_0)B_1+(-b_0-H B_1)(p B_1-q b_0)\\
   &=C^2 Q,\qquad Q=k B_1^2-L(F+R)B_1+L^2 q .
\end{aligned}
\]
Write \(f=[V]F\), \(\alpha=1-f\). Integration by parts gives
\(\alpha J^2H=k C(R-F)+H(F^2-kq)\).
Substitute \(b_0=-J^2H\) in the identity for \(LC\).
The degree-at-most-two polynomial
\(\alpha B_1-F^2+kq\) vanishes at the first three distinct
proper off labels, where \(H\) is nonzero. Hence
\[
 \alpha B_1=F^2-kq,\qquad
 \alpha L=k(F-R),\qquad
 \boxed{kQ=(k B_1-FL)^2}.
\]
The final equality does not divide by \(\alpha\) or by a row
pivot. The correction to the square is
\(L[kB_1(F-R)+L(kq-F^2)]=0\).

## The \(k=0\) branch is impossible for a full signed rule

This works at either choice of \(C\). If \(k=0\),
\(JH+HF=0\) with \(H(0)=0,\ H\ne0\) forces
\(H=\eta V^d\) with \(1\le d\le4,\ \eta\ne0\) and
\(F=-V/(d+1)\): compare the lowest power first to get \(F(0)=0\),
then compare coefficients. On the previously paid off rows
\(\delta=s-\eta X^d\) is zero. Set \(\delta=0\) on the overlap
rows also. The first three off rows calibrate both affine and
quadratic target polynomials using their nonzero heights:
\[
\begin{aligned}
 R_0&=V/(d+1)+\eta K(t^d)+\ell_a s_a+\ell_b s_b,\\
 R_1&=V^2/(d+2)+\eta K(t^{d+1})+\ell_a a s_a+\ell_b b s_b .
\end{aligned}
\]
These calibrations use only the actual earlier actions and
remain valid at all later labels by the degree bounds.
The true equations then require, at any off row,
\(A\delta=V\delta/(d+1)\), \(A(X\delta)=V^2\delta/(d+2)\).
At the first possible nonzero \(\delta\), causality makes the
second equal to \(V\) times the first, a contradiction since
\(V\ne0\). Hence \(s=\eta X^d\) on **every** proper off row.
Now \(S\perp BP_6\) gives
\[
   0=\sum_{\mathrm{late}} w\,s\, B^2
     =\eta\int_0^1 X^d B(X)^2\,dX\ne0.
\]
Here \(B^2\in BP_6\) and \(X^d B^2\) has degree at most ten.
Every shared or old active label has zero \(B\), so this is
the original signed scalar quadrature on exactly its permitted
test degree. No positivity of any discrete weight is assumed.

## The fourth contact exhausts the fifth one

Before the fourth proper off row, \(\deg C=4\). Then
\(q=K(C)\in P_1\) and \(r=[V]R=1/5\) (compare the top degree of
\(JC+Hq=CR\)). We have \(k\ne0\) by the preceding argument.
If \(f=1\), the identity \(F^2=kq\) is impossible by degrees.
Hence \(\alpha\ne0\). Put \(P=FR-kq\). The constant term
of \(P\) is zero: compare the linear terms of \(E+HF=kC\) and
\(JC+Hq=CR\), using that \(C\) has a simple zero at zero and the
two integrals vanish to order at least two. At a paid fourth
proper off label \(w\), the square gives \(P(w)=0\).
If \(f=0\) then \(P\) is affine, so \(P\equiv0\).
In this case \(q=FR/k\), \(JC=(R/k)E\) and differentiation yields
\((1-r)E+(F-R)H=0\). The same monomial calculation just used
gives \(H=\eta V^3\). This contradicts the simple zero at zero
of \(E+HF=kC\). Thus \(f\ne0\) and
\[
                           P=fr\,V(V-w).
\]

For the update, put \(K_0=J(tC)-V JC,\ K_1=K(tC)-Vq\) and
\(D=(K_0+HK_1)/C\). It is a polynomial from the prior off
scalar actions. If \(q_1=[V]q\), integration by parts of
\(CR=JC+Hq\), together with the same three live contacts,
gives
\[
  K_1=\frac{q(F-R)+q_1B_1}{1+r},\qquad
  D=\frac{kq+q_1L-R^2}{1+r}.
\]
Indeed, \(K_0=-J^2C\), and
\((1+r)J^2C=C(R^2-kq-q_1L)+H(q(F-R)+q_1B_1)\).
Subtract this identity in the definition of \(D\);
the difference of the proposed and true \(K_1\) is
degree at most two and vanishes at the three live contacts.

Let \(\theta=(s_w-H(w))/C(w)\) be the *actual* update
at the fourth row. Its scalar hull gives \(D+\theta K_1=0\)
there, and its two marks give \(L+\theta B_1=0\) and
\(k+\theta(F+R)+\theta^2q=0\) there.
Using \(P(w)=0\) shows \(F(w)\ne0\): otherwise \(q(w)=B_1(w)=0\)
and then \(L(w)=R(w)=0\), contradicting \(k\ne0\).
Moreover \(\theta=-k/F(w)\). If \(F(w)\ne R(w)\) this follows
from \(L+\theta B_1=0\); if \(F(w)=R(w)\) the other mark
is \((k+\theta F(w))^2/k=0\). This covers a polar fourth row.
In particular \(k+\theta F\) and \(R+\theta q\) both vanish
at \(w\).

Pass to \(H_*=H+\theta C,\ C_*=(V-w)C\). With \(d_*=V-w\),
the literal polynomial update is
\[
\begin{aligned}
 F_*&=F+\theta q,& B_{1*}&=B_1+\theta K_1,\\
 d_* k_*&=k+\theta(F+R)+\theta^2q,&
 d_* L_*&=L+\theta(D+B_1)+\theta^2K_1.
\end{aligned}
\]
Expanding with the earned formulas for \(B_1,L,K_1,D\) gives
\[
 d_*(k_* B_{1*}-F_* L_*) =
 \frac{P}{1+r}\left[
 \frac{(k+\theta F)(1+r+\theta q_1)}{\alpha}
       +\theta(R+\theta q)\right].
\]
The bracket is affine, vanishes at \(w\), and has slope
\(k_*/\alpha\), since \(k_*=\theta(f+r+\theta q_1)\).
Thus
\[
                   k_* B_{1*}-F_* L_*
                   =\frac{k_* P}{\alpha(1+r)} .
\]
The new \(k_*\) cannot vanish for a full scheme by the monomial
argument. There is **no** division by the new affine slope
or by \(B_{1*}\). A fifth proper off row must kill the actual
square in the preceding section. This would force \(V=0\)
or \(V=w\), both collisions. The contradiction already occurs
before the four later candidate rows or any stronger top tests.

## Deterministic arithmetic replay

The written proof applies to the entire stated frame, not
to numerical samples. The first command independently
checks the symbolic square and the polynomial transfer:

    python3 -B identities.py

The second is an optional exact fixed-head specialization
against the published seven-row fixture (requires SymPy
and python-flint):

    python3 -B replay.py

It checks all actual scalar and marked equations through the
first four off rows in the cubic quotient, and obtains the
eliminant \(C_*^2 V^2(V-w)^2 A_0\) with \(4<A_0<5\).
Quotient-field division tests explicit Bézout units.
Run sha256sum -c SHA256SUMS to verify packet bytes.
