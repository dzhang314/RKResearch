# The seven-visible late third repeat has an exact nonfixed shadow

**Result.** In the late seven-visible real strict ordinary
ERK12 noninvariant-eighth chart with the protected flags
\((f_5,f_6;r,q)=(5,7;5,3)\), \(F_6=F_5+CF_5\), \(d\in U\),
\(bA=bY,\ (bA)_{18}\ne0\), \(\dim L_4=4,\ \dim L_5=5\),
and \(\dim E_8=17,\ E_8\ne\mathcal H\), suppose the missing
head at literal 15 repeats the third positive fixed failure's
clock. For its reflected clock \(v\), the fourth's reflected
clock \(w=Y_{14}\), the fifth's reflected clock \(u\), and
the shadow's reflected clock \(a\), necessarily
\[
             J[(w-X)X(X-a)(X-u)](v)=0 ,
\]
where \(J\) integrates from zero. The equation determines
\(a\) uniquely on each ordered triple \((u,v,w)\) of distinct
fixed interiors and all those values are nonfixed. There is
a necessary nonzero actual advancing read from the third
localized comparison into the fourth score fibre; if the
third is literal 13, it forces \(A_{14,13}\ne0\).
This includes both physical orders of fifth and shadow and
does not require the third failure to be at 13 for the
scalar conclusion.

In particular the entire third-repeat case is impossible
when the shadow clock is fixed, including the exact affine
square \(L=0\) subcase by the
[nonfixed shadow root theorem](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-nonfixed-shadow/README.md).
If the third is literal 13 and all five consecutive taps
14 through 19 are nonzero, there are six consecutive taps
from literal 13 through 19. Other new-head clocks or a
generic nonfixed shadow are not excluded here. The real
ordinary stage interval remains **19–21**.

Use true rooted grades (size minus one), actual
\(Y=I-C,\ h=2bYA-bY^2,\ g=hA\), and the notation of the
[literal-prefix theorem](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-literal-prefix/README.md):
\(j,m\) are the actual shadow and fifth failure in
\(\{16,17\}\), \(a=Y_j,\ u=Y_m,\ v=Y_{15},\ w=Y_{14}\).
Let \(b^*\) be the actual fixed-failure comparison row,
\(\Delta_P(b^*)=b^*P(Y)A-b^*(JP)(Y)\), \(s_0=g-g_jr_j\),
and \(\alpha=s_0(Y-uI)(Y-vI)\).
The original two genuine paid rows are
\[
\begin{aligned}
 P_3(X)&=X(X-a)(X-u),&
 \Delta_{P_3}(b^*)&=\lambda s_0(Y-vI),\\
 P_4(X)&=P_3(X)(X-\theta),&
 \Delta_{P_4}(b^*)&=k\alpha .
\end{aligned}
\]
The quartic is monic with exactly the displayed linear
quotient (no assumptions on \(\theta\)); its existence
and true grade cost use \(u\ne2a\), already proved in
the literal-prefix theorem. Both advancing scores are
supported through actual 14, and both vanish at the unit
and the fifth. The genuine rows concern the original
matrix, not a new ordinary tableau.

## 1. The same physical fourth partial read in both equations

Let \(j_3<14\) be the third positive fixed failure. Take
the actual localized fixed detector \(z_3\in\mathcal H\),
supported from \(j_3\) onward at its own clock and
with nonzero physical \(j_3\)-read. The
[reflected detector proof](../erk12-nineteen-neutral-reverse-failure-detector/README.md)
gives \(b^*z_3=\omega_{c_{j_3}}\ne0\), the true fixed ordinary
pool. If the missing head repeats that clock, all its
readings have reflected value \(v\), where \(v=Y_{j_3}\).
Hence both displayed primitive defects kill \(z_3\) by
their explicit factor \(Y-vI\). No true small rooted
grade is presumed for \(z_3\) itself.

The row \(b^*\) decomposes by its actual fixed clock
fibres. All score reads at the origin and first three
positive fixed failures are supported through \(j_3\),
so their advancing evaluations on \(z_3\) are zero by
strictness. Both \(P_3,P_4\) kill the literal unit and the
fifth's clock; thus the only remaining advancing part
for either identity is the **same** fourth-clock row
of the original score. Define its physical partial read
\[
 q_4=\sum_{i:\,Y_i=w} b_i^*(Az_3)_i .
\]
This sum includes any earlier members of that fibre
where the auxiliary score is nonzero. Therefore the
two exact equations, including every original tap, are
\[
                         P_i(w)q_4=\omega_{c_{j_3}} JP_i(v),
                                  \qquad i=3,4.                \tag{1}
\]
If \(a=w\), then \(P_3(w)=0\), giving \(JP_3(v)=0\).
This is impossible by the first fixed guard checked in
§2 for all ordered distinct \(u,v,w\). Otherwise
\(P_3(w)\ne0\), as \(w>0\) and \(w\ne u\).
Subtract \((w-\theta)\) times the \(i=3\) equation from
the \(i=4\) equation. The same physical read cancels
exactly; \(JP_4(v)=J[XP_3](v)-\theta JP_3(v)\).
Since the true fixed mass is nonzero, the necessary
scalar equation is \(w JP_3(v)-J[XP_3](v)=0\).
In particular no choice of a representative \(\theta\)
or a numerical stage order was introduced.

The scalar check below also proves \(JP_3(v)\ne0\) at the
unique candidate \(a\). Equation (1) then gives \(q_4\ne0\).
When \(j_3=13\), the only possible fourth score recipient
strictly later is the actual 14; the fourth comparison
supports no later coordinates, and all earlier advancing
reads vanish from the literal support of \(z_3\).
Thus \(q_4=b^*_{14}A_{14,13}(z_3)_{13}\), with the two
other factors nonzero. This is the stated literal edge
condition. A single-tap formula is not used for \(j_3<13\).

## 2. Exact finite receipt in the original characteristic-zero field

The reflected fixed interiors are the five roots of
\[
               D(X)=132X^5-330X^4+300X^3-120X^2+20X-1
\]
because \(D(1-X)=-D(X)\).
For clarity the first guard at \(a=w\) is the nonzero
polynomial \(3v^2-4(u+w)v+6uw\);
indeed \(JP_3(v)=v^2(3v^2-4(u+a)v+6au)/12\).
Clear the scalar gate by 60 and put
\[
 \begin{split}
 G(a)={}&wv^2[15v^2-20(a+u)v+30au]\\
        &-v^3[12v^2-15(a+u)v+20au].
 \end{split}
\]
This is exactly \(60(w JP_3(v)-J[XP_3](v))\).
Its affine coefficient \(G(1)-G(0)\ne0\) in all
orientations. Set \(a_*=-G(0)/(G(1)-G(0))\).
The [exact replay](replay.py) gives the nonzero products
in the four columns below, over all 60 ordered triples
of distinct roots at each split prime:
\[
\begin{array}{c|rrrr}
 \text{prime}
 &3v^2-4(u+w)v+6uw&G(1)-G(0)
 &a_*(a_*-1)D(a_*)&3v^2-4(u+a_*)v+6a_*u\\\hline
181&43&43&100&179\\
479&66&70&150&392 .
\end{array}
\]
These products certify nonzero values individually;
in particular both possible endpoints for the shadow
and all five fixed interior clocks are excluded. The
last guard is precisely the nonzero \(JP_3(v)\) at \(a_*\).

To transfer the checks, work in the splitting field
of \(D\) and localize its ring of integers at a prime
over either tested rational prime. The leading
coefficient 132 is a unit. All five original roots
are integral there and reduce to the five distinct
roots in the tested complete split, because the leading
coefficient and separability are retained. Thus the
three actual distinct yet not necessarily numerically
ordered roots reduce to one of the 60 tested ordered
triples. The affine coefficient is a unit, so the
rational expression defining \(a_*\) is valid after
reduction. An original zero of one of the guards would
reduce to a displayed impossible zero. The argument is
over the original real data with fixed algebraic clock
values, not from approximate real root assignments.

The exclusion for \(L=0\) now follows from the cited
nonfixed-shadow theorem: the exact square forces
\(p\) itself fixed and no nonfixed active shadow can
remain, while the actual late shadow has nonzero
corrected marked score. For \(L\ne0\) do not assume
that the resulting nonfixed shadow differs from \(p\);
only if it does does the same theorem additionally
force the affine root \(R(c_j)=0\).
