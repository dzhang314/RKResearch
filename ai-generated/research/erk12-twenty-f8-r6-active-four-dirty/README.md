# Global exclusion of an active four-clock old bank in the generic quartic splice

This is an analytic old-bank obstruction, **not** a bound on
all twenty-stage ERK methods. Keep the genuine forward source
spaces, eight live degree-eleven scalar sites with both endpoints,
physical signed folds and cubic reverse decoder of the
[quartic no-midpoint splice](../erk12-twenty-f8-r6-quartic/README.md).
The surviving case has a true **meanful rank-two** fourth-word
reverse span \(V\subset B_4\) **not containing**
\(S(Y)=Y^2(Y-1)^2\); the true combined span \(B_5\) is
[structurally forced](../erk12-twenty-f8-r6-prefixed-span-forced/README.md).

With both old endpoint evaluations literal, call their other
four slots *nonliteral*. The theorem excludes every guarded
old arrangement in which their four clocks are distinct and
at least one of the four actual products \(m_i d_i\) is
nonzero. Here \(m=(I_l-\nu I_1)D_R\) is the true forced
modified-primitive covector defined below, and
\(d=Lc-c^2/2\) is the actual old quadratic defect.
The moment equations then make all four products nonzero.
We do **not** require the modified-primitive weight at the
literal endpoint to be nonzero. The four distinct clocks
may include a repeated *literal endpoint label*, so an extra
nonliteral clock-one or clock-zero slot is covered. Signed
weights and exterior real sites are permitted. No positivity
or small numerical residual enters.

## The genuine old reads

Write \(L\) for the strict old primitive and
\(C=\operatorname{diag}(c)\) with \(c=L\mathbf1\).
The old decoder kernel is spanned by the true low defects
\(d,Cd,e=L(c^2)-c^3/3,f=Ld\).
In the active four-distinct case it is exactly
\(\langle d,Cd\rangle\).

For the first nonendpoint scalar reverse clock \(l\),
the earlier true paired-unary condition forces
\[
 V=\{\sigma\in B_4:
              I_l\sigma=\nu I_1\sigma\},\qquad
 \nu=\frac{G_5(l)N(0)}{G_5(1)(N(0)+N(1))},
\]
where \(N\) is the actual reverse nodal polynomial.
Since \(V\) is meanful the sum \(N(0)+N(1)\) is nonzero;
\(G_5(l)\ne0\) by live degree-eleven quadrature.
The necessary old functional \(m=(I_l-\nu I_1)D_R\)
pays every genuine old word through length four
against the same nominal functional. In particular
\[
 m c^j=\mu_j=(l^{j+1}-\nu)/(j+1)\quad(0\le j\le4),
 \qquad mK=mCK=mLK=0.
\]
These last vanishings come from applying the true
degree-four permissible prefixes to the low defects,
not from a signed moment proxy. Thus \(m d=mCd=mC^2d=0\).
Moreover \(mL\) pays the actual pure primitive words:
\[
 (mL)c^j=\mu_{j+1}/(j+1)\quad(0\le j\le3).
\]
Write \(b_R\) for the literal old row at clock one.
Its true fourth endpoint words imply \(b_R K=0\) and
\(b_R c^j=1/(j+1)\) for \(j=0,1,2,3\).

The two literal endpoint coordinates of all members of
\(K\) are zero. On the four distinct nonliteral clocks
the three zero moments of \(m_i d_i\) therefore force the
single barycentric line \(m_i d_i=q/D_{\mathrm{old}}'(c_i)\),
where \(q\ne0\) and \(D_{\mathrm{old}}\) is the monic nodal
polynomial on the four nonliteral labels. Hence both
\(m_i,d_i\) there are nonzero. Since both actual covectors
\(b_R,mL\) annihilate \(d,Cd\), their ratios to \(m_i\)
on these four slots are affine:
\[
 (b_R)_i/m_i=a+b c_i,\qquad
 (mL)_i/m_i=\bar a+\bar b c_i.
\]
This is interpolation on the four-node barycentric line:
the two tests against \(1,Y\) leave exactly the affine
space. The initial physical origin must be the literal
origin, since otherwise its nonliteral quadratic
defect would be zero, contrary to activity.

Put \(m_1=m_{\mathrm{lit},1}\), the value on the
*designated literal old stage*, not the sum of
all entries at clock one. Then the original three
literal endpoint moments, using its zero self
coefficient, are
\[
 a(\mu_j-m_1)+b(\mu_{j+1}-m_1)=1/(j+1),\quad j=1,2,3.
\]
This remains correct if a nonliteral clock repeats one
of the endpoints.

## The literal endpoint cannot precede the final dirty row

For every dirty row after the literal endpoint, its
\(b_R\) coefficient is zero, so \(a+b c_i=0\).
Two such rows at distinct dirty clocks would make
the entire affine ratio zero, contrary to the nonzero
degree-one old endpoint moment. If exactly one dirty
row follows, at clock \(z\), the true \(mL\) coefficient
at that final chronological row is also zero by strictness.
Both affine ratios therefore vanish at \(z\); because
\(a+bY\) is not identically zero, they are proportional.
The actual covectors \(mL\) and \(\beta b_R\) then differ
only on the two literal slots. Their pure moment
identities give, for \(j=1,2,3\),
\[
     \mu_{j+1}=\beta+(j+1)\gamma .
\]
Thus \(\mu_2-2\mu_3+\mu_4=0\), which is exactly
\(\nu=30I_lS\). This would put \(S\) in the **actual**
forced plane, contrary to the genuinely generic
case. Hence the literal endpoint must be last.
This argument had no affine inversion or dirty
nonzero-clock assumption.

## Both denominator branches at a last literal endpoint

Put \(p=\mu_1-\mu_2,q=\mu_2-\mu_3,r=\mu_3-\mu_4\).
Taking successive differences yields
\(p a+q b=1/6,\ q a+r b=1/12\). If
\(\Delta=pr-q^2=0\), the first row cannot vanish
since its right side is nonzero, and the consistent
second row would be half of the first. In particular
\(p-2q=0\), but
\(p-2q=l^2(l-1)^2/2\ne0\). Thus \(\Delta\ne0\).

At a last literal endpoint, \((mL)_{\mathrm{lit},1}=0\).
Put \(A,B,C_*,D=(\mu_1-m_1,\ldots,\mu_4-m_1)\);
the subscript on \(C_*\) distinguishes it from the
clock operator. The true \(mL\) moments demand
\[
 \det\begin{pmatrix}
 A&B&\mu_2/2\\ B&C_*&\mu_3/3\\ C_*&D&\mu_4/4
 \end{pmatrix}=0 .
\]
When \(a+b\ne0\), solve the original endpoint equation
for \(m_1=(a\mu_1+b\mu_2-1/2)/(a+b)\). The above
determinant is then identically \((l-1)\Delta m_1\),
forcing \(m_1=0\). Its exact solved expression gives
\(3l^5-5l^4+(5l-3)\nu=0\).
If \(a+b=0\), the original equations instead require
\(2p-3q=0,\ p-2r=0\). The first fixes
\(\nu=l^2(9l^2-20l+12)\); the second after substitution
is \(l^2(l-1)^2(4l-3)/10=0\).
The only admissible pair is \(l=3/4,\nu=297/256\).
At this pair the same \(mL\) determinant (with \(m_1\)
left arbitrary) is \(-81m_1/2097152\).
So \(m_1=0\) also in this singular affine branch.

In both cases
\[
                  \nu=l^4(5-3l)/(5l-3).
\]
Here \(l=3/5\) did not get divided away: its
substitution in the original equation
\(3l^5-5l^4+(5l-3)\nu=0\) is nonzero.
The vanishing \(m_1\) is a consequence, not an
exclusion of a supposedly active endpoint. Activity
was imposed on **nonliteral** products only.

After substitution, the true first two \(mL\) rows
give
\[
 \begin{split}
 AC_*-B^2&=2l^6(l-1)^4/(5l-3)^2\ne0,\\
 \bar a&=l(l+1)/(6(l-1)^2),\qquad
 \bar b=(l-3)(3l-1)/(12(l-1)^2).
 \end{split}
\]
The last dirty coefficient of \(mL\) is \(m_1(b_R)_z=0\),
hence \(\bar a+\bar b z=0\).
At \(l=3,1/3\) the slope is zero but the intercept is
not, contradiction. Otherwise the last dirty clock is
\[
                    z=-2l(l+1)/[(l-3)(3l-1)].
\]

## The actual early residual forces colliding dirty clocks

Use chronological nonliteral clock order \(u,v,w,z\).
If the first three are nonzero, at the first dirty
clock \(u\), \(d(u)=-u^2/2\); the first nonzero-clock tap
at \(v\) is fixed by \(Lc\). The actual identities
\(e=E(c)d,\ f=F(c)d\) have affine \(E,F\)
fixed by \(u,v\). At \(w\), its two chronological
nonzero-clock taps are forced by \(Lc,L(c^2)\),
so the \(Ld\) residual is a genuine third read.

The exact factorization used in the replay is
especially small: define
\[
 {\cal T}(w,z)=
   w\{2(Az-B)(C_*z-D)-3(Bz-C_*)^2\}
       +(Bz-C_*)(C_*z-D).
\]
The actual \(Ld\) residual is \({\cal T}(w,z)\)
times the nonzero factor
\(-u w(u-w)(v-w)/(12N_vN_w)\).
Here \(N_i\) is the pairing of
\(\prod_{j\ne i}(Y-c_j)\) with the moments \(A,B,C_*,D\).
It is \(c_i m_iD_{\mathrm{old}}'(c_i)\) by the true moment
equations, so \(N_v,N_w\ne0\) in the stated case.
This numerator calculation does not substitute the
nominal \(Ld\) of a different stage.
After the forced \(\nu,z\) are substituted,
\[
 {\cal T}(w,z)=
  \frac{12l^7(l-1)^6}{(l-3)(3l-1)(5l-3)^2}\,(w-z).
\]
Its coefficient is guarded nonzero. Thus \(w=z\),
contrary to the four distinct dirty clocks.
The formula still applies if the last dirty clock
\(z\) is zero, since none of its divisions uses \(z\).

## Internal-zero chronology

A nonliteral zero cannot come first: before any nonzero
clock it would have \(d=0\). There is at most one
nonliteral zero on this branch.
If the third dirty clock \(w=0\), normalize its actual
two predecessor taps by the live \(d(w)\), giving
moments \(1,E(0),F(0)\) on those taps. Their third
residual has the same factor \({\cal T}(0,z)\)
times a nonzero factor, as checked literally without
dividing by \(w\). This again forces \(0=z\),
a forbidden repeated dirty clock.

If \(v=0\) is the second dirty clock, the true
\(e/d,f/d\) at \(u,0\) give \(E(Y)=u-Y/3\),
\(F(Y)=(Y-u)/2\) (here \(d(0)\ne0\)).
The next clock \(w\ne0\) has only one earlier nonzero
clock \(u\), so its actual \(L(c^2)\) condition forces
\(d(w)=w^2-3uw/2\).
Together with the actual barycentric ratio of \(d(w)\)
to \(d(u)\) this gives
\(3u(Bz-C_*)-2(C_*z-D)=0\).
The factor \(Bz-C_*\) is checked nonzero under
the above \(l\)-guards, and this forces \(u=(l+1)/4\).

This nonliteral zero has already used the unique
repeat among the two endpoints and four distinct
nonliteral labels. Thus \(u,z\) are both nonendpoint
scalar sites. Use the actual Jacobi mesh
\(N(Y)=(Y-\tau)G_5(Y)+\epsilon G_4(Y)\).
The known first site \(l\) gives
\(\tau=l+\epsilon G_4(l)/G_5(l)\); the forced \(\nu\)
then gives an affine equation in \(\epsilon\).
The gcd of the original two cleared coefficient
and right-side numerators is \(l(l-1)\), so there
is no lost nonendpoint pole branch. Substitute
that unique \(\epsilon\) in \(N(u),N(z)\).
The exact original two numerators have degrees 15
and 22 and **gcd 1**, excluding any simultaneous
root. Neither a real positive mesh assumption nor
a finite-place sample is used for this elimination.

These results exhaust active four-distinct nonliteral
slots. They do not yet cover repeated **nonliteral**
clocks or the case where all four dirty products
vanish. No full real order-twelve bound is inferred.

## Replay

Run **SYMPY_GROUND_TYPES=flint python3 -B identities.py**
with SymPy installed, then **sha256sum -c MANIFEST.sha256**.
This verifies the exact actual early-row factor, affine
exceptional pairs, determinant, endpoint-order relation,
internal-zero specialization and original polynomial gcd.
