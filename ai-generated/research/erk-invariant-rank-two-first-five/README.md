# An invariant cubic two-space with its quadratic square cannot enter a quartic three-space

**Reusable result.** Consider a strict explicit tableau
over a characteristic-zero field, with at least five
physical stages. Use true grade (rooted size minus one),
genuine pure numerical spaces \(F_g\), and
\[
              c=A\mathbf1,\qquad C=\operatorname{diag}(c),
              \qquad d=Ac-c^2/2.
\]
If \(\dim F_3=2,\ \dim F_4=3,\ CF_3\subset F_3\), and
\(d^2\in F_3\), then one of its first five actual padded
rows is a duplicate of an earlier row.
This statement is only about actual rooted profiles and
strict matrix rows; it does not require ordinary order.

**Width-nineteen consequence.** In the original real
ERK12 protected full-spread \(r=4,q=3\) chart of the
[terminal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md),
including \((f_5,f_6)=(5,7)\),
\(F_6=F_5+CF_5\), and genuine
\((\dim L_4,\dim L_5)=(4,5)\), there is no case
with \(Ad\in U\), where \(U\) is the invariant
pure core. In particular every remaining nonneutral
four/three case uses the true escaping \(w=Ad\),
so the independent complementary cubics apply.
This does not close the escaping branch.

## 1. Common literal data

Assume there is no duplicate among the first five
rows. If \(\theta=c_2=0\), the second row is the
origin duplicate, so \(\theta\ne0\).
Write \(d_2=-\theta^2/2\ne0\) and \(v=Ad\);
then \(v_2=0\), and \(d_1=v_1=0\).
We use only the genuinely graded inclusions
\[
        d\in F_2,\quad d,Cd,v,\ Ac^2-c^3/3\in F_3,\quad
        d^2,\ AF_3,\ Ac^3-c^4/4\ \subset F_4.
\]
Here the last inclusion for columns means membership
of each listed object. Powers are pointwise.
These follow from rooted extension and multiplication
and the scalar primitive model; no order identity on
\(b\) is invoked.

An invariant two-space for the actual diagonal
\(C\) decomposes into its numerical clock pieces
by finite interpolation. Thus either \(d\) occupies
two distinct clocks, or it occupies just \(\theta\).
In the latter case \(v\) cannot be proportional to
\(d\): its actual second read would force \(v=0\),
then \(A_{32}=0\) and \(d_3=-c_3^2/2\).
With \(d\) on \(\theta\), this gives either the
origin (\(c_3=0\)) or row2 (\(c_3=\theta\)) as a
literal duplicate. Hence \(F_3=\langle d,v\rangle\)
when \(d\) has one clock. Its spectrum then either
consists of two separate one-dimensional clock
pieces or is entirely at \(\theta\).
These are the three exhaustive cases below.
Whenever the numerical \(c_i\) and all taps in
columns \(2,\ldots,i-1\) match a padded earlier row,
column 1 also matches by the actual row sum.

## 2. Two dirty clocks of \(d\)

Now \(d,Cd\) span \(F_3\), with one line at
each of two clocks. Since \(d^2\in F_3\), the
nonzero amplitudes of \(d\) are constant on
each support block. Thus \(F_3\) is spanned by
the two literal support indicators. The
physical3 read must be dirty at the other
clock \(t=c_3\ne\theta\): at \(\theta\) its
\(v\)-read would be zero (as on row2), and
if \(d_3=0\) its \(v\)-read would also be zero.
In either case \(A_{32}=0\); then \(d_3=-c_3^2/2\)
gives row2 or origin. The clock \(t=0\)
is allowed in the surviving physical3 entrance.
Write \(d_3\ne0\) for its actual amplitude.

If physical4 is dirty, compare with its
earlier prototype 2 or 3. Its \(d,v\), and
true cubic primitive defect reads agree,
so the differences of \(Ac,Ac^2,Ad\)
are zero on the two columns 2 and 3.
For \(t\ne0\), the two scalar moments at
\(\theta,t\) are invertible; for \(t=0\),
the first scalar moment kills the
\(\theta\)-tap and then the \(Ad\) difference
kills the \(t\)-tap. This is a duplicate.
The same calculation versus the origin
excludes \(d_4=0,c_4=0\).
Thus physical4 is outside the two dirty
support blocks and has \(r=c_4\ne0\).
Its \(Ad\)-read is zero, and a zero \(A_{43}\)
would also force \(A_{42}=0\), impossible
from the true quadratic primitive.
The true \(z=A I_t\in F_4\), for the second
dirty indicator \(I_t\), is therefore nonzero
at physical4, outside \(F_3\), and
\(F_4=F_3+\mathbb F z\).
In particular the true quartic primitive
defect is a member of \(F_3+\mathbb F z\)
with coefficient \(\lambda\) on \(z\).

Set \(k=d_3/d_2\ne0\) and \(m_j=t^j-k\theta^j\).
At physical4, \(A_{42}=-k A_{43}\).
The actual quadratic, cubic, and quartic
primitive equations there have right
sides with no \(F_3\) read. Consequently
\[
         m_1\ne0,\qquad m_2=(2r/3)m_1,\qquad
                       m_3-\lambda=(r^2/2)m_1 .
\]
At physical5 with \(d_5=0\) one also has
\(A_{52}=-k A_{53}\).
Use \(S=c_5/r\),
\(X=m_1 A_{53}/r^2,\ Y=r A_{54}/r^2\).
Since \(z_5=A_{53}\) (physical4 is
not a dirty donor), the three genuine
primitive equations become
\[
        X+Y=S^2/2,\quad (2/3)X+Y=S^3/3,\quad
                      (1/2)X+Y=S^4/4.
\]
They give \(S^2(S-1)^2=0\).
For \(S=0\) the taps are all zero,
and for \(S=1\) \(Y=0\) and the
two early taps match row4.
Both are duplicates.
If physical5 is dirty, compare with
its earlier same-clock prototype.
The \(Ad\) difference again gives the
ratio \(-k\) for the changes in
columns 2 and 3. The two equal
scalar primitive reads give
\(m_1\Delta A_{53}+r A_{54}=0\) and
\(m_2\Delta A_{53}+r^2 A_{54}=0\).
Their determinant is nonzero since
\(m_2/m_1=2r/3\ne r\).
This again gives a duplicate.
No distinctness of \(r\) from the
two dirty **numerical** clocks was used.

## 3. Single-clock \(d\) and a distinct \(v\)-clock

The local \(d\)-line at \(\theta\)
again has constant nonzero amplitude
by \(d^2\in F_3\).
The \(\theta\)-part of \(v\) vanishes
by the physical2 read and the one
dimension there.
Thus a physical3 at \(\theta\) gives
\(v_3=A_{32}d_2=0\) and duplicates row2.
A physical3 at zero would have \(d_3=0\),
then \(A_{32}=0\) by \(Ac_3=0\),
so would duplicate the origin.
Hence \(t=c_3\ne0,\theta,\ d_3=0\),
and \(v_3=-\theta t^2/4\ne0\).
The second clock of \(F_3\) is \(t\).
The true cubic primitive is
\[
     Ac^2=c^3/3+(2\theta/3)d+\beta v,\qquad
                    \beta=(4t-6\theta)/(3\theta).
\]
This is its exact physical2 and 3
calibration in \(F_3=\langle d,v\rangle\).

If \(A_{43}=0\), a dirty physical4
has \(A_{42}=0\) by the true quadratic
primitive and duplicates row2.
If \(d_4=0\), the true quadratic and
cubic primitives with \(A_{43}=0\) give
\(c_4^2(c_4-t)=0\) (substitute
\(A_{42}=c_4^2/(2\theta)\) and
\(v_4=d_2 A_{42}\)).
Both values are literal duplicates.
Thus \(A_{43}\ne0\).
A dirty physical4 would have \(v_4=0\)
and hence \(A_{42}=0\); its quadratic
equation would force \(t A_{43}=0\).
So \(d_4=0\).
The two calibrated primitives give
\(A_{43}=c_4^2(c_4-t)/t^2\);
thus \(c_4\ne0,t\), and \(v_4=0\).
In particular \(A_{42}=0\), so the
two genuine scalar equations on
\(A_{43}\) force \(r=c_4=3t/2\).
The true \(z=Av\) has \(z_4=v_3 A_{43}\ne0\),
while \(F_3\) vanishes there.
So \(F_4=\langle d,v,z\rangle\).
The quartic coefficient of \(z\)
calibrated at physical4 satisfies
\(\lambda v_3=t^3-tr^2/2=-t^3/8\).

A dirty physical5 has \(v_5=0\),
\(A_{52}=0\) since \(d_3=d_4=0\),
and the two scalar primitives with
zero right sides force both taps at
\(t,r\) zero. This duplicates row2.
With \(d_5=0\), put \(S=c_5/t,\ V=v_5/v_3\),
\(X=A_{53}/t,\ Y=r A_{54}/t^2\).
The only earlier dirty coefficient gives
\(\theta A_{52}/t^2=V/2\).
Using the genuine cubic calibration
and the genuine quartic coefficient
of \(v\) from row3
(\(\beta_4 v_3/t^4=\theta^2/(2t^2)-1/4\)),
the three scalar equations are
\[
 \begin{aligned}
 X+Y&=(S^2-V)/2,\\
 Y&=\bigl(S^2(2S-3)+V\bigr)/3,\\
 (9/8)X+(9/4)Y&=(S^4-V)/4 .
 \end{aligned}
\]
The factor \(9/8\) uses exactly
\(z_5=v_3 A_{53}\) and \(\lambda v_3=-t^3/8\).
If \(V=0\), this gives
\(S^2(2S-3)^2=0\), whose taps are
the origin or row4. If \(V\ne0\),
the clock is \(t\), so \(S=1\).
The quartic equation becomes
\(3(1-V)/16=(1-V)/4\); hence \(V=1\).
Then both \(X,Y\) are zero and the
earlier tap agrees with row3.
This is a duplicate in every case.

## 4. Both cubic directions on one clock

Now everything in \(F_3\) is on
\(\theta\). If \(c_3\ne\theta\),
then \(d_3=v_3=0\) and hence \(A_{32}=0\)
and \(c_3=0\), duplicating the origin.
So \(c_3=\theta\); \(A_{32}\ne0\)
or it would duplicate row2.
In particular \(d_3\ne d_2\) and
\[
           v_3=-(\theta/2)(d_3-d_2)\ne0 .
\]
The actual \(d^2\) and cubic primitive
calibrations at rows2 and 3 give
\[
        d^2=d_2 d+(\theta d_3/d_2)v,\qquad
        Ac^2=c^3/3+(2\theta/3)d-(2/3)v .
\]
At a physical4 of clock \(\theta\),
the literal earlier donors all have
clock \(\theta\) or zero, so the
cubic relation gives
\(v_4=-(\theta/2)(d_4-d_2)\).
Substituting into \(d^2\) gives
\((d_4-d_2)(d_4-d_3)=0\).
The \(Ac,Ad\) reads on the two equal-clock
donors have independent within-group
amplitudes \(d_2,d_3\).
Thus their individual taps are uniquely
those of row2 or row3.
If physical4 has clock zero, its
\(d,v\) values are zero and the same
two equations force zero taps.
Both branches are duplicates.
Consequently physical4 has
\(r\ne0,\theta,\ d_4=v_4=0\).
The genuine quadratic and cubic
equations to the \(\theta\) donors
give \(r=3\theta/2\).
Both their total tap is nonzero and
their \(d\)-weighted tap is zero,
so \(A_{43}\ne0\).
The actual \(z=Av\) has nonzero
physical4 read, and
\(F_4=\langle d,v,z\rangle\).

The true quartic primitive, calibrated
on literal \(2,3,4\), is
\[
                Ac^3=c^4/4+(\theta^2/2)d-\theta v+z/2 .
\]
For the last coefficient,
\(z_4=v_3 A_{43}=d_2r^2/4\)
by the zero \(Ad\)-read and known
total tap at physical4. The quartic
difference there is \(-\theta^2 r^2/16\);
the quotient is \(1/2\).
For physical5 put
\(H=A_{52}+A_{53},\ Z=A_{54}\),
\(D=d_5,\ V=v_5\).
The exact \(Ad\)-read gives
\(z_5=v_3 A_{53}=(\theta d_2/2)H-(\theta/2)V\).
Substitution into the quartic yields
\[
       (9/8)\theta^3 H+r^3 Z
                 =c_5^4/4+(\theta^2/2)D-(5\theta/4)V .
\]
If \(c_5\ne\theta\) then \(D=V=0\).
The quadratic and cubic group totals
and this last equation are the
same normalized honest equations
as in §3, with \(t\) there replaced
by \(\theta\) and \(V=0\).
Thus \(c_5=0\) or \(r\), \(Z=0\),
and the original \(Ad\)-read uniquely
determines the pair of equal-clock
taps as in the origin or row4.
If \(c_5=\theta\), subtract the
appropriately marked genuine
quadratic equation from the cubic
and quartic. The cubic gives
\[
       V+(\theta/2)(D-d_2)=-(3/2)r(r-\theta) Z .
\]
The quartic gives
\[
      \bigl(r^3-(9/8)\theta^2r\bigr) Z
                  =-(5\theta/4)\bigl(V+(\theta/2)(D-d_2)\bigr).
\]
For \(r=3\theta/2\) these give
\((9\theta^3/32)Z=0\).
Thus \(Z=0\), the paid \(d^2\)
identity forces \(D=d_2\) or \(d_3\),
and the genuine \(Ac,Ad\) reads
give exactly the row2 or row3
taps, as above.
This concludes all three cases.

## 5. The real protected nonescaping consequence

Retain the original width-nineteen full-spread
flags in the statement, and the real established
[width-eighteen floor](../erk12-eighteen-real-coverage-join/PROOF.md).
A literal padded duplicate can be deleted:
redirect its later inputs and sum its weight
into the earlier equal row; true extension
and products give exact retained profiles
and elementary weights. Thus such a pair
is impossible here.

Use the terminal ledger's genuine \(f_4=3\)
and \(F_6=U+wP_3(C)\), \(\dim U=3\),
with at least six effective head labels.
The true grade-two \(d\) belongs to \(U\):
four genuine clock marks through grade six
would overflow any nonzero head polynomial
on those labels. Likewise any grade-three
head polynomial is constant modulo \(U\)
by its three paid marks.
One has \(f_3\ge2\): otherwise
\(Cd,Ad\) are multiples of \(d\);
\(Ad\) then vanishes by row2,
and \(d\) is supported on \(\theta\),
giving the first-three duplicate of §1.

Suppose \(Ad\in U\) but \(F_3\not\subset U\).
Its constant head and first mark give
two independent classes in \(F_6/U\).
Then \(F_4\cap U\) is just the
nonzero \(d\)-line. In particular
\(Cd,Ad\in\mathbb F d\), again the
same first-three impossibility.
Thus \(F_3\subset U\).

The choice \(F_4=U\) is impossible
by the
[actual invariant-intermediate Hermite lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
with \(n=4,\ V=F_4\).
Its genuine scalar primitives have
degree at most three before advancing.
It forces \(f_4-f_3\ge2\) over real
ordinary order at least five, contrary
to \(f_4=3,\ f_3\ge2\).
This application is to the generic
lemma, not to the referenced
width-eighteen ghost hypotheses.

Therefore \(F_4\) escapes \(U\), so
\(\dim(F_4\cap U)\le2\).
With \(F_3\subset U\) this forces
\(F_4\cap U=F_3\) and \(f_3=2\).
Since \(C F_3\subset F_4\) is genuine
and \(U\) invariant, \(C F_3\subset F_3\).
Thus \(d\) sees at most two clocks.
The genuine \(d^2\in F_4\) is supported
on the same at most two.
Its head polynomial has degree at
most one by two true marks through
grade six; vanishing at all the
other effective labels forces it
zero. Hence \(d^2\in F_4\cap U=F_3\).
This earns exactly the hypotheses
of the reusable first-five theorem,
whose duplicate contradicts the floor.
No complementarity assumption on
a marker, no coupling sign, and no
other stage weight premise was used
to exclude this nonescaping branch.

[replay.py](replay.py) independently checks
the scalar contact and all three last
specializations exactly over the rationals.
The full written proof is separate
from that arithmetic; no native Lean
or complete width-nineteen theorem
is asserted.
