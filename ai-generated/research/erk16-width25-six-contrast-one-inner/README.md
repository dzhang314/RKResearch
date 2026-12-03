# Six genuine physical contrasts after fifteen seeds: one masked inner stop

Consider a strictly explicit original width-25 ordinary
order-sixteen tableau with \(f_8=10,\ f_7\le8,\ f_5=5,\ f_6=6\),
positive fifth fit rank and blind rank three. If there are
at least eight numerical seed labels and exactly **six
numerical contrasts** for the actual quartic generator,
then this chart is impossible over every field of
characteristic zero and also every field of characteristic
103. It does not exclude the exactly-seven seed branch
without its own chronological guards, or address other
paid characteristics. No unrestricted width-25 result
is asserted.

## 1. The original outer and single inner equations

The
[full-eighth lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md),
Sections 1–4, supplies the full original grade-eight
annihilator and the actual grade-four quartic/tertiary
pair, as well as the entire rank-three compensated blind
carrier in \(F_4\). From the seed count there are at least
fifteen physical seed rows, and from six numerical
contrasts at least six original physical contrast rows.
Thus \(15+3+6+1=25\) exhausts the disjoint physical roles
including the terminal. In particular there are exactly
fifteen seed rows and exactly six distinct physical
contrasts, and the origin cannot be an unassigned dead
coordinate. If it is a seed but not a contrast, purity
forces \(q(0)=0\); the original first and second masked
grade-four ports then give the
[paid cubic origin veto](../erk16-paid-physical-weak-ingress/README.md),
Section 4. Hence the origin is the first physical
contrast and its clock is zero.

Let \(u,a,z\) be the first, second and last of the five
nonzero distinct contrast clocks, in their physical
chronology. All avoid one, and no pair is the same.
With \(q(X)=Q_\ast(1-X)\), the two true forward masks
\(X,X^2\) at \(u\) and the true reverse masks at \(z\)
are exactly the four outer equations
\[
 I_{0,u}(Xq)=I_{0,u}(X^2q)=0,\qquad
 I_{z,1}((1-X)q)=I_{z,1}((1-X)^2q)=0.
\]
The compensated grade-four column also gives the actual
single forward inner equation
\[
                         I_{0,a}(X(X-u)q)=0 .
\]
The multiplier kills the only earlier supported contrast
clocks \(0,u\); the terminal is later. The correction is
in \(F_7\), zero at the actual receiving contrast.
These are the same physical ports as the
[original fourth-mask derivation](../erk16-paid-reflected-rank-two-fourth-mask/README.md),
independent of the label count.

Let \(Z\) be the monic quintic of the **five nonzero
numerical** labels. The true signed contrast moment law
with multipliers \(XZ X^j,\ 0\le j\le4\), gives
\[
                     I_{0,1}(X(1-X)qZX^j)=0 .
\]
The maximum multiplier degree is ten. The two original
separate budgets are \(4+10+2=16,\ 3+10+3=16\). There
are five such equations, not six. Put \(v=1-z\) and
\(Z_3=Z/((X-u)(X-z))\). The original normalized outer
matrix \(M\) gives \(Mq=0\); the five moments give the
\(5\)-by-\(4\) Hankel equation \(H(q)Z_3=0\) with
\[
 H(q)_{j,k}=\sum_i q_i\left(\beta_{i+j+k+2}
      -(u+z)\beta_{i+j+k+1}+uz\beta_{i+j+k}\right),\qquad
 \beta_r=\frac1{(r+2)(r+3)}.
\]
Here \(\max r=13\), so the denominators are paid.

## 2. One exact integer projection supplies integral parameters

Form the signed outer cofactors \(C\) of \(M\), divided
exactly by the common polynomial \(uv\). At rank four
\(C\) spans the actual \(q\)-line; below rank four it
vanishes. Thus all five four-row minors of \(H(C)\)
vanish at a solution. Take their sums with weights
\((k+1)^j\), for \(j=2,3,5,7\) in lexicographic row
order. The fixed-degree-28 resultant in \(v\) of sums
2 and 3 vanishes at \(u\), including at finite
specializations with degree loss. The coefficient
scalings in the exact integer computation are paid.

Its whole integer polynomial \(R\) is recovered from
the degree bound \(2\cdot28^2=1568\) by 1569 exact
samples and two extra evaluations. If only one input's
degree drops in a sample, the correct other leading
coefficient power multiplies the ordinary resultant;
if both drop the nominal determinant is zero. The
result is degree 1120 and exactly divisible by
\((X-1)^{64}\). For \(R_\ast=R/(X-1)^{64}\) the
leading coefficient, value at zero and value at one
are respectively \(39,44,29\) modulo 103. In
characteristic zero \(u\) is a root of \(R_\ast\) since
\(u\ne1\). The reflected outer and global equations
give exactly the same condition on \(v\) (the weight
\(X(1-X)\) is symmetric, and the scalar test span is
preserved). Thus both parameters are algebraic and
integral at any place over 103, and neither reduces to
zero or one. The integer exact outer projection is
used only for this arithmetic control of the place;
we do not claim an exact characteristic-zero hull
factorization from the modular inner calculation.

## 3. Projective inner stop and the direct good-prime obstruction

For a polynomial vector \(q\), let \(I(q,u;t)\) be
the degree-at-most-three quotient of the polynomial
\(I_{0,t}(X(X-u)q)\) by the monic polynomial
\(t^2(t-u)^2\). Its coefficients depend linearly on
\(q\) and polynomially on \(u\), with paid denominators.
When \(Mq=0\) the division is exact: the primitive
and derivative vanish at both \(0\) and \(u\),
and \(u\ne0\). The actual \(a\) is a root of \(Z_3\)
distinct from \(0,u\), so it is also a root of
\(I(q,u;t)\). Consequently the **homogeneous**
resultant of these two nominal cubics vanishes.

Over \(\mathbb F_{103}\), for the outer cofactor
\(C\) take the signed column cofactors of the first
three rows of \(H(C)\) as a formal cubic \(V_3\).
If they are nonzero and the outer cofactor is
nonzero, \(V_3\) is proportional to the actual
\(Z_3\), because its three rows have rank three.
If either cofactor collapses, the same cubic
resultant is zero automatically. The fixed-degree
cubic determinant therefore vanishes everywhere
a solution can reduce. The replay confirms that
both symbolic input cubics have generic degree
three at 103, so the polynomial resultant is
exactly that fixed determinant at every
specialization, even at a shared point at infinity.

Take the modular resultants of the first basic
minor sum against the other three, and also against
this inner determinant, in each variable. Their
gcd cuts both axes down to
\[
               (X-1)^{64}\bigl((8X-5)T(X)\bigr)^{16},
\]
up to a unit, with \(T\) the sextic from the
[prior split projective calculation](../erk16-weak-five-quartic-split-projective/README.md).
Both parameters avoid one, so the modular list is
the seven distinct hull nodes \(19,32,36,59,64,65,68\).
At all 49 ordered pairs the **original** outer and
five global equations already have no geometric
projective solution: 42 rank-four outer matrices
give full Hankel rank on their \(q\)-line, and on
the seven outer-kernel projective lines the five
Hankel minors have gcd one in the affine chart
with a separate nonzero minor at infinity.
This checks also the pairs \((36,68),(68,36)\)
where the distinct outer clocks could collide
after reduction. Thus the input is impossible
directly over every field of characteristic 103.

Over characteristic zero, fix projective coordinates
of \(q,Z_3\) and pass to an algebraic solution in
some number field by the weak Nullstellensatz:
the polynomial system comprises \(Mq=0,\ H(q)Z_3=0\)
and the homogeneous inner resultant. At a place
over 103 the two parameters are integral and avoid
both forbidden residues by Section 2. Independently
rescale \(q,Z_3\) to integral projective vectors
each with a unit coordinate. Every equation is
separately homogeneous, so all remain true on
reduction. The inner root need not remain finite,
the leading coefficients of the vectors may vanish,
and the outer numerical values may collide. The
homogeneous inner resultant and the 49 original
matrix checks cover these losses. The resulting
modular projective solution is impossible. This is
a good-place certificate of the characteristic-zero
case, not a claim for arbitrary paid primes.

Run the self-contained exact arithmetic with Python
and python-flint:

    python3 replay.py
