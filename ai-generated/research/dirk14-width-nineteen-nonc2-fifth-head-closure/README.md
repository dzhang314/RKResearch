# Real ordinary DIRK14 of width nineteen must satisfy \(C(2)\)

**Result.** There is no real lower-triangular ordinary
order-14 tableau on 19 original rows with
\(g=Ac-c^2/2\ne0\).
This is an exclusion of the non-\(C(2)\) subclass only;
the unrestricted documented real interval remains
**19–21**.

The [full \(E_{11}\) proof](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md)
already rules out that rank for \(g\ne0\).
Use the remaining [actual non-full entrance](../dirk14-width-nineteen-nonfull-quadratic-adjoint/README.md)
after its order-preserving last-row \(D_1\) correction:
\((f_3,f_6,f_7)=(2,6,7)\), \(L_7(c)\in F_7\), and the
genuine signed adjoint flag \(M_j=d\mathcal P_{j-2}\)
through \(j=2,\ldots,7\), \(r_d\ge6\).
The [two-pivot quartic proof](../dirk14-width-nineteen-nonc2-joint-quartic-silent/README.md)
gives actual \(F_4\subset K\subset F_6\), where
\(K=\{a:b\odot a=d\odot a=0\}\) is a literal coordinate
ideal. All subsequent forward operations use the physical
triangular tableau in **original** forward chronology.

## 1. The actual one-step forward band

Let \(U\) be the maximal numerical clock-invariant
subspace of \(F_6\). It contains \(K\).
The true outgoing Hermite cut with three nonzero
weighted-label detectors at grade six gives
\(\dim(F_7/U)\ge3\): its scalar input is
\(x(x-u_1)(x-u_2)(x-u_3)T,\ \deg T\le2\).
At least three distinct nonzero weighted labels exist
by exact scalar quadrature. Thus \(z=\dim U\le4\).
In particular \(F_6\) is noninvariant, and its unit
rank increase gives \(F_7=F_6+C F_6\).
Also \(F_7\) is not \(C\)-invariant, by the true incoming
Hermite lower rank at grade seven, which would require
at least three previous directions instead of one.
These are the outgoing/incoming tests of the
[paid grade-six proof](https://github.com/dzhang314/RKResearch/blob/0ef494596e08c44587f4dd0613989f404cce9539/ai-generated/lower-bounds/paid-beta/DIRK-PAID-GRADE-SIX.md);
their scalar inputs cost at most six here.

The real one-escape argument gives
\[
       F_6=U\oplus w\mathcal P_{5-z}(c),\qquad
       F_7=U\oplus w\mathcal P_{6-z}(c),\qquad
       F_5\subset U+w\mathcal P_{4-z}(c).
\]
For completeness, on the Euclidean orthogonal complement
to \(U\) in \(F_6\), compress \(C\). The compression is
symmetric and the exit into \(F_7/F_6\) has rank one.
Its exit functional has a cyclic dual vector: if not,
the orthogonal complement of its Krylov span would be
invariant for the compression, have zero exit, and be
a further \(C\)-invariant subspace in \(F_6\).
Choose a nonzero \(w\) orthogonal to the first \(5-z\)
members of that cyclic basis. Its powers through
\(5-z\) stay in \(F_6\); a dependence there would give a
new invariant subspace. The next power supplies the
exit. This gives the two direct strips; \(CF_5\subset F_6\)
cuts one degree on the head for the last inclusion.
The head can be changed by adding any vector of \(U\)
without altering the strips.

Since \(f_4\ge3\) and \(F_4\subset K\subset U\),
\(z=3\) or 4. If \(f_4=4\) then \(F_4=U\) is invariant,
whose two-detector outgoing gain forces \(f_5\ge6\),
contrary to the next strict gain into \(f_6=6\).
Hence \(f_4=3,\ f_5\in\{4,5\}\).
If \(f_5=4\) then \(F_4\) cannot itself be invariant
(same outgoing gain at grade four), so
\(F_5=F_4+C F_4\subset U\). Thus \(z=4,\ F_5=U\).
Otherwise \(f_5=5\) and equality holds in the last
displayed head inclusion by dimensions.
In either case \(U\subset F_5\) is genuinely paid.

## 2. Actual indicator masks, including a possibly \(d\)-visible one

Because \(C\) is diagonal, the invariant \(U\) splits
over numerical clocks, by ordinary finite spectral
interpolation (all results stay in the same true \(U\)).
For a member \(u\) localized at one clock, its true
\(bu\in M_5=d\mathcal P_3\) is supported there. The
multiplier vanishes at the at least five other
\(d\)-labels, hence is zero: \(bu=0\) pointwise.
Also \(du\in M_7=d\mathcal P_5\) as \(u\in F_5\);
at its clock \(u\) has exactly one value on all
physical rows where \(d\ne0\). Subtract from \(u\)
its coordinates on each joint ghost: those individual
indicators are genuinely in \(K\subset U\).
The remainder vanishes wherever \(d=0\) and wherever
\(b\ne0\). Since it is constant on the full local
\(d\)-support, it is zero or a multiple of the
literal indicator of that local vertical block.
This establishes that \(U\) is spanned by actual
disjoint single-clock masks: the individual joint
ghosts and, if present, a local all-\(b\)-zero
\(d\)-support block. It does not assume the ghost
kernel exhausted \(U\) to begin with.
Every mask is **actually** grade at most five and
\(b\) is zero on its whole physical support.
Consequently the scalar quadrature still requires
at least seven distinct contributing labels outside
the masks, at least six nonzero. A purported six-node
hull squared would contradict the positive integral.

If \(f_5=5\), \(w\in F_5\), so \(dw\in M_7=d\mathcal P_5\)
also makes \(w\) constant on each supplementary
vertical mask. Thus we can subtract an actual vector
of \(U\) to make \(w\) zero on **every** mask,
including the individual ghosts. This is a change
of generator, not a folded method. The \(f_5=4\)
case below does not demand this subtraction on a
degree-six-only \(w\).

## 3. Both genuine \(z=4\) fifth-rank branches exit

If \(f_5=5\), the bands are \(F_5=U+w,\ F_6=U+w\mathcal P_1\),
\(F_7=U+w\mathcal P_2\) with the actual grade-five masks
and disjoint true grade-five \(w\) just constructed.
The [refunded fifth-debut theorem](https://github.com/dzhang314/RKResearch/blob/0ef494596e08c44587f4dd0613989f404cce9539/ai-generated/lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md)
requires exactly these grades, original chronology and
no terminal or initial anchor. It permits at most four
distinct nonzero outside-mask labels, a contradiction.

If \(f_5=4,\ F_5=U\), take the first three distinct
nonzero outside-mask label debuts \(a,b,c'\) in the
original physical order, and the prefix through the third.
A polynomial \(p\) of degree at most five gives a
true grade-five input by subtracting its mask values
using the actual \(U\) indicators. If \(p\) is zero on
all outside labels in this prefix, the actual corrected
input and its \(A\)-image vanish throughout the prefix.
The pure grade-six error then has actual outside values
\(-Jp\). If no outside origin occurs, put
\(p=(x-a)(x-b)(x-c')T,\ \deg T\le2\).
The three primitive evaluations have rank three: a
joint zero gives degree-at-most-six \(Jp\) with simple
root 0 and three distinct double roots. This contradicts
the outside \(F_6\) trace dimension at most two.
If an outside origin does occur, put
\(p=x(x-a)(x-b)(x-c')T,\ \deg T\le1\).
The same argument gives rank two, but all these actual
\(F_6\) errors are zero at that origin.
The actual \(w(0)\) at that outside row is nonzero,
since \(L_7(c)\in F_7=U+w\mathcal P_2\) and
\(L_7(0)=-1\). Thus the outside affine multiplier
has zero constant term, giving rank at most one.
This excludes also \(f_5=4\) with no supposed
degree-five \(w\).

## 4. The three-ghost branch and the fixed Gauss factor

It remains \(z=3,\ f_5=5\). Now \(U=K=F_4\) is
exactly three joint ghost coordinates, and
\(F_5=U+w\mathcal P_1,\ F_6=U+w\mathcal P_2,\ F_7=U+w\mathcal P_3\).
Take \(w=0\) on the ghosts. In particular \(w,Cw\)
are **both** genuine grade-five vectors.
Noninvariance of \(F_7\) requires at least five
distinct numerical w-head labels: four would already
make its entire head span invariant by interpolation.

The true \(bw\in M_5=d\mathcal P_3\) means \(w=0\) on
any \(b\)-live \(d\)-clean coordinate. Together with
the ghost choice, \(w\) is supported entirely inside
the raw \(d\)-support. Also \(dw=dP_5(c)\) from \(M_7\)
makes it single-amplitude on the whole \(d\)-support
at each label, even at rows with zero \(b\).
If \(r_d\le11\), the paid \(d\) moments through degree
eleven force every numerical d-pool zero. Every
actual w-head label then has at least two physical
\(d\)-live rows. Its ordinary head weight pools to
zero as well: the \(bw\) equation summed on w-heads
has right hand side \(P_3(c)\sum d_i=0\), and the
head has one nonzero w-value. Multiply by the true
clock polynomials to see the exact scalar quadrature
then lives on \(w\)-clean rows. It needs at least
seven such contributing physical rows, disjoint
from the ≥10 head rows and the three ghosts.
This would need at least 20 rows. Thus \(r_d\ge12\).

Compare \(dw=dP_5(c)\) and
\(d Cw=d\widetilde P_5(c)\), both actually in \(M_7\).
The difference \(xP_5-\widetilde P_5\), degree at most
six, vanishes on the \(r_d\ge12\) labels. Thus
\(P_5=P\) has degree at most four. Now
\(L_7(c)=u_0+w R_3(c)\) by \(F_7\), \(\deg R_3\le3\).
At all d-live rows \(u_0=0,\ w=P(c)\).
Comparing polynomials of degree at most seven on
their at least twelve distinct labels gives the true
scalar identity \(L_7=P R_3\). Hence \(P\) is a
degree-four divisor of the fixed Gauss polynomial
\(L_7\) (up to nonzero scale).

Use the actual grade-five contrast
\[
          Z=P(c)-w-\sum_{\text{joint ghost }i}P(c_i)e_i .
\]
It is zero on all raw d-live rows and on all ghosts;
on the remaining b-live d-clean rows its value is \(P(c)\).
It is nonzero by pairing its true scalar model against
\(P\) in the real ordinary Gram (actual \(5+4\le13\)).
Its first actual nonzero physical row is at a proper
Gauss root \(a\) not in \(P\), by \(L_7(c)=0\) on
\(d\)-clean \(b\)-live rows. There \(U=w=0\), so its
actual grade-seven commutator vanishes and the
literal diagonal refunds.
Both \(Z\) and \(CZ\) are **genuine grade five**
(the latter uses \(Cw\in F_5\), \(\deg xP=5\),
and invariant \(U\)). They are zero in the entire
earlier prefix. Thus the two true grade-six primitive
errors vanish at this pivot and give
\[
                            JP(a)=J[xP](a)=0 .
\]
The independent fixed Gauss replay excludes even each
individual primitive zero in every omitted placement.
This contradiction closes the three-ghost branch.

Thus the non-full non-\(C(2)\) entrance is also impossible.
Combined with the separate full-\(E_{11}\) argument, this
establishes \(C(2)\) for every real width-19 order-14
ordinary DIRK tableau, without requiring the full flag.
It does not exclude a width-19 \(C(2)\) tableau.

### Exact replay and Lean scope

~~~sh
python3 -B replay.py
lean -j1 FifthHead.lean
sha256sum -c SHA256SUMS
~~~

The fixed polynomial is
\(L_7(x)=3432x^7-12012x^6+16632x^5-11550x^4+
4200x^3-756x^2+56x-1\).
There are \(\binom74\cdot3=105\) quartic/omitted-root
assignments. At each of three split primes the script
checks the fixed factorization, all 105 true primitive
pairs, and independent denominator-cleared integer
evaluation. Their whole products are symmetric in the
seven algebraic roots. Denominators and the leading
coefficient are units at the checked places, so a real
zero would force the exact whole product to vanish,
contrary to its nonzero specialization. The stock Lean
module independently enumerates the finite numerator
products at two of those primes. No arbitrary real
stage parameter is reduced modulo a prime. Real rank,
physical chronology, and the imported signed
lower-grade obstructions are mathematical.

