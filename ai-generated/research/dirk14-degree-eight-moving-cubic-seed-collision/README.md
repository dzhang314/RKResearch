# The moving cubic seed reaches a true signed scalar collision

This is a scoped continuation obstruction for the
[changed-origin cubic old seed](../dirk14-varying-origin-clean-ninth-old/README.md).
We vary the original origin weight \(\omega\), retain
the early \(x=2/5,y=4/5\) geometry, and keep the same
two original primitive gates for its \(z,v\) clocks.
The selected real component from \(\omega=7/80\)
reaches a genuine \(w=z\) boundary where the original
degree-five scalar equation is impossible, even with
opposite signed weights on the two physical copies.
This neither classifies all \(\omega\) and other
primitive roots nor excludes a grade-nine fit earlier
on this component. The larger DIRK14 stage question
is unchanged.

## Same equations, same real component

The replay reconstructs the actual rational seed formulas
from the pinned printed geometry: the cubic \(P\),
\(U=J(TP)\), the first marked slopes and the original
nonzero next scalar correction \(\varepsilon\).
For \(L=(T-x)(T-y)(T-z)(T-v)\), set
\[
 M_1=\int_0^1(1-T)L(T)\,dT-\omega L(0), \qquad
 N=\int_0^1T(1-T)L(T)\,dT-\varepsilon.
\]
The original auxiliary clock equation is \(w=N/M_1\).
The original \(z\) primitive defect is the row
formula in the replay. The original \(v\) gate is
the determinant of the three polynomial residues
modulo the actual cubic \(P\). Its middle column
is multiplied by \(M_1\), so the middle residue is
taken on \((M_1 T-N)L\); the other two residues
are unchanged. Thus clearing denominators preserves
the actual two defining equations when the enclosed
original denominators are nonzero.

A uniform interval contraction is replayed on each
of 173 adjacent parameter segments from \(7/80\) down
to \(0.08577\). The proof encloses the derivative
of the preconditioned map in the two actual root
variables \((z,v)\) and the displacement uniformly
in \(\omega\) on each segment. The first root tube
contains both published starting brackets; at every
later joint endpoint the image of the preceding
contraction lies in the next uniqueness box. Thus
this is the **same continuous primitive-root branch**,
not a sequence of unrelated sign samples.
The original dividing factors never vanish on these
tubes. In particular
\[
                           -.0020<M_1<-.0015
\]
on the entire continued branch. No ordinary tableau
is assumed or asserted on this whole interval.

Impose the additional exact equation \(N-zM_1=0\).
An independent three-variable contraction with
rational radius \(10^{-46}\) gives a real solution
on the last of the already validated primitive
tubes, near
\[
  (\omega,z,v)=(.085771261134182526,\,
                .14442051753836973,\,
                1.0288630082464557).
\]
The enlarged Jacobian and the primitive tangent
check make the collision locally transverse. At
this root \(-.001551<M_1<-.001549\); in particular
\(w=z\) is a true clock collision, not a denominator
pole that destroys the auxiliary definition.

## The necessary scalar equation without any splitting

At the collision the actual physical seed labels are
\(0,x,y,z,v,w,1\), with \(w=z\). The polynomial
\(p(T)=(T-1)L(T)\) has degree five and vanishes at
every one of the six nonorigin physical positions,
including both copies at \(z\).
Thus its true weighted evaluation for arbitrary
finite signed nonorigin weights is exactly
\(\omega p(0)\). But
\[
              \int_0^1 p(T)\,dT-\omega p(0)=-M_1\ne0 .
\]
This is an undivided original scalar obstruction.
It precludes passing the exact singular clock by
redistributing weights between two physical copies;
no physical row is erased, and no denominator in
those two weights is used for the contradiction.
A continuation through this point must change the
seed premises rather than switch numerical roots
and regard the scalar test as paid.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
