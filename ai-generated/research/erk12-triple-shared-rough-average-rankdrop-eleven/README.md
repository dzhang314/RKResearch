# Exact real 20-stage order eleven with three shared old slots and genuine primitive rank loss

This is a different physical allocation from the
[shared endpoint](../erk12-f9-shared-endpoint-direct-eleven)
and [two shared nonendpoints](../erk12-f9-two-shared-nonendpoint-nine-scalar-veto).
Use the true rational nine-row \(F_9\), just three
old signed pairs, and ten raw scalar rows on nine
distinct real labels. Two raw scalar rows at \(p\)
are individually rough and are the fourth and fifth
actual observations of the cubic reverse decoder.
Their actual weighted average is true through cubic,
**not** through degree four. The later clean scalar
at \(r\) is the sixth actual old observation.
Both original forward endpoint folds are literal.
The three other old observations retain signed pairs.
The physical count is \(9+6+10-3-2=20\).
This literal has **ordinary order exactly eleven**.
It has an exact rank loss in the first three actual
primitive observations, not just a small determinant.
It is not an order-twelve upper bound.

## Exact scalar rule and both rough copies

The scalar labels are \(0,1,1/20,4/25,p=8/25,r=17/25\)
and the three roots of
\[
 1560384847998229Y^3-3537143732626306Y^2
        +2595128621938599Y-609940984189716 .
\]
The roots lie in
\((.507,.508),(.820,.821),(.938,.939)\), with these
bounds exact rationals. Exact endpoint signs and degree
give one root in each. The real splitting field uses the
least actual root and the positive square root of the
discriminant of the monic cubic. The other two roots
are recovered from their exact sum and their positive
gap \(\sqrt{\Delta}/G'(\text{least root})\);
the least root has positive derivative. Its degree is
six, and exact field arithmetic verifies all twelve
scalar moments. All nine cardinal masses are strictly
positive by rational interval bisection of the three
isolating brackets and outward rational evaluation of
the cardinal integrals. Both physical \(p\) copies take
half of its actual aggregate mass.

## Actual old bank and its paid rank

For clarity normalize the old \(p\) to one here.
The six real old observations have clocks
\(0,a,b,1,1,w\), where \(a=5/32,\ b=1/2,\ w=17/8\).
Set the actual \(b\gets a\) coefficient to
\(x=5731/11720\) in these units. On the original first
three rows use
\[
 d=Lc-c^2/2,\quad
 L(c^2)-c^3/3=d E(c),\quad Ld=d J(c)
\]
to solve the affine \(E,J\) on the first two dirty
labels. Then solve the next two strict rows at \(1\)
for those genuine cubic identities, requiring opposite
nonzero \(d\) values. They are the raw physical twins,
with weighted average \(\ell_p\) that evaluates the
true cubic polynomial at \(p\).

The original average incoming row has true \(1,c,c^2,d\)
reads but a nonzero fourth defect row
\(M_p=\ell_p L-I_pD_R\). In particular \(M_p(Cd)\ne0\);
it is not a purely nominal cubic shim.
For the clean shared sixth row pay \(1,c,c^2,d\) at its
own physical \(r\); its remaining causal tap controls
\(M_r=L_B-I_rD_R\). The exact affine solve makes
\[
                           M_r=\nu M_p,\qquad
                           \nu=-2023/192 .
\]
The actual combined basis \(1,c,c^2,c^3,d,Cd\) is full.
All through-cubic words are checked in this actual old
six-row system. Its actual fourth-excess space is
three-dimensional: the two genuine leading-clock
directions vanish at \(p,r\), and the extra direction
has \(\sigma(r)=\nu\sigma(p)\). This relation holds
for all 16 original fourth inputs.
The next live clock is \(t=1/20\) in physical units.
Indeed in the normalized old units the extra root
\((w^3+\nu)/(w^2+\nu)=a\).
The actual three functionals \(I_p,I_r,I_t\) on the
original fourth excesses have **rank exactly two**;
each of these claims is checked by exact physical
word elimination, not just by that scalar formula.

## Paying the ordinary-eleven rooted paths

After \(p,p,r\) the scalar chronology is
\(1/20,4/25,g_0,g_1,g_2,1,0\), where the \(g_i\)
are the ascending cubic roots. On the seven distinct
nonendpoint slots choose the unique profile \(z\)
orthogonal to the actual \(\lambda K P_4\),
\(K=X(X-1)(2X-1)\), with \(z(p)=1,z(r)=\nu\).
This is ordinary weighted barycentric interpolation
on seven \(K\)-live labels. The two prescribed earlier
old covectors already supply these genuine displacements.
At later receivers add the true direct old covector
\(z_i M_p\) to \(I_{y_i}D_R\) and solve for chronological
innovations on earlier receivers **outside** the
six old coordinates. The direct action kills actual
words through length two.
The two rough copies' weighted cubic average remains
honest, not each raw input individually.

For an actual fourth input \(W\), let
\(\sigma=w-D_R W\) and \(m(W)=0\) on leading clocks,
\(m(LW_3)=M_pW_3\). The live (pooled at \(p\))
fourth-value error is \(zm(W)\), and \(m(W)=-\sigma(p)\).
The verifier solves the rank-six affine system for the
ten strict scalar taps, paying the original two forward
\(H\) rows on all 16 fourth next primitives. It then
independently checks these statements on the entire raw
reverse matrix. The true H and its whole size-seven
prime span are \(H\subset U=K P_3\); the unary parent
difference from \(I_Xh\) also lies in \(U\).
Thus the lower grade payments use the actual \(z\)
orthogonality; they do not assert independent equality
for unpaid higher paired contexts.

The three old negative columns are normalized with
their matching scalar mass, and all resulting primal
row equalities are checked on original entries.
The two endpoint columns are literally nontransmitting
in reverse; their primal attachments really are the
existing \(I_0D_F,I_1D_F\) rows. The verifier adds each
folded column and weight. The rough \(p\) twins
retain distinct primal rows and true nonzero
interaction; the actual index count is \(25\to20\).
All remaining rows are strict and pairwise distinct.

## Independent literal rooted census

The exact leaf-graft recursion on the folded literal
tests all **3,047 original conditions** through order
eleven. The first size-twelve failure is
~~~text
[[][][][][][[][][][][]]]
~~~
and its normalized defect is exactly nonzero in the
real degree-six field (approximately \(0.0002554391075484\)).
This separates the genuine early rank loss from ordinary
order twelve. The root census does not import the reduced
affine equations as order conditions.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B old.py | cmp - old.log
SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~

Python 3 and SymPy. In a scratch copy set RK_RESEARCH_DIR
to the repository's research directory. The reused
rational F9 source rows are checksum-pinned.
