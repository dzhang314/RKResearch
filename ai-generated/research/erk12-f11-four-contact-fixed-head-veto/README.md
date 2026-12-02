# One restored contact on the four fixed eleven-row heads: full compensated suffix veto

We restore either old primitive while keeping the
[four exact fixed heads](../erk12-f11-real-dense-six-three-contacts)
as literal arrays. The adjusted decoder is genuinely no longer
dense through six: it has one actual size-six error direction.
Each of the eight resulting heads has four exact evaluation and
primitive folds. Nevertheless no strict compensated eight-row
suffix gives order twelve for any nonzero common real scale.
Weights may be signed or zero, appended clocks may repeat or hit
contacts, and the nominal forward weights need not be prescribed.
This is a different scoped obstruction from
[the dense-six cap](../erk12-f11-dense-six-tight-suffix-cap),
not an unrestricted 19-stage theorem.

## 1. The repaired physical four-fold bank

Write \(D\) for the exact degree-five dense-six decoder of the fixed
head. Its truthful primitive contacts are \(0,x,y\); evaluation is an
actual coordinate at these and at both old positions \(1,\sigma\).
Let \(a\) be the old clock whose primitive we restore and \(b\) the
other old clock. Thus \(\{a,b\}=\{1,\sigma\}\).
Their actual primitive discrepancies on arbitrary input are
\[
 \chi=A_F(a)-I_aD,\qquad \psi=A_F(b)-I_bD,\qquad
 I_up=\int_0^u p(X)\,dX .
\]
Both vanish on the true through-five data while their two true
size-six reads are independent. The latter follows also from the
original independent F9 means: \(D-D_9\) evaluates the full original
F9 size-six discrepancy on those inputs. The original \(A_F(a)\),
\(A_F(b)\) have the unchanged literal F9 integrator rows.

Set
\[
 S(X)=X^2(X-x)^2(X-y)^2,\qquad
 z=a+S(a)/S'(a),\qquad
 Jd(X)=\frac{S(X)(X-z)}{S(a)(a-z)},\qquad d=(Jd)' .
\]
All denominators are nonzero on the eight fixed choices by direct
outward guard verification. Then \(d\) vanishes at \(0,a,x,y\);
its primitive vanishes at \(0,x,y\) and is one at \(a\).
The adjusted degree-six decoder \(D'=D+d\chi\) therefore has
**four literal evaluation and incoming primitive rows**, on arbitrary
input, at the distinct contacts \(\mathcal C=\{0,a,x,y\}\).
It is true through five, and its size-six discrepancy is exactly
\(-d\chi(\Phi_{t,F})\), of rank one. No seventh-order truth
at the restored \(a\) is claimed. In particular at the old \(b\)
there is no fifth copy fold. These assertions are stable under
nonzero common dilation, using the ordinary rescaling of
polynomials and primitive rows and normalizing \(I_a d=1\)
in the physical variable.

Write \(K_4=X(X-a)(X-x)(X-y)\), \(K_5=K_4(X-b)\).
For a bottom with all immediate children of size at most five the
original dense-six discrepancy \(g_t-D\Phi_{t,F}\) vanishes at
all five clocks: even the old two primitive rows are true on
through-five inputs. The actual safe size-seven bottom sources
span \(K_5\mathcal P_1\). Audits verify the two nonzero source
pivots and \(d(b)\ne0\). Thus the **true** size-six sources and
safe size-seven sources for \(D'\) together span \(K_4\mathcal P_2\):
subtract the multiple of \(d\) from each adjusted size-seven
source and use the original rank-two space. One true bush at
each next grade adds the missing leading degree, giving cumulative
span \(K_4\mathcal P_{n-5}\) for \(7\le n\le11\).

A strict eight-row scalar suffix has clock evaluation \(E\), primitive
vector \(I_X\), a strict block \(B\), and head attachment
\((I_X-BE)D'\). Thus with four optional raw copies the physical count
is \(11+12-4=19\); the four copy incoming rows \(I_cD'\) have literal
zero suffix taps and exactly match their old rows. Initially allow
even arbitrary nominal weights on the forward head. Since all
suffix profiles through six are true (their children have size
at most five), and the true forward through-six input rank is
eleven, these forward weights must be \(\mu D\), where
\(\mu(p)=\int_0^1p-\sum_i\lambda_i p(x_i)\) and \(\lambda\)
are the eight suffix weights. The safe size-seven outputs force
\(\mu(K_5\mathcal P_1)=0\); the kernel of the five contact
evaluations on \(\mathcal P_5\) is \(K_5\mathcal P_0\).
Thus \(\mu D\) is supported on the five actual physical labels.
The exact bush moments through twelve give a scalar rule exact
through degree eleven on all these sites plus the suffix.

The weight at the unrepaired \(b\) is in fact zero. For an actual
size-six child \(s\), the real unary ancestor has suffix primitive
error \((I_X-BE)d\,\chi(\Phi_{s,F})\). The original head errors
at \(a,b\) are respectively \(\chi(\Phi_{s,F}),\psi(\Phi_{s,F})\);
they are zero at \(0,x,y\). Its exact output is therefore a
linear combination of the two independent original size-six
reads, with the weight of \(b\) as the coefficient of \(\psi\).
It follows that the original scalar rule uses at most the four
contact labels and eight appended clocks. The statement did
not remove a zero-net-mass suffix group or make any divisions
by ordinary weights.

## 2. Low original words and the paired top condition

Use the unweighted strict reverse transpose \(M=B^{\mathsf T}\)
(in reverse chronology), \(T=1-X\), diagonal multiplication \(C_T\),
raw word column \(W_w\) from \(\lambda\), and nominal function
\(f_w\) from the same primitive/clock word applied to 1.
Only the scalar quadrature's support is enlarged by the four
folded contacts; they are not additional free coordinates of \(M\).
Equivalently give those four extra rows and columns zero reverse
taps. An additional appended stage at a contact retains its
actual taps and weight in all original words.

Pool separately at the \(m\) distinct appended noncontact
reflected clocks \(u_i\), with map \(U\); put
\(N(T)=\prod_i(T-u_i)\) and \(\delta_w=W_w-\lambda f_w\).
The necessary through-five cofactor is now
\[
          (U\delta_w)_i K_4(1-u_i)
                   =q_w(u_i)/N'(u_i),\qquad
          \deg q_w\le m-9+|w| .
          \tag{1}
\]
To derive it, use the same literal one-large-child telescope as
in the [dense-six cap](../erk12-f11-dense-six-tight-suffix-cap).
Every vertex through twelve has at most one child of size at
least six. All other child primitives are true on the suffix
and at the four contacts. A junction with such large child
\(t\) and small-sibling polynomial \(p\) tests the actual
source \(h_{\rm parent}-p I_X h_t\), divisible by \(K_4\)
thanks to the literal primitive and evaluation contacts.
Its degree is at most \(7+\deg p\). To inductively isolate a
safe bottom of size at least seven, use each actual larger
safe bush as well as the safe size-seven words. Every interior
child then has size at least seven, so the preceding context
degree \(\ell\) satisfies \(\ell+\deg p\le4\). The quotient
by \(K_4\) has degree at most \(3+\deg p\); the lower-length
pairing kills it. All nominal polynomial products here have
degree at most eleven. The separate actual size-six tests
with word length at most five also have total size at most
eleven and only degree-eleven products. Combining the two
true source spans in section 1, at grade \(j\le5\) the
eligible quotients fill \(\mathcal P_{7-j}\).
Leading interpolation gives (1), with no nominal substitute
for actual stage data.

At size twelve the only new case is a bottom of actual size
six, with total reverse word length six. The bottom direction is
\(d\). For the immediate joining interior term (or the initial
term if the bottom is a direct child of the root), **keep the
true preceding primitive together with this bottom test**.
Let \(\ell_a\) be the degree-three cardinal of \(a\) on
\(\mathcal C\), and \(V=Jd-\ell_a\). Both \(V\) and \(d\)
vanish on \(\mathcal C\), and \(V\) has degree seven.
For a child source coefficient \(\alpha\), the critical junction
polynomial can be split as
\[
               h_{\rm parent}-\alpha p\,Jd
              =(h_{\rm parent}-\alpha p\,\ell_a)-\alpha pV.
\]
The first bracket vanishes at every contact and has degree
at most \(6+\deg p\), since this parent has size \(7+\deg p\).
Thus its actual deviation is paid by (1). Combined with the
length-six bottom, the only two degree-twelve products are
kept together as the **actual** expression
\[
               \bigl(M^{\mathsf T}E d-E V\bigr)^{\mathsf T}W_w,
               \qquad |w|=5 .
\]
This includes the direct-child case, where the preceding word
is pure marking and the term \(-pJd\) is the initial term.
All other nominal products have degree at most eleven and
are integrated exactly by the scalar rule. Continuous Fubini
gives \(\int d\,J_T f_w-\int V f_w=\int\ell_a f_w\).
The resulting necessary (and together with (1) sufficient)
top condition is
\[
        \eta^{\mathsf T} W_w=\int_0^1\ell_a(X) f_w(1-X)\,dX,\qquad
        \eta=M^{\mathsf T}Ed-EV,\qquad |w|\le5 .
        \tag{2}
\]
For \(w\) shorter than five, both separate deviations are
already paid by (1), so the same equation follows with only
degree-eleven products. Here one takes actual words ending
in a primitive as rooted extensions; arbitrary leaf marks
give powers of \(T=1-X\) by expansion, as in the dense-six
proof. The actual bottom coefficient can be divided out on
one genuine size-six input on which \(\chi\ne0\).
In particular (2) says \(\eta\) kills all the actual
\(\delta_w\) through five and pays the continuous \(\ell_a\)
moments on pure marks. There is **no assumed degree-twelve
scalar quadrature condition**: treating each of the two
actual degree-twelve products as a separate quadrature
identity would impose a stronger and unnecessary condition.

## 3. Sharp filtration and reduction to just one four-group branch

There are at least three live noncontact groups. If there
were at most two, the scalar rule would have at most six
effective labels. Up to five is impossible by a nonzero
nodal square of degree at most ten; exactly six here requires
the origin live, and \(X\) times the other five squared factors
contradicts degree-eleven exactness. These positivity tests
do not require interior nodes or nonnegative weights.

Let \(L=\ker U\), and \(L_j\) be the span of actual defects
through length \(j\). Always \(C_TL_j,ML_j\subset L_{j+1}\).
As proved in the dense-six cap, a plateau \(L_j=L_{j+1}\)
for \(j\ge1\) gives an invariant quotient, using earliest
clock-fibre pivots to preserve strict chronology. All grade
one and two defects would vanish there, contradicting
\(M\lambda=C_T\lambda\), \(MC_T\lambda=C_T^2\lambda/2\) at the
first live nonzero clock. The quotient still has at least
three live projected labels as long as the plateau is inside
\(L\). The same earliest-coordinate contradiction applies
directly if both identities happen on the whole raw block.

We give the dispatch in full. Each tested covector may be
viewed as a polynomial in physical \(X\) after replacing
\(T=1-X\).

* **\(m=8\).** If the constant \(q_{M}\ne0\), its marks fill
  \(\mathcal P_4\) in (1) through length five. By (2) and
  leading interpolation \(\eta\) on the eight groups equals
  \(K_4 p_2\), \(\deg p_2\le2\). If \(q_M=0\), then
  \(M\lambda=C_T\lambda\); the earliest live raw is at \(T=0\)
  and every defect vanishes there. The true grade-two
  cofactor for \(MC_T\) is a nonzero multiple of \(T\):
  otherwise the impossible second identity would be true.
  Its marks fill \(T\mathcal P_3\), and all allowed cofactors
  vanish at \(T=0\). Leading interpolation after multiplying
  the covector by \(T\) gives \(K_4 p_2\) away from \(T=0\)
  and at most one additional covector atom at \(T=0\).

* **\(3\le m\le7\), nonzero grade-one defect.** Put
  \(q=8-m=\dim L\). Formula (1) gives \(L_j\subset L\)
  through \(q\). The forced increases and \(L_1\ne0\)
  give \(L_q=L\). Thus \(\eta\) kills \(L\) by (2).
  For \(m\ge4\) the first permitted pooled cofactor, grade
  \(q+1\), is a constant and is nonzero for at least one
  word: otherwise there is an impossible plateau.
  Its marks span \(\mathcal P_{m-4}\) through grade five.
  The same interpolation gives \(\eta=K_4p_2\) on the
  groups, ignoring the coordinates at contact clocks
  exactly because \(\eta\) kills \(L\).
  For \(m=3\) any covector on the three groups is already
  represented by \(K_4p_2\).

* **\(4\le m\le7\), zero grade-one defect, origin not an
  unmasked singleton.** Let \(i_0\) be the earliest live
  raw slot; its clock is \(T=0\). Every word defect
  vanishes at \(i_0\). Here
  \(L^\circ=L\cap\{v_{i_0}=0\}\) has dimension \(q-1\),
  whether \(i_0\) is repeated at a noncontact or lies
  at a contact. The strict increases give \(L_q=L^\circ\).
  Some grade \(q+1\) constant cofactor is nonzero, since
  otherwise \(L_{q+1}\subset L^\circ\) would yield a
  plateau. Marks again fill \(\mathcal P_{m-4}\). Because
  \(\eta\) kills \(L^\circ\), it is a grouped covector plus
  a single atom at \(i_0\):
  \((L^\circ)^\perp=\operatorname{im} U^{\mathsf T}
  +\mathbb R e_{i_0}\).
  The atom reads no defects, so the grouped part has the
  same \(K_4p_2\) representation.

* **\(4\le m\le7\), zero grade-one defect, origin an
  unmasked singleton.** The actual zero at \(i_0\)
  kills every grade \(q+1\) constant cofactor.
  The strict increases through \(q+1\) now give
  \(L_{q+1}=L\). If \(m\ge5\), the next cofactor must
  be nonzero for some word by the plateau argument;
  it is linear with a root at zero. Its marks give
  \(T\mathcal P_{m-5}\). The grouped covector equals
  \(K_4p_2\) except for at most the one \(T=0\) atom.
  If \(m=4\) there is no next grade through five;
  \(\eta\) simply descends to a polynomial \(K_4p_3\)
  on the four distinct groups.

* **\(m=3\), zero grade-one defect.** The first live raw
  is at \(T=0\), so \(X=1\) is an actual candidate scalar
  site, even when it is a contact label. There are exactly
  seven candidate sites, including both endpoints.
  They must all be effective: if one endpoint is missing
  the other with five or fewer companion sites violates
  the degree-eleven positive endpoint nodal test; if
  both are missing at most five remain. A missing
  interior site gives the same contradiction.
  Thus the scalar rule is Lobatto-seven, and its two
  nonzero true contacts \(x,y\) are prohibited by
  [the exact ratios](../erk12-f11-dense-six-tight-suffix-cap).

The two interpolation facts in the dispatch follow immediately
from leading cardinal orthogonality on the \(m\) group labels:
annihilation of \(\mathcal P_{m-4}\) says \(\eta/K_4\) has
interpolant of degree at most two. Annihilation of
\(T\mathcal P_{m-5}\) says the interpolant of \(T\eta/K_4\)
has degree at most three, and vanishes at zero. At a
nonzero clock it therefore cancels the factor \(T\) to
give the same degree-two polynomial. No individual mass
is divided out here.

If \(\eta=K_4p_2\), (2) on pure marks and scalar quadrature
through degree eleven make \(Q=K_4p_2-\ell_a\) orthogonal to
\(\mathcal P_5\). It has degree at most six and vanishes at
zero, so \(Q=Xq_5\) and testing \(q_5\) gives \(Q=0\)
by positivity on \((0,1)\), contradicting \(Q(a)=-1\).
If there is the possible atom at \(T=0\) or \(X=1\), use
tests \((1-X)\mathcal P_4\) to kill the atom. Then
\(Q=Xq_5\) is a nonzero multiple of \(XG_5\), where \(G_5\)
is monic orthogonal for \(X(1-X)\) through degree four.
It still has \(Q(x)=Q(y)=0\) and \(Q(a)=-1\).
Thus \(x,y\) would be Lobatto-seven interior roots,
again impossible by the same exact ratios. If a true
contact is \(X=1\) this also fails, since \(G_5(1)\ne0\).

## 4. The actual remaining four-group singleton and its two scale polynomials

The only dispatch exit is \(m=4\), grade one zero, and
the earliest live \(T=0\) an unmasked singleton.
Then the eight distinct candidate scalar labels include
\(0,1,a,x,y\) and three other regular labels; some masses
may still vanish. Here \(\eta=K_4p_3\) on groups, with no
atom. Its degree is at most seven. Test (2) only on
\(\mathcal P_4\), so the scalar rule's proven degree
eleven integrates its polynomial product exactly. Thus
\(Q=K_4p_3-\ell_a\) is orthogonal to \(\mathcal P_4\) and
\(Q(0)=0\). Therefore \(Q/X\) belongs to the span of the
degree-five and degree-six monic orthogonal polynomials
\(R_5,R_6\) for density \(X\). The two-degree space
characterization follows from the positive Gram and the
verified orthogonality of \(R_5,R_6\). Since \(Q(a)=-1\) and
\(Q(x)=Q(y)=0\), the two-point determinant must vanish.
Writing the unscaled clocks as \(\widehat a,\widehat x,\widehat y\)
and the common nonzero scale as \(s\), it is
\[
     R_6(s\widehat x)R_5(s\widehat y)
          -R_6(s\widehat y)R_5(s\widehat x)=0 .
     \tag{3}
\]
It has degree eleven, its leading coefficient a nonzero
multiple of \(\widehat x^5\widehat y^5(\widehat x-\widehat y)\).
No division by \(R_5\) or \(R_6\) is used.

Independently the product of all eight candidate scalar
nodal factors vanishes at every actual quadrature site.
It is
\[
 X(X-1)F_s(X)G(X),\qquad
 F_s=(X-s\widehat a)(X-s\widehat x)(X-s\widehat y),
\]
with \(G\) the monic cubic of the three remaining labels.
Multiplying by the four monomials through degree three
uses only degree eleven. Thus the four-by-four matrix
\[
     \left(\int_0^1 X(1-X)F_s(X)X^{i+j}\,dX\right)_{0\le i,j\le3}
     \tag{4}
\]
kills the coefficient vector of \(G\), and has determinant
zero. Its determinant has degree twelve: its top term comes
from the nonzero leading scale coefficient
\(-\widehat a\widehat x\widehat y\) times the positive Gram
of density \(X(1-X)\). This does not invert the possibly
singular signed Gram or assume that all candidate masses
are effective.

Both (3) and (4) are in the originating number field of
the F11 head. Their exact resultant is a unit at one
explicit place, separately for \(\widehat a=1,\sigma\).
The degree-56 head polynomial is irreducible over
\(\mathbb Q\) and has the simple root \(50\) modulo \(127\);
Hensel gives an embedding of its number field into
\(\mathbb Q_{127}\) at that place. The forward common-root
ratio and all normalizing denominators used in the scale
polynomials are units or have separate numerator values
as evaluated by the replay; every denominator is nonzero
there. The normalized exact second-contact quadratic is
monic integral at this place, reducing to the irreducible
\(Y^2+52Y+52\). It follows that it is irreducible over
the characteristic-zero coefficient field (any monic factor
over the local field would reduce to a factor). Its root
therefore gives the one unramified quadratic residue field
used by the checker. Over that residue field, both scale
polynomials retain their full degrees, and their gcd is one
for each restored choice. Hence their characteristic-zero
resultant is nonzero, excluding a common **arbitrary real**
scale on all real embeddings. No reduction of the unknown
scale itself, integrality of that scale, or selected complex
branch assumption is being made.

## Replays and scope

The physical and actual-rooted rank audit runs both independent
catalogues on all eight fixed banks. These intervals certify
nonzero ranks and guard separations, while the literal equality
identities follow from the displayed algebra. The two
full-degree residue gcds are exact. The model and profile
sources are pinned from the adjacent forward packet.
Use Python 3 with SymPy and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B restored.py | cmp - restored.log
    python3 -B residue.py | cmp - residue.log

Set \(\texttt{F11_FORWARD_DIR}\) only if the forward packet is
not adjacent, and \(\texttt{RK_RESEARCH_DIR}\) for the pinned
original source when replaying outside the repository.
This proof is confined to the single restored mode on
these fixed heads, not a different movable rank-one forward
entrance or a noncompensated ordinary method. No Lean
claim or global stage bound is asserted.
