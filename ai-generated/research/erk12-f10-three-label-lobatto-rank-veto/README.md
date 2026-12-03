# The final three-label veto for the guarded four-contact F10 construction

The guarded moving
[four-contact, two-mean ten-row forward construction](../erk12-f10-four-contact-two-means)
cannot be completed to a strict real order-twelve method by its
specified compensated \(F10+13-4=19\) topology. The four folds
are the genuine literal evaluation/integrator contacts, leaving
nine raw appended rows. This note treats **exactly three distinct
noncontact labels** among those nine, with arbitrary repeats,
extra retained contacts, exterior clocks, and signed or zero
physical weights. It closes the last noncontact label count for
this topology only. It is not a general 19-stage nonexistence
theorem.

The decisive finite gate concerns the true **two-source evaluation**
at the two remaining interior Lobatto nodes. It does not use the
earlier [three-singleton chronology](../erk12-f10-lobatto-three-regular-veto)
or assume any individual output weight is positive.

## 1. Original actual ranks force two-dimensional leakage

Let \(M,C,\lambda,U,L,S_j,D,\Delta\) be as in the
[five/six-label proof](../erk12-f10-six-and-five-label-closures).
Here the scalar rule is exact through degree 11, the reflected
clock is \(T=1-X\), and \(L=\ker U\) has dimension six. Every
through-five actual deviation pools to zero, because its cofactor
has degree at most \(|w|-6<0\). All three noncontact groups have
nonzero net ordinary weights: otherwise the full scalar rule has
at most six active sites. With five or fewer, their squared nodal
polynomial violates exactness; with six, primal zero is active
and \(X\) times the other five squared factors violates it.
This holds for signed and exterior nodes.

The true span \(S_5\) has dimension at least four by strict growth.
If it had dimension four, rank growth would give
\(D=0\) and \((\dim S_2,\dim S_3,\dim S_4,\dim S_5)=(1,2,3,4)\).
The [true clock-staircase veto](../erk12-f10-four-label-clock-staircase-veto)
excludes this independently of the number of labels. If \(S_5=L\),
the literal high test
\[
           \eta_f=M^{\mathsf T} E f-E(J_X f-\ell_f)
\]
annihilates \(L\) for every \(f\in H_6\), the actual
two-dimensional head source space. As both \(f\) and \(J_X
f-\ell_f\) vanish at all four contacts, this means that
\(UM|_L\) lands in the common kernel of the two evaluations
\(f(1-u_i)\) on the three groups. Those evaluations have rank
two: \(f/K_4\) has degree at most two, and three distinct
noncontact points give an injective evaluation on that
polynomial space. This would give leakage rank at most one.

Rank at most one is impossible: use the latest-representative
section \(J_U\) with strict \(R=UMJ_U\); the actual pure
primitive discrepancies in
\[
    R\bar C^j\bar\lambda+(UM|_L)
           C^j(\lambda-J_U\bar\lambda)
       =\bar C^{j+1}\bar\lambda/(j+1),\qquad 0\le j\le4,    \tag{1}
\]
would have a common primary. The true positive pure triple
\(j=1,2,3\) rejects it even with a zero-primary sensor or a
zero-clock row. Thus \(\dim S_5=5\). The two \(\eta_f\)'s
annihilate \(S_5\), so their restrictions to \(L\) have rank
at most one. These restrictions equal the actual pairing
of \(UM|_L\) with the two grouped evaluations of \(f\).
If \(UM|_L\) had rank three they would have rank two, a
contradiction. We conclude
\[
       \operatorname{rank}(UM|_L)=2,\qquad
       \dim\ker(UM|_L)=4,\qquad \dim(UM S_5)=1 .           \tag{2}
\]
For the last claim the image is nonzero by dimensions,
and the two actual high reads restrict it to their
one-dimensional grouped evaluation kernel.
These are statements about the actual original transpose.

## 2. The exact scalar mesh and the origin leakage row

Regard the five right sides minus first terms in (1) as a
matrix of three linear functionals on \(\mathcal P_4(T)\).
Each row is the group's ordinary mass times its primitive
\(I_t p=\int_0^t p\), minus the true earlier ordinary taps
times evaluations \(p(t_j)\) in the strict baseline.
By (2) the row rank is at most two.

If all three scalar labels \(t_1,t_2,t_3\) in that strict
order were nonzero, the functionals
\[
 I_{t_1}, I_{t_2}, {\rm ev}_{t_1},{\rm ev}_{t_2}, I_{t_3}
\]
would be independent on \(\mathcal P_4\): a polynomial
primitive in their joint kernel has a zero at the true
origin and double zeros at \(t_1,t_2\), and also vanishes
at \(t_3\), impossible for degree at most five unless zero.
Their three chronological residual rows are therefore
independent because all three masses are live. Thus one of
the noncontact groups is at reflected clock zero.

All four contacts now have live total weights as well.
If one were dead, the six active sites include primal one.
Use \((1-X)\) times the squares of the other five factors,
of degree 11, to contradict exact scalar quadrature. The
seven distinct active nodes therefore include both primal
endpoints. The monic product \(G_5\) of the other five
labels is fixed by
\[
     \int_0^1 X(1-X)G_5(X) p(X)\,dX=0\qquad(p\in\mathcal P_4);
\]
this follows by exactness at its seven nodal roots.
Positive definiteness makes it the unique monic shifted
Jacobi \((1,1)\) polynomial of degree five. The coefficients
and exact replay are given below. Its interior nodes are
the three nonzero contacts and the two remaining scalar
noncontact labels.

Write \(u,v\) for the two nonzero reflected noncontact
labels, ordered by their baseline chronology, and now
restrict the rows of (1) to \(T\mathcal P_3\) (the four
marked powers). The four functionals
\[
          I_u,\ I_v,\ {\rm ev}_u,\ {\rm ev}_v
\]
are independent there: their joint kernel would make the
degree-five primitive vanish twice at \(0,u,v\). The
first nonzero row is \(\bar\lambda_u I_u\); the second is
\(\bar\lambda_v I_v-a\,{\rm ev}_u\), because a prior
zero-clock input is invisible on these powers.
The zero group's row is \(-b\,{\rm ev}_u-c\,{\rm ev}_v\)
with some taps possibly absent by strict chronology.
Since the rank is at most two, independence forces
\(b=c=0\). As \(u,v\) are both live, these are zero
actual baseline taps, and the zero group's residual is
also zero on the unmarked constant. This holds whether
the origin group is first, middle or last. The marked
columns already span the two-dimensional leakage image
by independence of the nonzero rows. Thus \(UM|_L\) has
zero origin row.

By (2) its nonzero line \(UM S_5\) lies in the common
kernel of the actual two \(H_6\) evaluations; it is
supported on the other two labels. Those evaluations
must therefore have rank less than two on these two
labels. Equivalently a nonzero \(f\in H_6\) vanishes at
both corresponding primal interior nodes. Since its other
four zeros are the contacts and its degree at most six,
it must be a scalar multiple of
\[
                         F(X)=XG_5(X).
\]
This reduction includes every raw placement of the six
losses and imposes no rank condition on separate raw
ghost coordinates.

## 3. The actual source gate at all 60 contact assignments

Write \(c_1,c_2,c_3\) for the three ordered nonzero
primal contacts: truthful old horizon, first corrective
contact, second corrective contact. They are any ordered
three of the five real \(G_5\)-roots. The guarded variable
F9 source plane has the necessary functional
\[
 \Lambda(f)=f(a)-\omega f(b),\quad
 a=(12\Theta^2-45\Theta+40)/(15(\Theta-2)^2),\quad
 b=2/\Theta,\quad
 \omega=(\Theta a)^3\bigl(3(\Theta a)^2-15\Theta a+20\bigr)/16 .
\]
In physical units evaluate \(f\) at \(c_1 a,c_1 b\).
The first exact contact ratio \(c_2/c_1\) is
\[
 \sigma(\Theta)=
 \frac{(12\Theta^2-45\Theta+40)
       (36\Theta^4-345\Theta^3+1215\Theta^2-1840\Theta+1000)}
      {\Theta(144\Theta^6-2016\Theta^5+11475\Theta^4-
                 34020\Theta^3+55415\Theta^2-47000\Theta+16200)} .
\]
These original formulas come from the actual F8 and F9
source correction. The replay regenerates the ratio from
\(\Lambda((X^3(X-1)^2)')/\Lambda((X^2(X-1)^2)')\).
The F10 correction subtracts the actual degree-six
direction
\[
                   Z=\bigl(X^2(X-c_1)^2(X-c_2)^2(X-c_3)\bigr)'
\]
to vanish at \(c_3\), and its highest coefficient is 7.
All original F9 size-six sources have degree at most
five and are in \(\ker\Lambda_{\rm phys}\).
Thus for the monic degree-six candidate \(F=XG_5\),
membership in the *actual* \(H_6\) implies
\[
                      \Lambda_{\rm phys}(F-Z/7)=0.       \tag{3}
\]
The companion equation is the exact seventh-degree old
ratio obtained after clearing \(c_2/c_1=\sigma(\Theta)\),
not an independent scalar surrogate.

At the prime 653, the monic \(G_5\) has all five distinct
simple residues \(\{66,178,327,476,588\}\).
They Hensel-lift, so embed its rational splitting field
into \(\mathbb Q_{653}\), with all assignments of its
real names covered by the 60 permutations tested. For
each resulting old ratio modulus, its leading coefficient
is a unit, the modulus retains degree seven, and
\(\Theta,\Theta-2\) are units in the residue quotient.
All fixed rational denominators and guarded distinct mesh
factors are units as well. The exact residue computed from
(3) has gcd one with that modulus in **every** assignment.
This is a characteristic-zero exclusion: the monic local
degree-seven quotient is free on \(1,\Theta,\ldots,\Theta^6\).
The indicated denominators and (3) have invertible
multiplication modulo 653 and therefore unit determinant
in the local ring. In particular (3) is nonzero at every
root of the old ratio, also over the original real
splitting field and its extensions. There is no assumption
that an unknown real \(\Theta\) was itself chosen as a
residue in \(\mathbb F_{653}\), or that its real node order
agrees with the residue order. This contradicts (3) and
finishes the three-label case.

## 4. Exact scope and dispatch

There must be at least three live noncontact groups, so
zero through two labels are impossible. The exact four-fold
nine-raw-slot chart has no more than nine distinct
noncontact labels. The complete ordered real dispatch is:

- Nine: [distinct ideal/chronological veto](../erk12-f10-nine-distinct-ideal-veto).
- Eight: [one-loss veto](../erk12-f10-eight-label-two-mean-veto).
- Seven: [true filtration](../erk12-f10-seven-label-true-filtration)
  followed by its [single hidden line veto](../erk12-f10-seven-label-single-hidden-veto).
- Six and five: [pure triple rank veto](../erk12-f10-six-and-five-label-closures).
- Four: [literal paired high and clock staircase veto](../erk12-f10-four-label-clock-staircase-veto).
- Three: the foregoing actual leakage and finite Lobatto rank proof.

The [forward output argument](../erk12-f10-forward-output-forced)
removes any extra restriction on original forward masses for
this compensated attachment: ordinary order seven already
forces them to the four actual contact stages. The constructed
forward and its four fold definitions remain exactly the
guarded moving projection family of the earlier packet. In
particular this chart closure does **not** cover every
ordinary 19-stage tableau, different attachment families,
or a forward source space not earned there.

## Replay

With Python 3, SymPy, and python-flint run:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Use RK_RESEARCH_DIR for the canonical research directory
when needed. The replay checks the two undivided Hermite
matrix factors, actual old contact ratio, Lobatto coefficients
and all 60 modular unit certificates. This is exact
mathematics with software replays, not a native Lean result.
