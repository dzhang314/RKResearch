# The cyclic fourth-double core needs strictly new support, with at most a pole pair

**Exact scope.** Let a real ordinary lower triangular twenty-stage
Runge–Kutta tableau have order fourteen and actual ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20).
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the largest clock-invariant subspace of \(M_4\).
Assume \(\dim U=0\). We prove two separate propositions:

1. The support of \(M_7\) strictly contains that of \(M_6\).
2. In this strict-support case the cyclic and multiplication
   ingress in §§1,3 holds. If \(f_5=4\) and the true affine
   \(M_2\) coefficient has a zero on an actual cyclic label,
   there are exactly fourteen distinct cyclic labels and
   at most two cyclic raws at that pole. The true quartic
   trace is scalar there as well as away from it.

No remaining regular strict-support or active-pair layout is
excluded here. There is no terminal premise and no transfer
to a positive invariant dimension.

## 1. The actual reverse strip

The
[shared forward flags, §1](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags)
give \(D_1=0\), literal initial zero, \(C(2)\),
\(f_3=1,f_6=5,f_7=6\), the direct seventh scalar split,
and \(F_7=F_6+CF_6,\ E_7=E_6+CE_6\).
They use the present \(e_6,e_7\) and full \(E_{12}\),
not the older \(e_{11}=18\). In particular \(f_5=3,4\).
The true reversed primitive discrepancy in input degree
\(j\) lies in \(M_{j+1}\); \(Y=I-C\) and the reversed
transpose \(N\) advance the actual adjoint spaces.

The true ranks of \(M_4,M_5,M_6,M_7\) are \(4,5,6,8\).
If \(M_4\) or \(M_5\) were invariant, omit its earliest
same-clock pivots (preserving exact scalar moments because
it kills the unit). At the first two distinct proper
retained weighted labels \(a,b\) test the anchored
\(x(x-a)(x-b)\mathcal P_1\) input through degree four.
The two independent primitive evaluations cannot fit
the one-dimensional projected exit plus its omitted
advance, all in the next space. If \(M_6\) were invariant,
the analogous anchored three-label \(\mathcal P_2\) test
through degree six gives rank three in the two-dimensional
next space. Independence is the primitive double-root
argument; existence of enough proper weighted labels
is the positive square of their anchored nodal hull.
Thus all three spaces are noninvariant and
\(M_5=M_4+YM_4,\ M_6=M_5+YM_5\).
The actual kernel of the next clock exit in \(M_6\)
is exactly \(M_5\), since it contains \(M_5\) and is
proper. Likewise the exit kernel in \(M_5\) is \(M_4\).
Every invariant subspace of \(M_6\) is therefore
in \(M_4\), so there is none.

For completeness, the descending spaces in \(M_6\)
whose first \(j\) clock multiples stay in \(M_6\)
drop by one at the first cut. Every subsequent drop
is at most one by the injection of successive
quotients induced by the clock. A stall would be
an invariant subspace, so the final one-dimensional
space gives a generator \(\xi\) with six independent
clock powers, independence again by no invariant
subspace. The exit kernels identify the earlier
bands, giving (now displayed with forward \(C\))
\[
 M_4=\xi\mathcal P_3(C),\quad
 M_5=\xi\mathcal P_4(C),\quad
 M_6=\xi\mathcal P_5(C),\qquad
 B_*:=M_6+CM_6=\xi\mathcal P_6(C)\subset M_7.
\tag{1}
\]
Here \(B_*\) has rank seven, codimension one in
\(M_7\); we never identify it with \(M_7\).
By the true first two clock advances from \(M_2\)
into \(M_4\), its original generator is
\(q=\xi m(C)\) with \(m\) affine: otherwise the
polynomial representing \(C^2q\) has degree at
least four and at most five on at least seven
distinct head labels. This uses neither a chosen
actual value of \(D_2\) nor a terminal hypothesis.
A nonzero local \(q\) is impossible in cyclic \(M_4\);
hence \(M_3=\operatorname{span}(q,Cq)\).

The signed \(\xi\)-moments vanish through degree
twelve by (1) and the true scalar \(\mathcal P_6\)
space. If any numerical pool is nonzero, there are
at least fourteen such pools by Vandermonde.
If all pools vanish, let \(V\) be the local span
of the nonzero \(\xi\)-restrictions, of dimension
\(n\), the number of actual head labels. It contains
\(M_6,B_*\) and kills the unit. The true degree-six
primitive errors after projecting \(V\) have rank
at most \(1+(n-6)\): the \(M_7\) term loses \(B_*\),
and the omitted \(NV\) term loses the image of
\(M_6\subset V\), already inside \(M_7\).
The three anchored primitive detections just used
give rank three. Thus in this case \(n\ge8\)
as well. No raw sign assumption is used.

## 2. Proposition 1: exclude equality of physical supports

Write \(R=\operatorname{supp}\xi\) for the whole physical
support, and suppose \(M_7\) has no entries outside \(R\).
Every outside axis is then in \(E_6\) and unweighted:
a weighted \(E_6\) axis with scalar model \(P\) would
make \((x-c_i)P\) pure at grade seven by multiplication
by \(C-c_i I\), contrary to the direct split unless
\(P=0\), which is incompatible with that weighted
axis. Each unweighted \(E_6\) axis is pure by the
ordinary degree-six Gram. Their span \(K_0\) is genuinely
invariant in \(F_6\).

For \(f\in F_4\), the genuine product
\(q\odot f\in M_6\) uses \(4+7=11\), and
\(b\odot f\in M_4\) uses \(4+9=13\).
Write \(q\odot f=\xi P(C)\) and \(b\odot f=\xi T(C)\);
\(\deg P\le5,\deg T\le3\) by (1). The whole physical
identity \(bP(C)=\xi m(C)T(C)\) holds outside \(R\)
as well because every exterior weight is zero.
Testing against \(P\) gives \(\int_0^1 P^2=0\).
The two degree budgets are at most ten ordinary
and nine signed. Thus \(f\) is supported on the
pure exterior axes and possibly the one numerical
zero of \(m\) on \(R\). Subtract its \(K_0\) part to
isolate the actual single-clock pure profile in \(F_6\).

If \(f_5=3\), the
[fifth-three forward argument, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-trace-census/README.md#1-forward-bands-and-the-actual-local-sixth-gain)
gives \(F_5=F_4+CF_4\) and forbids invariant \(F_5\);
its forward bands need no reverse core. The just
isolated \(F_4\) support puts its entire clock step
inside a genuine invariant subspace of \(F_6\),
of dimension at most three by the original outgoing
three-detector cap. Then \(F_5\) would itself equal
that invariant space, contradiction.

If \(f_5=4\), map \(F_5\) to the rank-one quotient
\(M_7/B_*\) by \(f\mapsto[q\odot f]\), a true
\(5+6=11\) pairing. On its kernel
\(q\odot f=\xi P(C)\) with \(\deg P\le6\), while
\(b\odot f=\xi T(C)\in M_5\) by \(5+8=13\),
\(\deg T\le4\). The same all-row contrast and
positive square use degrees at most twelve ordinary
and eleven signed. Thus the kernel is supported
on \(K_0\) plus the numerical pole. Subtract \(K_0\)
from its actual pure profiles to obtain the
invariant space of their pole parts, and adjoin
\(K_0\). This is an invariant subspace of \(F_6\)
containing the kernel of rank at least three;
the cap three gives equality. It is therefore a
true grade-five invariant subspace \(V_f\)
and \(F_5=V_f+\mathbb Rw\).

The true unit exits give \(F_6=V_f+w\mathcal P_1(C)\)
and \(F_7=V_f+w\mathcal P_2(C)\).
Causal projection of \(V_f\) pays exactly the
[weighted refunded five-debut lemma, §§2–3](../dirk14-width-twenty-low-nineteen-last-double-cyclic-complete/README.md).
Its actual scalar primitive bands through degrees
five and six are the affine and quadratic head
caps, since the omitted \(V_f\) advance is in
\(F_6\); the marked head advances have these caps
as well by their genuine grades. The literal first
forward zero is retained, all nonpole cyclic raws
are untouched, and there are at least five
distinct proper base-live labels (at least eight
head labels, excluding at most the pole and zero).
The lemma permits base-zero residuals and does
not require an older \(M_3\) or any literal terminal
clock. It excludes this case, including an actual pole.
Thus equality of physical supports is impossible.

## 3. Proposition 2: strict trace and the active-pole calibration

Now \(M_7\) has some nonzero entry outside \(R\).
Its vectors supported entirely on \(R\) are exactly
\(B_*\) by codimension one. In particular the actual
trace \(E_6|_R\) has dimension \(|R|-7\).
A clock-local physical relation killing \(E_6\)
also kills \(E_9\): dualize the unit clock steps
from \(M_6\) to \(M_5\) and \(M_5\) to \(M_4\),
and use \(E_7=E_6+CE_6\). Such a relation would lie
in the cyclic \(M_4\) and hence is zero. In particular
the grade-six trace on each local block of \(R\) is
full row rank.

For \(f\in E_3\), every \((C^j\xi)\odot f,\ 0\le j\le3\),
kills \(E_6\) by \(3+6=9\), using the actual \(M_4\)
band, and has support in \(R\). Thus the trace equals
a polynomial \(P\in\mathcal P_6\) whose first three
clock shifts still fit \(\mathcal P_6\). Since at least
eight head labels detect the first excessive degree
seven, \(\deg P\le3\). Thus \(E_3|_R=\mathcal P_3\).
Also \(q\odot E_5\subset B_*\) by its genuine \(5+6=11\)
pairing and its support. For \(f\in E_4\) the numerator
in \(q\odot f=\xi P(C)\) has degree at most five,
since that product belongs to \(M_6\).
These are numerator bounds, not a blanket claim
\(E_4|_R=\mathcal P_4\) for a regular affine coefficient.

Suppose now \(f_5=4\) and \(m(\rho)=0\) at an actual
head label \(\rho\). Dividing the numerator from
\(q\odot E_5\subset B_*\) by its actual factor \(m\)
gives the scalar \(\mathcal P_5\) trace away from
\(\rho\). Subtract the actual scalar polynomial
from the true \(E_5\) vector; the residual trace
is supported on the pole raws of \(R\). Call its
space \(V_\rho\). This gives the true
\(E_5|_R=\mathcal P_5+V_\rho\); both parts have
the respective genuine grade-five lifts on \(R\).
Since \(f_5=4,\ f_6=5\), the true outgoing two-detector
argument gives \(E_6=E_5+CE_5\), hence
\(E_6|_R=\mathcal P_6+V_\rho\). These sums are
direct: there are at least seven distinct off-pole
labels. Off-pole repeats are impossible by the
just proved local rank, so every off-pole label
has one raw and a nonzero signed pool.

At the pole the full local grade-six trace is
\(\mathbb R1_\rho+V_\rho\). The space \(V_\rho\)
kills the \(\xi\)-sum by the actual \(M_7\) pairing;
full local rank then makes it the \(\xi\)-sum-zero
hyperplane, of dimension \(r_\rho-1\) on the
\(r_\rho\) pole raws, and the \(\xi\) pool there
nonzero. If \(n\) is the number of actual labels,
\(\dim E_6|_R=7+(r_\rho-1)=|R|-7=n+r_\rho-8\),
so \(n=14\).

There is a lower-grade square test that does survive
the fourth double. The \(q\odot E_4\subset M_6\)
numerator divided by \(m\) gives \(\mathcal P_4\)
off the pole. Subtract that genuine scalar
grade-four polynomial. The remaining trace on \(R\)
is a pole vector \(u\in V_\rho\). Multiply its
actual grade-four lift by any actual grade-five
lift of \(v\in V_\rho\). The genuine product is
grade nine; testing with \(\xi\in M_4\) gives
\(\sum_{\rho}\xi_i u_i v_i=0\). Entries off
\(R\) do not enter, so this is a statement on the
actual pole raws, not a polynomial extrapolation.
The diagonal \(\xi\)-form is nondegenerate there,
and its restriction to the orthocomplement of
\(1_\rho\) is nondegenerate because
\(\sum_\rho\xi_i\ne0\). Thus \(u=0\).
We obtain \(E_4|_R=\mathcal P_4\), even on the
active pole.

This is not the
[old cyclic last-double square](../dirk14-width-twenty-low-nineteen-last-double-cyclic-complete/README.md#1-strict-support-extension-the-local-grade-five-square)
for two grade-five lifts: bare \(\xi\) here only
kills \(E_9\), and \(M_3=q\mathcal P_1\) vanishes
on the pole. Testing \(V_\rho\) against itself at
grade ten with \(\xi\) would be unearned.

## 4. At most two actual pole raws

The map \(F_5\to V_\rho\) given by the local
part of its actual trace is surjective, since
scalar grade-five polynomials have no such part
and \(E_5\) is their sum with \(F_5\).
It kills both \(F_4\) and \(CF_4\) by the exact
quartic trace just proved. Thus \(r_\rho-1\le
f_5-f_4\le2\).

If \(r_\rho=3\), equality gives \(f_4=2\)
and the kernel of this map is \(F_4\), which
is therefore invariant. Its scalar quartic
trace on fourteen distinct labels must be zero:
a nonzero polynomial cannot stay within the
degree-four cap under all clock powers.
The genuine \(b\odot F_4\subset M_4\) forces
every weighted exterior value zero too.
Let \(K_0\) be the span of zero-weight axes
outside \(R\) except the possible literal
initial row. Such axes are in \(E_7\);
their scalar moments vanish and their scalar
model is anchored at zero, so by the positive
Gram and clock exit they are pure \(F_6\).
The initial row itself has zero value on all
pure profiles. Thus \(F_4\subset K_0\).
The
[forward cap at \(f_4=2,f_5=4\)](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-four-complete/README.md#1-the-true-fifth-trace-and-its-maximal-forward-core)
gives invariant rank \(z\le2\), independently
of the reverse data. Hence \(K_0=F_4\) has
rank two. There are four exterior raws
(\(|R|=13+3\)), so the number of weighted
exterior raws plus the possible literal
initial zero-weight exterior raw equals two.

For \(f\in F_5\) let \(P_f\in\mathcal P_5\)
be its scalar trace off the pole, and set
\(Q_f=(x-\rho)P_f\). This is independent of
a lift: the off-pole labels determine \(P_f\).
Write the actual \(b\odot f=\xi T_f(C)\) with
\(\deg T_f\le4\). On all of \(R\) the contrast
\(b Q_f(C)-\xi(C-\rho)T_f(C)\) vanishes,
including the pole. Thus for every \(\deg p\le7\)
\[
  \int_0^1 Q_f(x)p(x)\,dx
         =\sum_{j\ {\rm weighted\ outside}\ R}
                  b_j Q_f(c_j)p(c_j).
\tag{2}
\]
The signed moment budget is \(1+4+7=12\);
the ordinary one is \(6+7=13\).

The real space of such \(Q_f\)'s has dimension
at most one. For just one weighted exterior row,
its amplitude in (2) already determines \(Q_f\)
by the positive degree-six Gram. For two rows,
orthogonality to \(L_7\) in (2) is a nontrivial
amplitude constraint unless both exterior
clocks are Gauss roots. If they coincide their
combined amplitude is already one-dimensional.
Otherwise suppose both distinct clocks are Gauss.
There is no initial zero-weight exterior raw
in the two-weight case, and a Gauss clean
cannot have clock zero. Thus the initial
zero belongs to \(R\). We have \(Q_f(0)=0\),
by the factor if \(\rho=0\), and otherwise
by the genuine first pure value \(P_f(0)=0\).
The two amplitudes reproduce \(Q_f\) as the
linear combination of the degree-six reproducing
kernels at the two clocks. Each kernel at a Gauss
root \(a\) is a nonzero multiple of
\(L_7(x)/(x-a)\), by orthogonality to
\((x-a)\mathcal P_5\). Its value at \(0\) is
nonzero, since \(a\ne0,\ L_7(0)=-1\).
Thus the \(Q_f(0)=0\) read is an actual
nontrivial constraint in this case too.

The kernel of \(f\mapsto Q_f\) now has rank
at least three in \(F_5\). Its profiles vanish
on all off-pole cyclic rows, on weighted
exterior rows by \(b\odot F_5\subset M_5\),
and at the initial zero. Thus their only
support is in the actual \(K_0\) axes and the
pole raws. Subtracting the genuine \(K_0\)
entries leaves a single-clock pure vector
in \(F_6\), so the whole kernel lies in a
genuine invariant subspace of \(F_6\).
Its rank at least three contradicts the
same forward cap \(z\le2\). Therefore
\(r_\rho\le2\).

The argument is source-only, including the use
of the previously proved refunded lemma; no
comparison-prime or role sweep is added. The
one- and two-raw active-pole possibilities in
the present strict-support tuple are not
assigned the old grade-ten square exclusion.
