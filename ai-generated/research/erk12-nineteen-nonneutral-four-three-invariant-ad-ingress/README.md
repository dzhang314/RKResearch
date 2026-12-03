# The invariant Ad remainder has exact third rank two and a split at fourth grade

**Result.** Consider the original protected real strict nineteen-stage
ordinary order-twelve ERK nonneutral \((r,q)=(4,3)\) chart, with
\(bA=bY,\ (bA)_{18}\ne0,\ (f_5,f_6)=(5,7)\),
\(F_6=F_5+CF_5,\ (\dim L_4,\dim L_5)=(4,5)\), and
\(BF_6\not\subset K\) in the notation of the
[original Cauchy structure](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md).
Put \(d=Ac-c^2/2\) and assume \(Ad\in U\) for the genuine
three-dimensional invariant room of \(F_6\).
Then \(F_3\subset U\) and \(f_3=2\); in particular a
different genuine cubic head cannot replace \(Ad\) in
the previously excluded escaping chart.
The two possible actual fourth-grade structures and
some literal inlet constraints are given below.
This is a necessary rank and support result, not an
exclusion of the remaining invariant-\(Ad\) cell.

Use grade equal to rooted size minus one.
Write \(V=F_3\). The
[terminal full-spread theorem](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
gives \(f_4=3\) and the actual
\(F_6=U+w_0P_3(C)\), with at least six effective \(w_0\)-head
labels modulo \(U\).
The true \(F_5\) is inside \(U+w_0P_2(C)\);
we do not assume it equals this nominal six-dimensional
room. In this packet \(B=\operatorname{diag}(b)\),
\(C=\operatorname{diag}(c)\), and \(Y=I-C\).

## 1. A strict quadratic defect cannot live in an invariant pure room

More generally, suppose a subspace \(V_0\) of the true
pure room is invariant under both \(A\) and \(C\), and
contains \(d\). Then \(b\) kills \(V_0\).
If \(c\notin V_0\), take the least physical \(i\)
for which its actual prefix restrictions no longer
match \(V_0\). The clock-invariance supplies true
localization on every numerical fibre, by the ordinary
diagonal interpolation projector in \(C\).
Every clock component other than the \(i\)-th can be
matched on this prefix from the previous matched prefix.
Thus failure is on the \(i\)-th numerical fibre, and
that clock is nonzero (its zero-fibre scalar target
would be identically zero). There is a row \(r\)
supported through \(i\) on that single fibre, killing
\(V_0\) and with \(rc\ne0\).
To see this directly, apply a linear functional
separating the target from the restricted local
subspace and extend by zero.

Choose \(u\in V_0\) agreeing with \(c\) through \(i-1\).
Strict causality gives equality of \(Ac\) and \(Au\)
through \(i\), and \(Au\in V_0\), hence \(rAc=0\).
Since \(rd=0\), \(rc^2=0\); but the one-clock support
makes \(rc^2=c_i rc\ne0\), a contradiction.
If instead \(c\in V_0\), then \(bc=0\), contrary to
the ordinary order-two moment \(bc=1/2\).
This is an original-tableau argument; it does not
assert order preservation of any quotient, or use
the signs of the original \(b_i\).

## 2. Earn all of \(F_3\subset U\) and its exact rank

The true \(d\) lies in \(U\): its clock marks up to
four are paid in \(F_6\); a nonzero polynomial head
coefficient modulo \(U\) would overflow degree three
under those marks, and a degree-four overflow
cannot vanish at the six effective labels.
In particular \(d\ne0\), by §1 with the zero room
if needed. Now suppose a genuine grade-three
\(w_1\) were outside \(U\).
Its first three true marks belong to \(F_6\), so the
same argument makes its head coefficient constant
modulo \(U\), nonzero. Thus \(w_1,Cw_1\) are independent
modulo \(U\), both in \(F_4\).
Together with \(d\) they span the actual rank-three
\(F_4\), and \(F_4\cap U=\mathbb R d\).
But \(Cd,Ad\in F_3\cap U\) by true grading and the
assumption on \(Ad\). This makes \(\mathbb R d\)
invariant under \(A,C\), a contradiction to §1.
Thus \(V=F_3\subset U\).

If \(f_3=1\), the same \(Cd,Ad\) argument makes
\(\mathbb R d\) invariant. If \(f_3=3\), then
\(F_3=F_4=U\) and \(AU\subset F_4=U\), again impossible.
Therefore \(f_3=2\).

The actual coordinates 2 and 3 jointly distinguish
\(V\). Width nineteen excludes a literal duplicate
by the written real width-eighteen floor, so
\(\theta=c_2\ne0\) and \(d_2=-\theta^2/2\ne0\).
If \(A_{32}\ne0\), then the actual
\((Ad)_3=A_{32}d_2\ne0\) and \((Ad)_2=0\);
\(d,Ad\) give independent reads at 2/3.
If \(A_{32}=0\), then \(t=c_3\) is neither 0 nor
\(\theta\), since either would duplicate the
corresponding actual padded row. Now \(d_3=-t^2/2\ne0\)
and \(d,Cd\) distinguish the two actual clocks.
These are both true grade-three pairs;
no grade-four head or repeated stage is used.

## 3. The actual fourth-grade alternatives

If \(F_4=U\), then \(AV+CV\subset U\).
At least one of the \(A\)- or \(C\)-marks adds a true
direction to \(V\), or §1 would apply to \(V\).
Hence \(U=V+AV+CV\).
Moreover \(AU\not\subset U\) by §1, and \(V\)
is in the kernel of \(A:U\to F_5/U\).
Thus the actual \(A\)-escape of \(U\) modulo \(U\)
has exactly one dimension, while \(F_5/U\) has
dimension two. The full sixth spread entails
\[
                 (F_5/U)\cap C(F_5/U)=0
\]
inside the true \(F_6/U\): both degrees have dimension
two after clock marking, so a shared head dimension
would make their sum smaller than four.
This is an actual two-dimensional head plane of
polynomials of degree at most two, not a hidden
rank-three room at grade five.

Otherwise \(F_4\cap U=V\) and \(CV\subset V\).
The room \(V\) cannot be \(A\)-invariant, so, for
a choice \(u\in V\setminus\mathbb R d\), put
\(w_4=Au\) (subscript here names its genuine grade,
not its physical fourth value). Then
\(F_4=V+\mathbb R w_4\), \(w_4\notin U\).
Both \(w_4,Cw_4\) are paid in \(F_5\).
If \(F_5\) contained all of \(U\), they and \(U\)
would span \(F_5\), so the full spread would stay
in the at-most-six-dimensional \(U+w_4P_2\).
This contradicts \(f_6=7\). Thus \(F_5\cap U=V\);
its image in the nominal head \(w_0P_2\) has all
three dimensions. The head of \(w_4\) itself may
have degree one, not necessarily be constant.

Two localized products are useful in this escaping
fourth-grade case. For any \(v\in V\), each localized
piece \(v^\xi\) at clock \(\xi\) is genuine grade
three, by \(CV\subset V\). Products \(v^\xi v'^\xi\)
are genuine grade six and lie in \(U\), because
a one-clock head coefficient of degree at most
three vanishes at the other effective labels.
Also
\[
                         v^\xi w_4\in U .                   \tag{1}
\]
Indeed this product is genuine grade seven and
one-clock. It is killed by the actual \(L_4\).
In the original genuine \(q=3\) adjoint structure,
\(W=L_5=K+\ell P_2(Y)\) and \(L_4=K+\ell P_1(Y)\).
Consequently \(W\) also kills this particular vector,
since its support is one numerical clock and
\(\ell\) already kills it. It lies in actual \(E_6\).
Its ordinary scalar pool is zero:
\(Bv^\xi\in K\) by the true \(BU\subset K\), and
\(w_4\in E_6\subset K^\perp\).
All its ordinary marks through degree five vanish
by support. A genuine grade-six model of this
anchored vector is \(X R(X)\), \(\deg R\le5\),
because its literal origin read is zero.
The order payments give \(\int_0^1 X R(X)^2\,dX=0\).
Over the reals this makes the model zero, so the
product lies in \(F_6\), and one-clock locality puts
it in \(U\). This proves (1) without identifying a
numerical \(\mathcal H\)-projection with a graded
vector. Reality enters here via that positive Gram;
the earlier rank split did not require it.

Finally, because \(V\) is \(C\)-invariant and its
actual reads on 2/3 are independent, its whole
support is on those one or two numerical clocks
(the two reads determine every pure \(v\)).
If literal physical 4 is outside its support,
its clock is nonzero. Otherwise at that row
the genuine \(d\) and \(Ac^2-c^3/3\) give zero
first and second positive-power tap moments.
For distinct nonzero \(\theta,t\) these kill
both nonorigin taps; at \(t=0\) also use
\(Ad_4=0\) and \(d_3=A_{32}\theta\ne0\);
at \(t=\theta\) use \(Ad_4=0\) and
\(d_3\ne d_2\) to split the equal clock.
In each case the row would copy the origin.
For nonzero \(c_4\) at an off-\(V\) row,
\(d_4=0\) makes \(Ac_4=c_4^2/2\ne0\),
and \(Ad_4=0\) makes its actual two raw taps
kill \(d\). The independent \(d,u\) reads on
2/3 force \((Au)_4\ne0\).
One may subtract \(V\) to clear the genuine
\(w_4\)-head vector through physical 3, without
changing this fourth read. That nonzero actual
head read does not assert a nonzero weight or
identify the extra local \(U/V\) coordinate.

This is written exact stage algebra. Both actual
fourth-grade alternatives remain open here, and
no native Lean or unrestricted width claim is made.
