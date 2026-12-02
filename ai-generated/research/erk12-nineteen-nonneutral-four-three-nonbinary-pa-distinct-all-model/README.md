# At the earliest distinct pair, one of the first three comparison heads is unmatched

**Result.** Retain all original real width-nineteen protected escaping
nonneutral \((r,q)=(4,3)\) assumptions in the
[distinct earliest grade-seven theorem](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-distinct-grade-seven/README.md),
including \(c_4=c_5=a,\ c_6\ne c_7,\ i_a=11\), and nonbinary later
\(a\)-fibre. At least one of literal physical stages \(3,6,7\) has
amplitude different from the genuine complementary model evaluated
at its own clock. In particular the unique spare nondirty component
is already used at one of their clocks (which may be \(e\)).
This excludes the all-three-model subcase, not the earliest chart
with an early unmatched stage.

Use the preceding actual normalization \(x=c/t,\ t=a/2,\ A_0=A/t\),
\(V=w/w_3,\ W=A_0((x-1)V),\ H=X^2(2-X),\ G=X^2(X-2)^2\), and
\(E=e/t\). Let \(S=x_6,T=x_7,\ Z=x_8,Y=x_9\). The true physical tenth
failure is pure-six zero; \(Z,Y\) are the two fixed scalars of that
theorem and different from each other and \(0,1,2,E\). Its true
driving moments are denoted \(M_0,M_1,M_2\). Let
\(W_h=W_0+W_1 H=X^2(X-1)(3X-7)/3\), with actual \(W_0,W_1\)
as in the [pure-six identity](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).

## 1. The true early model and the unique mismatch

Suppose stages \(3,6,7\) are all model. Since \(V_3=1\) at normalized
clock 1, the model is \(P_n(X)=P(tX)/P(t)\), for the monic
complementary cubic \(P\) of the other three fixed roots. The genuine
original early amplitudes at 6 and distinct 7 are \(H(S),H(T)\),
hence
\[
                   P_n-H=\kappa(X-1)(X-S)(X-T),\qquad \kappa\ne0.
\]
The replay checks its degree three and that its values at the already
fixed \(Z,Y\) are nonzero. In particular neither late clock is an
earlier comparison clock.

The true grade-five column
\[
 x(x-2)(P_n(x)-V)
                 -\frac{x_2(x_2-2)P_n(x_2)}{d_2}\,d
\]
vanishes on all dirty rows, on numerical \(0,2\), and at each model
row. Through physical 7 these tests account for every row, including
origin and raw 2. Its integral at pure physical 10 is
\(\Lambda=\int_0^E X(X-2)P_n(X)\,dX\ne0\), checked separately.
The strict predecessor sum therefore requires an unmatched
nondirty row at 8 or 9. Its nonzero clock is distinct from \(a,e\)
and from the other late clock. Away from \(0,a,e\), the genuine
terminal marker gives exact model equality on any fibre with no
\(U\)-read (there is no terminal coordinate in this prefix).
Thus the unique spare nondirty clock besides \(a\) is used by this
unmatched row. In particular not both 8 and 9 can be unmatched,
and there is no nonzero nondirty \(U\)-read at \(1,S,T\) or the
other, matched late clock. This conclusion does not assume that
an arbitrary model row lacks a \(U\)-read; it uses the actual
earlier three models, the nonzero tenth primitive, and the
disjoint true spare clock.

## 2. Fix the actual quadratic and exclude each orientation

The actual grade-five relation has \(W-VL(x)\in U\) for a
quadratic \(L\), as in the
[first-five quadratic proof](../erk12-nineteen-nonneutral-four-three-nonbinary-first-five-a-timing/README.md).
On the three nondirty model clocks \(1,S,T\), the true lifted
\(W\)-reads are \(W_h\) there, and the \(U\)-read is zero.
Equivalently the quadratic is characterized by
\[
                         H L\equiv W_h\pmod{P_n-H}.              \tag{1}
\]
Indeed all three comparison reads are nonzero \(H\)-values and
the roots are distinct in the actual chart. Define
\[
                     \mathcal F=W_0+(W_1-L)P_n .
\]
Where a nondirty stage is model and the \(U\)-read is zero,
the genuine corrected grade-five read is \(\mathfrak D=-\mathcal F(x)\).

If physical 8 is model, it has no \(U\)-read here, but
\(\mathfrak D_8=0\) by the distinct sixth/seventh path theorem.
The checked \(\mathcal F(Z)\ne0\) contradicts this.

Otherwise physical 8 is unmatched, and physical 9 is model
with zero \(U\)-read. Thus
\[
       \mathfrak D_9=-\mathcal F(Y),\qquad
       g_9=(Y-2)(P_n(Y)-H(Y)).
\]
At pure tenth, let \(\lambda_9=(A_0)_{10,9}\). The genuine
twofold and exact marked onefold advances give respectively
\(\lambda_9\mathfrak D_9=(5/4)M_2\) and
\(\lambda_9(Y-Z)g_9=M_1-ZM_0\). Eliminating the original tap gives
\[
     (M_1-ZM_0)\mathcal F(Y)
            +\frac54 M_2(Y-Z)(Y-2)(P_n(Y)-H(Y))=0.               \tag{2}
\]
This is a different actual grade-six reading, compared at physical
10, not a second use of the row-8 \(W\)-equality. Its nonvanishing
completes this subcase.

## Exact replay and scope

Run `node replay.js` here. It recomputes the fixed \(Z,Y\), checking
their original solve denominators, all twenty orientations of the
distinct fixed roots, and \(P(t)\ne0\).
After making \(P_n-H\) monic via its original unit leader, (1) is a
three-by-three multiplication problem in its full cubic algebra.
The replay checks the determinant of multiplication by \(H\), uses
Cramer's rule for the coefficients of \(L\), and computes the two
gates without choosing real or residue roots \(S,T\). The reported
columns are the two clock denominators, the cubic leader, that
multiplication determinant, the cubic values at \(Z,Y\), the
genuine \(\Lambda\), the two \(\mathcal F\)-values, and the expression
in (2). The final columns give 177 mod 491 and 1165 mod 1373,
with no individual vanishing value.
At both primes the original fixed quintic splits simply; Hensel
lifting and the complete enumeration cover the original field as
in the preceding proof. All divisions use checked units, all
integration denominators are at most seven, and no free old tap
or stage value is specialized into a residue field.

If at least one of 3,6,7 was unmatched to start with, this proof
leaves it open. Since their clocks are distinct, nonzero, and
different from \(a\), such a mismatch forces the spare there
by the marker unless the clock is \(e\). At \(e\), an unmatched
harmonic nonzero amplitude also requires the spare by the local
square. No statement covers repeated sixth/seventh or later
failures, and no native Lean or global width conclusion is claimed.
