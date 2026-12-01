# ERK12 width 18, minimum rank: no numeric zero before the first completion

This is the complementary written Q=0 branch of the original real
minimum rank-three-unit chart. In this branch **no exterior numeric
zero occurs strictly before the first fixed-clock completion**.
There may still be a foreign zero later, including between the two
completions. This is an exact characteristic-zero scalar certificate
and its written physical use, not a native Lean endpoint or a full
width-18 exclusion.

Run `python3 -B replay.py` (standard library only). The independent
early-numeric-zero packet uses a different first-contact pencil,
and is not an arithmetic assumption here.

## Three linear equations and the true first-contact pencil

Use the original eight exterior positions, the five genuine original
D-roots, and the actual first two distinct completed roots a,b by their
second physical reads. These counts and chronology are native in
`MinimumQZeroOpeningChronology` and `MinimumQZeroTwoCompletions`.
Here `D(X)=132X⁵−330X⁴+300X³−120X²+20X−1), and J is the
zero-constant primitive. Let `P`, degree at most four, be the
nonzero interpolation of actual first head reads on all five roots.
All five initial head reads are nonzero. All five first reads occur
before the first completion. Prior to the first completion no fixed
mark is repeated, and by this branch guard no foreign zero lies there.

As in the complementary branch, the first grade-five input with scalar
`XP` and head `−X` is cleared on the original prefix, including the literal
physical origin. It is a genuine grade-five input, with original core
mask. Through the completion of a, strictness sets its actual A image
to zero. Its actual grade-six scalar primitive hence satisfies
`J(XP)(x)=Ψ(x) P(x)` at the five opening labels, with `deg Ψ≤2`.
On the two distinct actual head amplitudes at a the same nominal
level forces `Ψ(a)=0` and `J(XP)(a)=0`. Thus for some linear
polynomial `L` one has

```
J(XP)(x) = (x−a) P(x) L(x)  at every fixed root x.   (1)
```

A second grade-five input uses the scalar `P+P(0)D` and constant
head `−1`. Its scalar is correctly anchored at the literal physical
origin because D(0)=−1; the actual quartic head also vanishes there
by the genuine pure-origin theorem. On all other exterior
predecessors it matches because the scalar equals P on D-roots and there
is no foreign numeric zero. Clearing the same actual masks and
reading the independent pair at the completion of a gives

```
J(P+P(0)D)(a)=0.                                    (2)
```

The next grade-six contact is the scalar `X(X−a)P` and head
`−X(X−a)` prior to the second completion b. The factor at a clears
both of its physical reads. The factor X clears any intervening foreign
numeric-zero row, without identifying the head there with P(0).
No third mark completes before b. Strictness, actual grade-seven
clock spread, and the original F7 scalar aliases give

```
J[X(X−a)P](a) J(XD)(b) − J[X(X−a)P](b) J(XD)(a)=0.  (3)
```

Explicitly, the nominal grade-seven scalar G vanishes at a and b
by the independent reads at both. The true F7 alias `G−J[X(X−a)P]`
lies in the span of `(X−1)XD` and `J(XD)` by the origin and
five ordinary HasOrder moments, so (3) follows without division.
This step uses the actual original E7=E6+C E6, not reduced ordinary
order. Its native scalar-alias and causal trace ingredients are
`MinimumQZeroGradeSevenAliasActual` and `MinimumGradeSevenCausalTrace`.

For each a,b, rows `J(XP)(a)=0`, (2), and (3) are three exact
linear equations in the five coefficients of P. On their
two-dimensional kernel, write P=uP₀+vP₁ in a pivot basis.
For x a fixed root put `U(x)=(x−a)P(x)` and `F(x)=J(XP)(x)`.
By (1) all triple determinants with columns `F(x), U(x), xU(x)`
vanish. Use the four triples of the four fixed roots other than a.
Each determinant is a homogeneous cubic in u,v; no division by
P(x) or U(x) is used.

## Exact lift for the actual unknown real method

Use the number field containing the five exact D-roots. They are
all integral at a place above either split prime in the replay
because the monic D/132 has integral coefficients at it.
The five reductions are distinct and exhaust the five split
residue roots, since the monic root product reduces and is separable.
Thus every actual ordered distinct pair a,b and every one of its
triple tests specializes to the enumerated exact data, with no
assumption on the rationality or ordering of the original clocks.

For each reduced ordered pair the three constant rows have a
nonzero 3-by-3 pivot minor. Lift these same pivot columns to the
local coefficient ring at the chosen place; their determinant
is a unit there. Therefore they solve for three exact
coefficients in terms of the two free coefficients, with integral
kernel basis and reduction exactly the reported normalized pivot
basis. This gives a basis after any characteristic-zero field
extension, in particular for the actual real coefficients of P.
Only coefficients of the linear forms and cubics are being reduced;
the unknown u,v are **not** assumed integral, algebraic or rational.

The four homogeneous cubic coefficient rows themselves make a
4-by-4 matrix. Its exact modular rank is four in all pairs, so
its determinant is nonzero at the chosen place and the same
matrix has exact rank four over the number field and over the reals.
Thus these four forms span the whole homogeneous degree-three
space. A common root would force both u³ and v³ to vanish, so
u=v=0, impossible because P≠0. This lifts the certificate using
only rank minors, with no nonlinear root-lifting argument or
floating approximation.
