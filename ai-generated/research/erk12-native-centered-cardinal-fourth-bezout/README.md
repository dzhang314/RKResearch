# Exact centered fourth-opening determinant unit

The generated Lean source is split into an integer inverse leaf,
four separately normalized Laplace minors, and a short determinant
reduction join. Under the two actual centered clock equations
D(t)=H(t,s)=0, the latter verifies the degree-three coefficient
matrix has nonzero determinant. This applies in characteristic
zero. There is no compiler-dependent receipt, numerical root,
or field denominator assumption on the tableau.

The unit checks E0*K - C_H H(t,s) - C_D D(t) =
70606684463710163593216 over any commutative ring. The determinant
reduction shows the actual finite matrix determinant is 4500*E0
modulo those same equations. CenteredCardinalFourthData is the
separate verified source for its exact column reads.

Run python generate.py --emit FRESH with SymPy. This reruns the
exact arithmetic checks and emits the four source modules
(the already checked Data plus the three in this packet) into
an existing fresh directory. The source files are then checked
as follows, after the Data dependency and Mathlib imports, one
direct Lean thread per file:
1. ERK12NativeCenteredCardinalFourthUnit (5.657 seconds).
2. ERK12NativeCenteredCardinalFourthMinors (7.762 seconds).
3. ERK12NativeCenteredCardinalFourthBezout (2.435 seconds).

Pin: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The inverse leaf prints [propext, Quot.sound]; the final
reduction and nonzero theorem print just
[propext, Classical.choice, Quot.sound].
The actual original-stage cardinal binding is separate.
