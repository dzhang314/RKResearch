# Native scalar obstruction to two consecutive completions with one linear debit

Let f1 = X (X-a) and f2 = X^2 (X-a), with J the actual reviewed algebraic primitive. The exact two-read identity is

    24 (Jf1(a) Jf2(b) - Jf2(a) Jf1(b)) = -a^3 b^2 (b-a)^2.

The determinant is nonzero for any two distinct nonzero scalar clocks in characteristic zero. The actual degree-three separator is anchored at numeric zero, vanishes at a, and has primitive zero at a but not at b.

Now allow one additional linear functional Lambda on the anchored degree-five input room. If the first completion would force Jf(a)=0 for every such input with Lambda(f)=0, then any separator having Jf(a)=0 also has Lambda(f)=0: otherwise its cross with X gives an anchored counterexample with nonzero J read at a. A second completion cannot force Jf(b)=0 under merely the preceding functional and the extra vanished input read f(a)=0. This uses no finite grid, actual row count, or high-degree arithmetic. Attaching the two premises to true original rows is separate from this scalar packet.

Public imports: Primitive imports RKCert.ReviewedNative.GradedPrimitives; Obstruction imports Primitive. Replay pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeTwoCompletionPrimitive.olean" ERK12NativeTwoCompletionPrimitive.lean
    lean -j1 -M2200 -o "$FRESH/ERK12NativeTwoCompletionObstruction.olean" ERK12NativeTwoCompletionObstruction.lean

Direct checks 1.750 s and 1.268 s. Only standard axioms propext, Classical.choice, Quot.sound.
