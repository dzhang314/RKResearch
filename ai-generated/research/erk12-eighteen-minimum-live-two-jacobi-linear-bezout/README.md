# Exact linear simplification of the weight-X two-primitive cubic gate

This is a separately scoped characteristic-zero scalar certificate,
not a native tableau theorem. Let the monic degree-six pencil be a
normalized combination of the weight-X shifted Jacobi polynomials
`J6,J5` in `generate.py`. An omitted nonzero root `x` is not a root
of `J5` by the first exact Bézout identity. If a monic cubic `P`
uses three other distinct roots, then it divides

    M(X) = [J5(x) J6(X) − J6(x) J5(X)] / (X − x).

The displayed division is an exact polynomial identity. For each
chosen root its factor X−x is nonzero; by distinctness the product
of the three chosen factors divides M. Both primitive tests at x
imply the monic cubic shape

    X³ + u X² − (6/5) x (u+x) X + (3/10) x² u + (2/5) x³.

The linear solve for the two lower coefficients uses only x≠0 and
rational constants; its normalized determinant is −x/72. All three
remainder reads E0,E1,E2 of M modulo this monic cubic vanish. E0,E1,E2
are the descending X²,X,constant remainder rows, with rational scales
78/5, 13/25, 13/25 respectively. Let D1=E1+36x E0 and
D2=E2−9x² E0. Their squared-u leaders have ratio −2x/3, making

    3 D2 + 2 x D1 = L(x) u − N(x),   L(x) = −33 x⁴ J5(x).

The two available guards x≠0 and J5(x)≠0 make L nonzero.
Rather than evaluate a rational expression, multiply E0 by L³ and
D1 by L² and compare both cleared evaluations at Lu=N. They are
77 J5 F30 and 693 x² J5 G20 respectively. Each cofactor is exactly
nonzero under the known guards in any characteristic-zero field.
The certificate's second integer Bézout identity for F30/G20 has
a nonzero 144-digit right-hand side, contradicting a common root.
No root sign, real isolation, polynomial resultant, or arithmetic
claim about the physical tableau is needed for this scalar part.

Run `python3 generate.py` (SymPy) for all exact rational identities
and byte-equivalent JSON values, then `python3 check_integer.py`
(standard library only) to verify both integer Bézout identities
by independent coefficient convolution. The structural connection
to actual live-origin HasOrder and native Lean coefficient replay
are separate. All arrays in the JSON use ascending coefficient order.
