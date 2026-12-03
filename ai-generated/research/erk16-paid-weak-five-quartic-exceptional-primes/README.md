# Three exceptional weak-five quartic fibres: the actual inner tests

In the original weak-five case of the
[paid physical ingress](../erk16-paid-physical-weak-ingress/README.md),
there are five actual contrast rows: the physical origin and,
in strict chronology, the nonorigin clocks \(u,a,h,z\). Write
\(q(X)=Q(1-X)\), \(v=1-z\), and \(Z_2=(X-a)(X-h)\). All four
nonorigin clocks are distinct and avoid 0 and 1. We use the
four previously stated outer stopped tests and the six exact
global moment tests, together with the following two actual
inner tests. The conclusion of this packet is specific to
the three prime characteristics left by the
[projection cutoff](../erk16-paid-weak-five-quartic-projection/README.md).

## The two inner factors are earned before the scalar replay

Use the actual grade-four source \(\theta=q(c)-w-g\) from
§4 of the physical proof. It is zero off the five original
contrast rows and possibly the terminal. At the second
nonorigin contrast row, of clock \(a\), its only possible
strictly earlier nonzero coordinates are the origin and the
row of clock \(u\). The multiplier \(X(X-u)\) kills both.
The genuine forward grade-seven primitive read, with
multiplier degree two, therefore gives
\[
                          I_{0,a}(X(X-u)q)=0.
\]
The terminal cannot be a predecessor. The pure part of the
read vanishes on that same actual contrast row, as proved in
the paid ingress.

For the actual reverse read at the penultimate contrast row,
of clock \(h\), the only strictly later nonzero contrast
coordinate of \(V\) is the row \(z\). The multiplier
\(R(Y)=Y-(1-z)\) in the reflected clock kills it. Strictness
thus makes \(N(R(y)V)\) zero on the \(h\)-row. The paid original
reverse identity from §3 of the ingress has multiplier degree
one and the same nonzero \(b_h\); it gives the corresponding
anchored primitive at \(1-h\). Reflecting yields exactly
\[
                          I_{h,1}((1-X)(z-X)q)=0.
\]
Neither derivation orders numerical values or substitutes a
scalar tableau. These proofs are unchanged in every paid
field. The replay will in fact find each inner test sufficient
by itself at the three remaining pairs, but checks both.

## All geometric pairs, followed by the exact inner locator

The projection cutoff identifies the three primes and the
three degree-531 integer quotient polynomials. Reduce them
in the relevant prime field and compute their monic gcd.
It is linear in each of the three cases. The allowed outer
parameters are among the roots of this linear polynomial
and the seven-degree hull. The replay verifies the degree
and obtains *all* roots (eight distinct allowed choices)
by factoring over the prime field and passing to a splitting
field of the computed degree. Thus every geometric outer
pair is included even when the original coefficient field
has larger degree or is infinite.

At each of the 64 ordered pairs the replay computes the
actual four-by-five \(q\)-kernel. There are 57 one-dimensional
and seven two-dimensional kernels at each prime. For every
two-dimensional kernel, the finite affine-line Hankel minors
have gcd 1 and the point at infinity has a nonzero minor, so
none survives. Of the other pairs, exactly one survives the
outer and global rank test, the displayed diagonal \((u,v)\);
all others have a nonzero three-row minor. The kernel of its
actual six-by-three Hankel matrix is one-dimensional. Hence
its exactly computed monic quadratic is the required \(Z_2\)
up to a scalar, over any extension.

For this surviving pair, the anchored primitive of
\(X(X-u)q\) and \(Z_2\) have gcd 1. The primitive of
\(Y(Y-v)q(1-Y)\), after evaluation at \(Y=1-X\), also has
gcd 1 with \(Z_2\). These are formal polynomial primitives
with paid denominators. Thus the putative genuine roots
\(a,h\) cannot satisfy the respective stopped equations,
even after any field extension. This proves the claimed
three-prime exclusion without relying on finite-prime-field
points as proxies for geometric roots.

Run **python3 replay.py** with SymPy and python-flint, with
the pinned projection and projective filter as adjacent folders.
Only the exact three quotient polynomials are reconstructed
in this replay, not the large second-level resultants.
