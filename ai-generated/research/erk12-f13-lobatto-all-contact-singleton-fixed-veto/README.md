# F13 all-contact singleton: exact fixed-old-set exclusion

This closes the singular branch of the
[all-contact Newton dispatch](../erk12-f13-real-all-contact-newton-dispatch)
in the specifically split F11 plus two old-row layout:
the F11 decoder has degree at most five and five literal
evaluation rows, and the old pair-zero rows are actual
arbitrary-column primitives of that F11 decoder.
These are the original physical conditions in the
[F11-to-F13 extension](../erk12-f13-seventh-eval-delayed-safe).
No proof is asserted for an arbitrary abstract degree-six
F13 decoder lacking that earlier literal structure.

The many-contact reduction gives five distinct
true Jacobi roots \(h,e,u,v,a\), where \(h,e\) are
the old horizons, \(u,v\) the two lower pair-zero
sites in chronological order (not scalar order),
and \(a\) the lone visible nonterminal.
In this branch \(a\) is itself old. The seven old
evaluation sites are therefore \(0,h,e,u,v,a,q\),
with only \(q\) initially unknown.

The arbitrary-column true primitive at the last old
stage \(e\) and its own strict diagonal force
\[
 I_e\bigl((X-q)K_*\bigr)=0,\qquad
 K_* = X(X-h)(X-u)(X-v)(X-a),
\]
because its column is the degree-six cardinal
on the seven old evaluation sites. This gives
\(q=I_e(XK_*)/I_e K_*\); the denominator is checked
nonzero in every assignment.

In the earlier five-evaluation decoder, the column
of the later pair-zero row \(v\) is
\(K_4/K_4(v)+k(X-v)K_4\), where
\(K_4=X(X-u)(X-a)(X-q)\) and \(k\) is some scalar.
Its literal integrals at both \(u\) and \(v\) vanish
by strictness and actual primitive truth. Thus
\[
   \det\begin{pmatrix}
    I_uK_4 & I_u(XK_4)\\
    I_vK_4 & I_v(XK_4)
   \end{pmatrix}=0 .
\]
Indeed the vector it kills is
\((1/K_4(v)-kv,k)\ne0\).
This step never divides by either primitive.
All 120 ordered assignments of the five simple
Jacobi roots are tested by exact outward isolation;
the determinant is uniformly separated from zero.
No numerical residual assumption or unknown
raw stage order is used.

## Replay

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
