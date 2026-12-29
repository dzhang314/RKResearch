# Direct construction at maximal ideals

The local and semilocal width theorems admit a common proof that never
passes to a localization. In fact, the intermediate result is stronger.

**Theorem.** Let \(R\) be a nonzero commutative unital ring, \(U_p\) its
feasible rooted-tree prefix module through order \(p\), and suppose that
\(U_p\) is finitely generated. For *any* maximal ideal \(\mathfrak m\)
of \(R\), there is an explicit stage matrix with entries in \(R\) itself
whose stage rows project to a basis of
\(U_p/\mathfrak m U_p\). Its number of stages is therefore exactly
\[
 \dim_{R/\mathfrak m}(U_p/\mathfrak m U_p).
\]
This does not assert that its rows generate \(U_p\) globally.

**Proof.** The key is to realize the necessary new root rows without
requiring the old stage rows to generate the preceding feasible module
over \(R\).

Suppose the existing stage rows span a submodule \(S\subseteq U_p\)
whose image spans the residue quotient. Thus
\(U_p=S+\mathfrak m U_p\). The determinant form of Nakayama's lemma,
applied to the finitely generated quotient \(U_p/S\), gives a single
element \(a\in\mathfrak m\) such that
\[
 (1-a)U_p\subseteq S.
\]
Consequently \((1-a^d)U_p\subseteq S\) for each integer \(d\geq 0\).

If \(z\in U_p\), the associated root row at cutoff \(p+1\) has
coordinates given by products of the entries of \(z\) indexed by
the branches at the root:
\[
 m_{p+1}(z)_{[u_1,\ldots,u_\ell]} \coloneqq \prod_{j=1}^{\ell}z_{u_j}.
\] Its dependence on a scalar multiplying
\(z\) has degree at most \(p\). The polynomial congruence lemma in
the earlier proof therefore gives
\[
 m_{p+1}((1-a^p)z)-m_{p+1}(z)\in\mathfrak m U_{p+1}.
\]
For a direct connection to the tableau lemma, realize \(z\) by any
finite tableau, append a stage reading its output coefficients, and
perturb only that last row by \(-a^p\) times itself. This is precisely a
matrix pencil perturbation of the form already covered by the lemma.

Now induct on \(p\), starting with the empty prefix. Restriction
\(U_{p+1}\to U_p\) is surjective, so the older rows remain independent
in the higher residue quotient. Complete them to a basis by choosing
root rows, using the recursive span description of \(U_{p+1}\). Each
chosen root row associated to \(z\) can be replaced by the congruent
root row associated to \((1-a^p)z\), and this latter vector is an exact
linear combination of old stage rows. Hence the root row is realized
by one new actual explicit stage. This produces a basis of the required
size. The matching lower bound is immediate from dimension. \(\square\)

## Semilocal consequence

If \(\mathfrak m_1,\ldots,\mathfrak m_t\) are all maximal ideals of \(R\),
set
\[
 N=\max_j\dim_{R/\mathfrak m_j}(U_p/\mathfrak m_jU_p).
\]
Apply the theorem separately at the maximal ideals and pad to common
width \(N\). Each resulting stage matrix already has entries in \(R\);
there is no need to clear denominators from a localization or compare
localized feasible modules.

Use the Chinese remainder theorem to choose \(e_j\) that is 1 modulo
\(\mathfrak m_j\) and 0 modulo all other maximal ideals. The simultaneous
polynomial patching theorem combines the matrices so that their
residue stage rows agree at the respective ideals *in the intrinsic
feasible module*, while retaining strict lower triangularity. The
patched rows span \(U_p\) modulo every maximal ideal. Since \(U_p\) is
finitely generated, these rows span \(U_p\) over \(R\).

Conversely, a universal matrix with \(s\) stages must span every
residue quotient, so \(s\geq N\). Translation on the diagonal yields
the same exact universal width with each prescribed common diagonal.

The argument is independent of the existence of a sufficiently large
unit-separated grid, and uses no Noetherian hypothesis. It also gives
the local theorem as the one-maximal-ideal case. The entire logic depends
on the intrinsic quotient, not coordinatewise reduction in the
ambient space of tree assignments.

## Examples and exact replay

For \(R=\mathbb Z/6\), the two intrinsic residue dimensions
at cutoff three are three and four; at cutoff four they are five and
seven. The maximal dimensions give actual universal tableaux of widths
four and seven respectively, not the sum of the local widths.

For a contrasting nonproduct example, take the localization of
\(\mathbb Z\) away from the primes 2 and 3. Its order-three defect
ideal is the free rank-one module \(2R\), so the intrinsic residue
dimensions are both four. Reduction merely as a submodule of the four
ambient coordinates over the residue field at 2 would incorrectly give
dimension three: \(2R/4R\) has not vanished.

The independent [exact replay](direct-residue-replay.py) performs the
residue-basis induction over 17 composite rings, uses non-idempotent CRT
selectors and their powered Bézout repairs, verifies every intrinsic
residue match, and checks by integer Hermite normal form that the actual
patched stage rows span the full feasible module. It produces 34
optimal tableaux across cutoffs three and four. The example at cutoff
four relies on the mathematical Newton-coordinate decomposition in
the original note; the direct arbitrary-cutoff theorem does not need
that decomposition.
