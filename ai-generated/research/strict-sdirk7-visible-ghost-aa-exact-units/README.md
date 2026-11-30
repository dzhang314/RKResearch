# Strict SDIRK7 visible zero-weight A/A: exact characteristic-zero units

These are independent arithmetic identities for the four actual
visible-ghost A/A scalar contacts. The input from ordinary order is
that both true causal contractions \(Q=P=0\), the literal right
first-neighbor seed polynomial \(\kappa(v)=1+2v-v^2\) vanishes, and one
of the following four conditions holds, with \(u\) the forward stride:

- \(z=2\), \(z=2+u\), or \(z=2+2u\) from an actually visible head
  and the unique visible clock at the literal terminal; or
- \(h(u)=4u^3-12u^2+3u+2=0\) from the literal zero third seed and the
  paid nonzero-tap third-row clock law. This is distinct from a
  pure-third hypothesis in a fully hidden cubic plane.

See the [published physical branch split](../strict-sdirk7-eight-real-visible-ghost/README.md#4-the-exact-branch-split).
Z/Z and visible Z/A and A/Z can be checked separately on their actual
physical zero taps. This packet supplies no invisible-ghost, fully hidden,
or unconditional native stage-floor result.

Unlike the original modular arithmetic, the new receipt is an exact
coefficient identity in a **characteristic-zero** quotient. In the first
three slices use \(\mathbb Z[v]/(v^2-2v-1)\) and leave \(u\) free. In the
fourth use the same ring and the additional monic relation
\(\alpha^3-12\alpha^2+12\alpha+32=0\) for \(\alpha=4u\), leaving \(z\)
free. The norm multiples in the file are nonzero integers. Each pair of
stored integer coefficient cofactors satisfies
\(\widetilde Q C+\widetilde P D=N\ne0\). No reduction modulo a prime,
residue-field irreducibility or specialization of unknown tableaux is
needed to read these identities at actual characteristic-zero roots.

For the integer tape, use front bank \(2H_u\) (or \(128H_{\alpha/4}\)
when \(\alpha=4u\)), rear bank \(2H_v\), advance \(6(J-I)\), and
\(5040\) times each beta contraction. If the product of the two bank
scales is \(s\), then \(\widetilde Q=5040\cdot36sQ\) and
\(\widetilde P=5040^3\cdot36s^3P\). The exact original \(Q,P\) neither has
a global factor \(z\); no nonzero condition is
cancelled in this Bézout proof. Exact degrees of the specialized pairs
are \((3,9),(9,23),(9,23),(6,14)\).

With Python 3 and SymPy, run from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B ghost-bezout.py .. ghost-bezout.json --verify
```

`--verify` checks the full coefficient identities against the original
factorial-moment model and does not generate new cofactors using extended
gcd. An optional third positional path checks the exact emitted Lean data
module byte-for-byte. The arithmetic alone does not serve as a native
`HasOrder` theorem.
