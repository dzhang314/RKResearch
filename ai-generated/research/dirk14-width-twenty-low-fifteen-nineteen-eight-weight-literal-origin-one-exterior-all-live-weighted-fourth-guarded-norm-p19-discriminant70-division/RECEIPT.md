# Exact replay receipt

The approved source-only draft had manifest
`92f799019094575627610fe4a84d1c2f8e6c7114ef7ad20004516a5114e7e154`.
The executed `divide70.py` has SHA-256
`d8cccc05920ab1d64f03d7467c47dca8113cc904ad2942099169977710d0d19a`. It, `divide70.sh`,
and `PINNED.tsv` are unchanged from that draft.
The two modes used the same four verified canonical mathematical
inputs. An isolated read-only runner supplied the unchanged packet
bytes in memory, called the canonical manifest verifier, then ran the
unchanged Python entry point with the same arguments and timeout as
`divide70.sh` (the shell wrapper is provided for ordinary on-disk replay).

| Mode | Exit | Elapsed wall time | Stdout bytes | Stderr bytes |
|:--|--:|--:|--:|--:|
| Standard | 0 | 0.120997 s | 14787 | 0 |
| Direct | 0 | 0.593155 s | 14787 | 0 |

Stdout was byte-identical in the two modes:
`5973be2514df584871ac50f40fd791e5c614be77eff3f17230c9b53ce83a750f`.
Both stderr streams were empty:
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
Only one arithmetic process ran at a time.

The actual degree-840 divisor has leading coefficient 9 modulo 19.
Exact recombination returned a quotient of degree 5520, with leader 2
and constant coefficient 15. The ascending coefficient array has
SHA-256 `60b7dca6dae8e66b273d51c7ef19d1c3b04cc230189cdf72aad1d535477f6098`
in the compact JSON encoding written by the replay. The quotient is
coprime to the reduced hull discriminant; the zero-clock factor retains
multiplicity 12. No new residue screen or chart exclusion was performed.
