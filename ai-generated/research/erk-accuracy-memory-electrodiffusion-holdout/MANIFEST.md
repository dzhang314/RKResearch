# Packet manifest

- README.md: mechanism provenance, method pedigree scope, rigorous reference and error definitions, complete principal numerical results and limitations.
- models.py, catalog.json, model-checks.json: exact frozen polynomial IVPs and independent physical formulas, rational input/conservation checks.
- audit.py, structural-audit.json: exact support/coordinate census comparison.
- prepare.py, methods.json, format-tables.json.gz, tableau-inputs.json: prior verified exact method reuse, coefficient intervals and exact format rounding, scalar scores.
- program.py, references.json.gz: exact rational residual/Lipschitz certificates and independent numerical reference checks.
- run.py, local-observations.json.gz, global-observations.json.gz: fixed-step MPFR errors and signed Arb grade-contraction predictions.
- physical_compare.py, physical-rhs-observations.json.gz, guard_diagnostic.py, physical-guard-diagnostic.json: alternate RHS implementation and explicit validity failure receipt.
- global_interval.py, global-interval-checks.json.gz: exact-coefficient endpoint interval replays.
- analyze.py, summary.json.gz: weighted no-fit pair analysis, coverage and sensitivities.
- replay.py, independent-replay.json: complete independent moving-mesh block replay.
- DESIGN.json, INPUTS.sha256, environment.txt, reproduce.sh: fixed design, input hashes, environment and full replay command.
- SHA256SUMS: all archived file digests (not transient caches/logs).

Mathematical and numerical scope: exact algebraic/tree input verification is reused from prior packets by hash; the new IVP reference certificates are exact rational arithmetic and the new tableau contractions use Arb enclosures. No new Lean formalization or unrestricted stage-count claim.
