# Catalogue holdout: sparse local-error observations do not substitute for distinct applications

We applied the previously chosen measures to the [GilpinLab dysts catalogue](https://github.com/GilpinLab/dysts) ([scientific paper](https://arxiv.org/abs/2110.05266), [exact MIT-licensed release](https://pypi.org/project/dysts/1.0/)). This is **one selection source biased toward chaotic models**. Its size is not a count of independently representative applications. Original equation citations and DOIs are propagated from each entry's metadata; this analysis does not certify every originating citation.

## What was actually run

The pinned wheel has 222 continuous-model entries. 197 regular scalar-expression kernels (i.e. RHSs assembled componentwise, **3–6 dimensional ODEs, not scalar ODEs**) were compiled from an arithmetic allowlist without importing or installing the package. No postprocessed observation coordinates were used. We excluded 23 inherited/array implementations, one array-parameter kernel, and one application outside this study's scope. Missing classes were not silently replaced with variants. The schema records every attempted entry and reason. A full mechanical-equivalence classification is not claimed.

Each ODE uses the public initial state, parameters, and recommended dt. All ten published order-five tableaux and the three additional deliberately contrastive tableaux ran at dt and dt/2 using 224-bit MPFR. Measure local truncation via direct step doubling: norm of the full-step vs two half-steps difference divided by (1−2^−5) h^6. This estimates the leading local error, not global error or a rigorous true-flow discrepancy. No problem was selected according to the estimated accuracy. For each equation, take the median across methods of the absolute log2 change in this estimate between meshes: the median across equations is .00160, the 95th percentile .00850, and the largest .0930. Fifteen kernels contain a possible kink and are also evaluated separately by exclusion. Arithmetic-only and coefficient-conversion errors are not targets here.

## Grouping and results

Compare within order, giving equal weight to different method-family pairs. For the nested analysis weight 12 broad fields equally, then the represented subtypes equally within each field (34 field×subtype cells), then coefficient-free polynomial templates equally within that cell. The mathematics/unassigned cell in particular is large and is not a new real-world application per entry. A restricted polynomial-support fingerprint ignores constants, renamings/permutations of state components, and coordinate scalings, enumerating coordinate permutations in dimension up to five. For 100 eligible kernels this gives 88 templates. Remaining non-polynomial kernels are **not certified distinct** by this procedure. Aliases, shared citations, scalar parameters, state dimension, domains, and structural clusters are separate concepts. E.g. the Sprott family is a single subtype irrespective of its numerous equation names. More sophisticated changes of variables can identify further cases. Neither the 197 rows nor the templates constitute an estimate of workload prevalence.

| methods | metric | equally weighted equations | nested balance | leave one field out | leave one subtype out |
|---|---|---:|---:|---:|---:|
| 10 published | principal relative chain residual | .919 | .915 | .911–.919 | .909–.921 |
| 10 published | largest relative residual over all principal trees | .919 | .915 | .911–.919 | .909–.921 |
| 10 published | Euclidean principal-error norm | .900 | .898 | see replay | see replay |
| add 3 contrastive tableaux | principal chain residual | see replay | .821 | .817–.826 | .814–.828 |
| add 3 contrastive tableaux | largest all-tree relative residual | .908 | .901 | .898–.904 | .896–.906 |
| add 3 contrastive tableaux | Euclidean principal-error norm | .891 | .887 | .883–.889 | .884–.889 |

All entries are method-pair concordances with the observed local error; .5 is a tie/no-information baseline. When the contrast family is omitted, the ten published methods have different numerical chain and full-tree scores in some cases but **identical rankings**. Adding only three purposely separating members of one family exposes the distinction in favor of the all-tree summary on this nonlinear catalogue. This is a stress test of a real limitation, not proof that a second empirical truncation axis is ubiquitous. The catalogue's apparent breadth cannot make two identically ordered predictors identifiable.

## Replay

Download the [pinned wheel](https://files.pythonhosted.org/packages/d8/e1/0706b2294acc23d50d4a853f3acc6c204bcc455c96c573c71969f9a1c398/dysts-1.0-py3-none-any.whl), SHA-256 df162b28132d8147fce0b02bca22303c1080548b28d27486510e0152f446ccf5; do not install it. Python, gmpy2, scipy, sympy and numpy are used. Then:

    OPENBLAS_NUM_THREADS=1 python dysts_control.py dysts-1.0-py3-none-any.whl --controls-dir ../erk-accuracy-measures-domain-holdout --output raw.json
    python dysts_summary.py raw.json --output summary.json

Use `--tables-dir` to override the sibling high-order tableau location, and optionally `--jobs` on POSIX. All diagnostics can be regenerated; the wheel and large outputs are not checked in.
