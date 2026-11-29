# Verified prime-by-prime census: no gaps from 211 through 104,935

Every prime `211≤p≤104935` has a **strict 15-stage ERK method of exact order ten** over `F_p`, `Z_p`, `Q_p`, and every `Z/p^k`. There are **9,972** such primes: the first is 211 and the last is 104,933. These are explicit regular simple-root seeds for the established constructive chart, not statistical extrapolation from tested primes.

**Certificate:** [seeds.tsv](seeds.tsv) contains exactly one line per prime, with SHA-256 `56b4c33b0cd7bff19ffe3db9c17e8bf68f66e92c5dc8276b5eea0da324c18905`. The two [off-line seed rows](supplement.tsv) have SHA-256 `a885239c8d8246f1d44a0732686b3955ced11e2e1ae86e86e79ceae520e92309`. The rows are human-readable, and rebuild the full physical tableau when needed.

## Why these finite rows prove all prime powers

For 9,970 primes take `c=−2, d=−1/2, f=t−1/9` modulo the prime. Each row stores `p,t,R,g,a` plus the exact bush discrepancy residues mod `p,p²`. The remaining outer and head roots are reconstructed by Vieta from the *actual three signed-minor moment equations and two symmetric Cramer equations*. The two rows marked `t=−1` are for 251 and 1597, where the archived supplement gives `c,d,f,R,g,h,a,b` explicitly instead. None of these finite certificates depends on good reduction of a particular global curve.

[replay.py](replay.py) ignores the candidate scout, verifies that the listed primes are exactly the independent Eratosthenes sieve for the entire interval, reconstructs the original unscaled monic equations, and applies the [arbitrary-exponent regular physical decoder](../erk10-fifteen-bounded-regular-lifts/regular.py) at `p²`. Its unit checks require nonvanishing outer and head leading pivots, simple selected roots, all distinct required raw labels, live singleton and pair weights, nonsingular physical host branches and all actual row ranks, and the recorded nonzero eleventh-bush residue. In particular it constructs the **actual** 15-by-15 matrix and weights, not just a list of split clocks. The four disjoint replay shards cover 3,009, 2,772, 2,902 and 1,289 primes, respectively ([first](replay-211.txt), [second](replay-28001.txt), [third](replay-57501.txt), [fourth](replay-90128.txt)). The first includes the two separately found fibres; the total is 9,972.

Fix `c,d,f` to integer lifts of the residue values. Each recorded simple root lifts uniquely with the indicated residue, outer first, then head. All denominators of the regular branch are units. The [rooted-order derivation for that parameterized chart](../erk10-fifteen-cofinite-origin/README.md#why-this-curve-carries-an-exact-tableau-on-an-open) gives every rooted identity for the genuine lifted tableau; the recorded bush remains a unit. Thus all prime powers and the p-adic result follow by Hensel and the symbolic identities, **not** merely from a mod-`p²` numerical check. The same proof works for any nonzero henselian local ring of these residue characteristics. Independent all-tree, 1,205-equation checks are also supplied for [selected complete p² examples](sample-rooted.txt); they supplement, not replace, this argument.

Together with the [13–199 packet](../erk10-fifteen-bounded-regular-lifts/README.md) and the separate [unconditional analytic high-prime result](../erk10-fifteen-cofinite-robust/README.md), this covers all primes from 13 onward. It does not decide characteristic 11, give a rational tableau, or produce one common characteristic-zero set of coefficients.

## Replay and bounded search

```sh
python3 -B replay.py
# One full physical literal, suitable for independent forest and leaf-graft checks:
python3 -B replay.py --lo 1597 --hi 1597 --out-tableau /tmp/tableau1597.json
python3 -B ../erk10-fifteen-small-prime-split/verify_graft.py /tmp/tableau1597.json
```

The [C++ scout](scout.cpp) is optional and untrusted. [emit.py](emit.py) constructs its integer polynomial coefficients from the signed-minor and head system, preserving the common scaling of the three Cramer coordinates. For one trial parameter it first tests full splitting of the cubic by `Y^p=Y mod U`, extracts the three roots and both head candidates, then sends possibilities to the independent [original physical decoder](certify.py). On the initial 211–5,000 benchmark, discovery took about 0.03 seconds and validating 621 positive p² tableaux took about 12 seconds; the two remaining primes were subsequently resolved. This made the actual complete finite census feasible, not a projected sweep. To repeat its discovery phase in a disposable directory, build the scout using `c++ -O3 -std=c++17`; its arguments are `coeffs.txt LO HI NR_CANDIDATES MAX_T` (use `24 320` for the interval), then run `python3 -B certify.py ../ CANDIDATES OUTPUT.tsv`. The two supplementary seeds are already fixed. The final ledger itself is verified without recompiling any C++ and without trusting the discovery logic.
