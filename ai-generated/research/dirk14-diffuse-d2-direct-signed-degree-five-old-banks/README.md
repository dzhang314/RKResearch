# Literal old banks at the degree-five pairs

Both labeled orders of each [nonpolar degree-five old pair](../dirk14-diffuse-d2-direct-signed-degree-five-old-pairs/README.md) admit the actual existing old-bank model, with two real simple dirty-stage roots each. This verifies eight local old banks, before asking for late scalar support, actual forward restoration, or any complete tableau.

For each pair $(a,b)$ use the physical old scale $1-b>0$ and the normalized old anchor $(1-a)/(1-b)$. Evaluate the original exact dirty-stage quadratic of the [old restore model](../dirk14-null-restore-fourth-delay-eight/README.md), preserving its leading divisor. Both quadratic-formula values are distinct real roots on the original data. The replay tests the original old rows, all 72 component equalities and 200 rooted-profile checks, and their relevant pivots and ranks at each root. No unconstructed late clocks are supplied to the restore-divisor checker.

| Approximate labeled $(a,b)$ | The two actual old dirty roots |
|---|---|
| $(-.04987658,.76014706)$ | $2.36687111,\ .63945134$ |
| $(.76014706,-.04987658)$ | $.13136723,\ -.15587751$ |
| $(.20665006,.60846843)$ | $1.48529443,\ .76077018$ |
| $(.60846843,.20665006)$ | $-.15471298,\ .83332462$ |

Run `PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py` with SymPy and Python FLINT 0.9.0 and compare with `expected.txt`. Both old prerequisites are manifest-pinned. The late signed scalar rule, future divisors and causal completion are still needed.
