"""Exact dual-number residue-quotient realization, without product splitting."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
with redirect_stdout(StringIO()):
    H = run_path(str(Path(__file__).resolve().parent.parent /
                     "rk-tree-stump-nilpotent-feedback/replay.py"))
Q, trees, mv, prod, dm, sampler, weights = (
    H[k] for k in ("Q", "trees", "mv", "prod", "dm", "sampler", "weights")
)

checks = 0
for p in (2, 3, 5, 7, 9):
    X, E = sampler(p)
    T, _ = trees(p)
    for alpha, beta, delta in (
        (Q(2), Q(3), Q(1)), (Q(-1, 2), Q(4, 3), Q(-2)),
        (Q(2), Q(-3), Q(0)), (Q(1), Q(1, 2), Q(1)),
        (Q(0), Q(0), Q(-1)),
    ):
        a = alpha-delta
        A = [{}] + [{i-1:a} for i in range(1,p-1)]
        A += [{p-2:v} for v in mv(X, [a,beta])]
        assert len(A) == 2*p-1
        assert all(j<i for i,row in enumerate(A) for j in row)
        A = [{**row, i:delta} for i,row in enumerate(A)]
        D = [[alpha,Q(0)],[beta,delta]]
        w = weights(A,T)
        target = {}
        for t in T:
            v = [Q(1),Q(0)]
            for u in t:
                v = dm(v, mv(D,target[u]))
            target[t] = v
            assert mv(E,w[t][-p:]) == v, (p,t,v)
            checks += 2
    print(f"p={p}, stages={2*p-1}, trees={len(T)}, five residue-preserving extensions")
print("Exact dual-number algebra-coordinate checks:", checks)
