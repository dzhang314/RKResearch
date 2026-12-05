from holdout import *
base=Path(__file__).resolve().parent
d=json.loads((base/'holdout.json').read_text())
seen={tuple(r[:4]) for r in d}
missing=[(m,n,j,k) for m in methods for n in names for j in range(8) for k in (16,32,64) if (m,n,j,k) not in seen]
print('Missing high-precision trajectories',missing)
with gp.context(precision=192):
    errs=[]
    for n in names:
        for x in initial[n]:
            hh=F(1,64);r=flow(n,x,hh,8);a=exact(n,x,hh)
            errs.append(float(norm(tuple(u-v for u,v in zip(r,a)))))
    print('Exact-flow vs independent Richardson max first-step norm',max(errs))
print('Order counts',[(p,sum(order(m)==p for m in methods)) for p in range(1,6)])
