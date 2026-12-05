import sweep, gmpy2 as gp
from sweep import C,N,OUTPUT_LIMIT
worst=gp.mpfr(0); record=None; num=0
for m,tab in sweep.methods.items():
    for name,h,n,_,_ in sweep.specs:
        for i,start in enumerate(sweep.initial[name]):
            a,why=sweep.solve(name,tab,h,n,start,192);b,why2=sweep.solve(name,tab,h,n,start,256)
            assert why==why2 is None
            with gp.context(precision=256,round=gp.RoundToNearest):
                scale=gp.sqrt(sum((sweep.cast(x)**2 for x in start),C(0)))
                err=max(gp.sqrt(sum(((x-y)**2 for x,y in zip(v,w)),C(0)))/scale for v,w in zip(a,b))
                if err>worst:worst=err;record=(m,name,i)
            num+=1
print("reference trajectories",num,"maximum change",format(worst,".6e"),record)
with gp.context(precision=256):
    assert worst<C(2)**-140
