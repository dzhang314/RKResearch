from common import *
p=131
assert all(p%i for i in range(2,isqrt(p)+1))
prove_factors(H3,[[(-x)%p,1] for x in Xroots],p)
facts={101:[[25,1],[63,1]],24:[[27,65,1]],10:[[43,1],[57,1]]}
ans={(101,25):(27,),(101,63):(1,),(24,27):(115,93),(10,43):(100,),(10,57):(66,)}
for x0,fs in facts.items():
    K0=make(p,[0,1])
    _,_,_,_,N=profile(K0,K0(x0))
    prove_factors([int(x) for x in N],fs,p)
    for f in fs:
        K=make(p,f);x,u=K(x0),K.gen()
        v,E=early_delta(K,x,u,True)
        es=ans[x0,f[0]]
        want=K(es[0]) if len(es)==1 else K(es[0])+es[1]*u
        assert nzval(E) and E==want
print("Prime 131: all six geometric early zero-coupling places fail the actual fifth determinant at the other quadratic root.")
