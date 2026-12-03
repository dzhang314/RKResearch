"""Independent checks of all 60 original marked size-six parents and the first high read."""
from tableau import build,ar,O,Z,dot,val,zr
from rooted import graft,multi,phi_stage,phi_vec,size

def run(name,make,calc):
    A,b,g=build()
    D,Q,old,mu,U,LP,raw,lam,V,W,N,d=g
    p=calc(A);T=make(9)
    n0=0;live=[0]*3
    def data(t):
        v=p(t)
        y=[dot(r,v[:15])for r in D]
        f=[v[15+i]-val(y,c)for i,c in enumerate(raw)]
        return v,y,f
    for n in range(1,9):
        for t in T[n]:
            _,y,f=data(t)
            zr(dot(d[1][:3],f[:3]))
            if n<=6:
                for x in f:zr(x)
            if n<=7:zr(dot(d[2][:3],f[:3]))
            n0+=1
    assert n0==200
    for t in T[6]:
        q=[dot(r,p(t)[:15])for r in Q]
        q8=sum(x*P[8]for x,P in zip(q,LP,strict=True))
        assert 0 not in q8
        for m in range(3):
            T0=tuple(sorted((t,)+((),)*m))
            v,y,f=data(T0)
            for j,k in enumerate(U["v"]):
                zr(f[j]-q8*raw[2]**m*k)
                assert 0 not in f[j]
            zr(dot(d[1][:3],f[:3]));zr(dot(d[2][:3],f[:3]))
            live[m]+=1
    assert live==[20,20,20]
    print(name,"200 actual first high inputs, and 60 original marked parents with three nonzero earlier slots each")

if __name__=="__main__":
    run("graft + scalar",graft,phi_stage)
    run("multisets + vectors",multi,phi_vec)
