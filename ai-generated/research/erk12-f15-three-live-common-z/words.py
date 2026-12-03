"""Bind the common actual V high tap and the unpaid true unary-chain comparison."""
from tableau import build,ar,O,Z,zr,dot,val,I,mul,card
from rooted import graft,multi,phi_stage,phi_vec,density,size
from math import comb

def run(name,make,calc):
    A,b,g=build();D,Q,old,mu,U,LP,raw,lam,V,W,N,d=g
    p=calc(A);T=make(8)
    n0=0;safe=0
    def E(t):return dot(b,p(t))-O/density(t)
    def mr(t,j,up=False):
        return sum((-1)**k*comb(j,k)*E(tuple(sorted(((t,)if up else t)+((),)*k)))for k in range(j+1))
    for n in range(1,9):
        for t in T[n]:
            v=p(t);d0=[dot(r,v[:15])for r in D]
            f=[v[15+i]-val(d0,x)for i,x in enumerate(raw)]
            zr(dot(d[1][:3],f[:3]))
            if n<=7:zr(dot(d[2][:3],f[:3]))
            if n==7 and all(size(v0)<=5 for v0 in t):
                v0=p((t,));u=[dot(r,v0[:15])for r in D]
                f0=[v0[15+i]-val(u,x)for i,x in enumerate(raw)]
                zr(dot(d[2][:3],f0[:3]));safe+=1
            n0+=1
    assert safe==28 and n0==200
    sa=((),)*7
    cs=(sa,);vs=p(cs)
    pc=[dot(r,vs[:15])for r in D]
    fs=[vs[15+i]-val(pc,c)for i,c in enumerate(raw)]
    zr(dot(d[2][:3],fs[:3]))
    t=()
    for _ in range(6):t=(t,)
    q0=dot(D[8],p(t)[:15])
    u=(t,);v=p(u);d0=[dot(r,v[:15])for r in D]
    f0=[v[15+i]-val(d0,x)for i,x in enumerate(raw)]
    gate=dot(d[2][:3],f0[:3])
    zr(gate-q0*U["secondhigh"])
    zr(mr(u,2,True)-mr(u,3)/3-gate)
    assert 0 not in q0 and 0 not in gate
    print(name,"actual 28 safe unaries and bush8 unary, all 200 first-gate inputs; mixed chain8 d2 still",
          gate.str(21))

if __name__=="__main__":
    run("graft + scalar",graft,phi_stage)
    run("multisets + vectors",multi,phi_vec)
