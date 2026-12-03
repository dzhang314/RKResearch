"""Original physical old/raw w equality and its first independent safe obstruction."""
from tableau import build,ar,O,Z,val,zr,dot
from rooted import graft,multi,phi_stage,phi_vec,density
from math import comb

def run(name,make,calc):
    A,b,g=build(); D,Q,old,mu,U,LP,raw,lam,V,W,N,d=g
    phi=calc(A)
    T=make(8)
    alive=0
    for n in range(1,9):
        for t in T[n]:
            p=phi(t)
            c=[dot(q,p[:15])for q in Q]
            pol=[dot(r,p[:15])for r in D]
            f=[p[15+i]-val(pol,s)for i,s in enumerate(raw)]
            zr(f[2])
            if n<=7:zr(dot(d[2][:2],f[:2]))
            if n<=6:
                for v in f+c[:(6 if n<=5 else 0)]+c[2:]:zr(v)
            if n==7:
                vr=dot([v[2]for v in V],c)
                zr(vr-U["wamp"]*pol[8])
                zr(vr+dot(N[2][:2],f[:2]))
                if 0 not in vr:alive+=1
    assert alive==20
    t=((),)*7
    phi8=phi(t)
    for n in range(4):
        assert n<4 and 0 in phi8[15+n]-raw[n]**7
    # Old versus raw w at the true size-nine unary on the size-eight bush.
    u=(t,)
    v=phi(u)
    diff=v[17]-v[14]
    target=U["C2"]/(lam[2]*(O-raw[2])*(raw[2]-raw[0])*(raw[2]-raw[1]))
    zr(diff-target);assert 0 not in diff
    def E(v):return dot(b,phi(v))-O/density(v)
    q0=sum((-1)**k*comb(1,k)*E(tuple(sorted((u,)+((),)*k)))for k in range(2))
    q1=sum((-1)**k*comb(2,k)*E(tuple(sorted(u+((),)*k)))for k in range(3))
    out=q0-q1/2
    zr(out-d[1][2]*diff)
    assert 0 not in out
    print(name,"200 original profiles: w quiet through eight; 20 separately live order-seven high Vw actions")
    print(name,"true unary-of-bush8 old/raw w mismatch",diff.str(19),
          "; size11 marked elementary error",out.str(19))

if __name__=="__main__":
    run("graft + scalar",graft,phi_stage)
    run("multisets + vectors",multi,phi_vec)
