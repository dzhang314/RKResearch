"""Separate actual old-u and raw-a stage profiles at the repeated label."""
from tableau import build,ar,Z,O,zr,dot,val
from rooted import graft,multi,phi_stage,phi_vec,density,key

def verify(label,en,φ):
    A,b,V=build();D,Q,old,mu,H,LP,raw,lam,Vs,Us,N,d=V
    T=en(8);phi=φ(A)
    a=raw[0];n0=0;live=[]
    assert 0 in a-old[2]
    for n in range(1,9):
        for t in T[n]:
            v=phi(t)
            p=[dot(row,v[:15])for row in D]
            f0=v[15]-v[8]
            zr(v[8]-val(p,a))
            zr(v[17]-v[14])
            if n<=7:
                f1=v[16]-val(p,raw[1])
                zr(dot(d[2][:2],[f0,f1]))
            if n<=6:
                zr(f0);n0+=1
            if n==7:
                zr(f0+H["visible"][0]*p[8])
                if 0 not in f0:live.append((key(t),f0))
    assert n0==37 and len(live)==20
    i,vis=min(live,key=lambda t:t[0])
    print(label,"37 original repeated-contact profiles agree; 20 real size7 a/u separations",
          i,vis.str(19))
    rs=((),)*7
    y=phi((rs,))
    zr(y[14]-y[17])
    print(label,"the actual safe bush8 unary at w is quiet under the independent affine gate")

if __name__=="__main__":
    verify("graft + scalar",graft,phi_stage)
    verify("multisets + vectors",multi,phi_vec)
