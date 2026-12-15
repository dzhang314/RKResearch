"""Exclude both-fresh terminal labels in the sparse weak-mean chart."""
from pathlib import Path
from runpy import run_path

assert __debug__
tab=run_path(str(Path(__file__).with_name("sdirk16-weak-mean-terminal.py")))
from witness import Ball,hull,peval
m,det,dot,narrow,phi=(tab[k] for k in ("m","det","dot","narrow","phi"))
zero,one=Ball.fromval(0),Ball.fromval(1)
M=lambda Q:dot(m,Q)
mu=lambda K,x:peval([zero]+[v/(j+1) for j,v in enumerate(K)],x)-peval(K,x)

missing=nonmissing=0
assert len(tab["terminal_fresh_fibers"])==10
for label,a,b,T in tab["terminal_fresh_fibers"]:
    b=narrow(lambda v:peval(phi(T),v),b,87)
    P=tab["fresh_last_penul"](a,b,T)
    D=hull([a,b])
    B5=hull([a,b,T,P,one])
    w=M([zero]+B5)/M(B5)
    assert all(not (w-x).contains0() for x in (a,b,P,T,one))
    for y,z in ((one,w),(w,one),(one,a),(one,b),(w,a),(w,b)):
        if z is a or z is b:
            other=b if z is a else a
            val=z*z-2*z*(other+y)+6*other*y
            assert not val.contains0() and min(abs(val.lo),abs(val.hi))>=Ball.unit//8
            missing+=1
            continue
        dy,dz=peval(D,y),peval(D,z)
        n=lambda t:M(hull([c for c in (a,b,T,P,one,w) if c is not t]))
        ny,nz=n(y),n(z)
        assert not ny.contains0() and not nz.contains0()
        def B(K):
            return [dy*nz*mu(K,z)-dz*ny*mu(K,y)]+[(z-y)*(y-d)*(z-d)/(c-d)*mu(K,c) for c,d in ((a,b),(b,a))]
        b0,ba,bb=B(hull([y,a,b]))
        ga,gb=[-b0/ba,-bb/ba],[zero,one]
        def aff(c,a,b):
            return [c+a*ga[0]+b*gb[0],a*ga[1]+b*gb[1]]
        bd=aff(*B(D))
        def gate(K):
            bx=aff(*B(K))
            gy=aff(zero,peval(K,a)*(y-b)/(a-b),peval(K,b)*(y-a)/(b-a))
            q=[ny*peval(K,y)-gy[0],-gy[1]]
            return [dy*ny*bx[0]-bd[0]*q[0],dy*ny*bx[1]-bd[0]*q[1]-bd[1]*q[0],-bd[1]*q[1]]
        f,g=gate([one]),gate([zero,one])
        res=det([f+[zero],[zero]+f,g+[zero],[zero]+g])
        assert not res.contains0() and min(abs(res.lo),abs(res.hi))>=Ball.unit//4
        nonmissing+=1
assert (missing,nonmissing)==(40,20)
print("Both terminal labels fresh: 40 missing-second and 20 nonmissing-second exclusions.")
