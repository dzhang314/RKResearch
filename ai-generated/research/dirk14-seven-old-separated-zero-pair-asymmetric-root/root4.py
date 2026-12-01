"""Common exact four-condition nonsymmetric real scalar root."""
from pathlib import Path
import sys
from fractions import Fraction
from itertools import combinations
from flint import arb,arb_mat,acb_poly,fmpq,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-asymmetric'))
from asym import shape,genuine
from jet4 import Jet
ctx.prec=384
q=fmpq
Z,O=Jet(0),Jet(1)
nz=lambda x:x.v>0 or x.v<0
qstr=lambda s:q(Fraction(s).numerator,Fraction(s).denominator)
fixed=[qstr("0.095181148284164671"),qstr("-0.056067052794860052")]
seed=list(map(qstr,["0.28869103117519457","0.14993422192963579","0.37152260874836074","-0.051541914080536183"]))
order=[6,2,4,7,1,3,5,8,0]

def mid(x):return x.mid().fmpq()

def stage_data(args,rad,guards=False):
    a,b,c,e=[Jet(x,[int(i==j)for j in range(4)])for i,x in enumerate(args)]
    K,H,d=shape(a,b,c,O,Z,O,nz,(e,*(Jet(z)for z in fixed)))
    # acb positions only seed disjoint real sign isolators for the true parameter box.
    guesses=acb_poly([p.v.mid()for p in H]).roots(arb("1e-81"),maxprec=1024)
    D=[i*w for i,w in enumerate(H)if i]
    roots=[]
    for u in sorted((mid(t.real)for t in guesses)):
        a,b=K.val(H,Jet(u-rad)).v,K.val(H,Jet(u+rad)).v
        assert a*b<0
        r=arb(u)+arb(0,rad)
        v=K.val(H,Jet(r))
        j=K.val(D,Jet(r))
        assert nz(j)
        roots.append(Jet(r,[-h/j.v for h in v.g]))
    assert len(roots)==9 and all(a.v<b.v for a,b in zip(roots,roots[1:]))
    theta=[roots[k]for k in order]
    V,data=genuine(K,H,theta)
    if guards:
        u,dd,amp,R,kappa,Hu,hz,hv=data
        assert all(-1<x.v<1 for x in roots+[u])
        strong=lambda t,s:t.v>s or t.v<(-s)
        v=[-O,O]+roots+[u]
        assert all(strong(a-b,q(1,125))for a,b in combinations(v,2))
        old=[(3*O/5).sqrt(),-(3*O/5).sqrt(),O/5,3*O/5]
        assert all(nz(a-b)for a in roots+[u]for b in old)
        x=(O-u)/2
        assert nz(x*(x-1)*(4*x-3)*(5*x-2)*(5*x-1))
        Dhu=[i*c for i,c in enumerate(Hu)if i]
        W=[kappa(t)/K.val(Dhu,t)for t in [-O,O]+roots]
        assert all(strong(w,q(1,100))for w in W)
        assert any(nz(x)for x in R)
        assert nz(K.val(R,u)) and nz(hz) and nz(dd)
        print("All 9 simple original nodal isolators, strict physical gap/live weights, and actual restore/contact guards passed.",flush=True)
    return V,(K,H,theta,data)

def jac(args,rad,guards=False):
    F,T=stage_data(args,rad,guards)
    return arb_mat([[z.v]for z in F]),arb_mat([list(z.g)for z in F]),T

def certify():
    C=seed[:]
    exactrad=q(1,10**73)
    for _ in range(5):
        F,J,_=jac(list(map(arb,C)),exactrad)
        Y=J.inv()
        step=Y*F
        C=[v-mid(step[i,0])for i,v in enumerate(C)]
    r=q(1,10**32)
    x=[arb(v)+arb(0,r)for v in C]
    F0,J0,_=jac(list(map(arb,C)),exactrad)
    J0=J0.inv()
    Y=arb_mat([[arb(mid(J0[i,j]))for j in range(4)]for i in range(4)])
    assert Y.det()>0 or Y.det()<0
    F,J,T=jac(x,q(1,10**25),True)
    W=arb_mat([[int(i==j)for j in range(4)]for i in range(4)])-Y*J
    s=Y*F0
    assert all(s[i,0].abs_upper()<arb(r/4)for i in range(4))
    assert all(sum((W[i,j].abs_upper()for j in range(4)),arb(0))<arb(q(1,4))for i in range(4))
    print("All-four exact root: radius 10^-32 rational cube, centre shift < r/4, sup contraction < 1/4.",flush=True)
    print("a,b,c and the first even coefficient displays",*[arb(x).str(19,radius=False)for x in C],flush=True)
    print("Original ordinary clock order displays",*[v.v.str(14,radius=False)for v in T[2]],flush=True)
    return C,r,x,T

if __name__=="__main__":
    certify()
