"""Finite reduction of all exact regular scalar pairs through original H9 moments."""
from itertools import permutations
from collections import Counter
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly,fmpz,fmpz_mod_poly_ctx

def check(l,mod,RR):
    assert fmpz(l).is_prime()
    J=nmod_poly([-1,20,-120,300,-330,132],l)
    rs=J.roots()
    assert len(rs)==5 and all(n==1 for a,n in rs) and sorted(int(a)for a,n in rs)==RR
    mm=fmpz_mod_poly_ctx(l)(mod)
    assert mm.is_irreducible()
    F=fq_default_ctx(l,4,'z',modulus=mm)
    assert F.degree()==4 and F.characteristic()==l
    P=fq_default_poly_ctx(F)
    Z,O=F(0),F(1); r=list(map(F,RR)); X=P([0,1])
    A=12*X**2-45*X+40
    H=15*(X-2)**2
    E=X*A-2*H
    W=3*X**2*A**2-15*X*A*H+20*H**2
    AE=A*E*(3*X**2-15*X+20)
    inv=[Z]+[O/F(j)for j in range(1,20)]
    def I(p,u):
        out=Z
        for j in range(int(p.degree()),-1,-1):out=out*u+p[j]*inv[j+1]
        return out*u
    def k(nodes):
        p=P([1])
        for c in nodes:p*=X-c
        return p
    def v(P,u):return [I(P,u),I(X*P,u)]
    def d(x,y):return x[0]*y[1]-x[1]*y[0]
    def full_roots(p):
        z=p.roots()
        if len(z)!=p.degree() or any(m!=1 for a,m in z):return
        return [a for a,m in z]
    bad=Counter();gcds=Counter(); counts=Counter();samples=[]
    for ids in permutations(range(5)):
        h,e,u,vv,a=[r[i]for i in ids]
        K=k([Z,h,u,vv]); M=[I(X**j*K,e)for j in range(3)]
        if M[0]==0:bad["e-den"]+=1;continue
        P0=-M[2]/M[0];P1=M[1]/M[0]
        K0=k([Z,u])
        Q0=K0*(X*X+P0);Q1=K0*(P1-X)
        a0,a1,b0,b1=v(Q0,u),v(Q1,u),v(Q0,vv),v(Q1,vv)
        f=P([d(a0,b0),d(a0,b1)+d(a1,b0),d(a1,b1)])
        if f.degree()!=2:bad["S-leading"]+=1;continue
        SS=full_roots(f)
        if SS is None:bad["S-not-separate"]+=1;continue
        for sn,s in enumerate(SS):
            pp=P0+P1*s
            zz=full_roots(P([pp,-s,O]))
            if zz is None:bad["p-q-not-separate"]+=1;continue
            if any(g in (Z,O,h,e,u,vv,a)for g in zz):
                bad["clock-loss"]+=1;continue
            for order in permutations([u]+zz):
                t,z,xx=order
                K3=k([Z,t,z]);L=[I(X**j*K3,u)for j in range(3)]
                if not any(L):bad["all-moments-zero"]+=1;continue
                ell=[]
                for j in range(3):
                    A1=(t*A)**(j+1)*(t*A-t*H)*(t*A-z*H)
                    A2=(2*t)**(j+1)*(2*t-t*X)*(2*t-z*X)
                    ff=16*X**2*H**(2-j)*A1-X**(2-j)*A**3*W*A2
                    q,rem=divmod(ff,AE)
                    assert rem.is_zero()
                    ell.append(q)
                degrees=[9,8,7]
                assert [f.degree() for f in ell]==degrees
                ps=[L[j]*ell[k]-L[k]*ell[j]for j,k in [(0,1),(0,2),(1,2)]]
                if not any(f.degree()==g for f,g in zip(ps,[9,9,8],strict=True)):
                    bad["infinity"]+=1;continue
                gg=ps[0].gcd(ps[1]).gcd(ps[2])
                gcds[gg.degree()]+=1;counts["orders"]+=1
                if gg.degree()>0 and len(samples)<6:
                    samples.append((ids,sn,[o==u for o in order],str(gg)))
    print("prime",l,"split",RR,"orders",dict(counts),"guards",dict(bad),"gcd",dict(gcds),"sample",samples,flush=True)
    return counts["orders"]==1440 and not bad and dict(gcds)=={0:1440}

if __name__=="__main__":
    assert check(100003,[2,98003,19,0,1],[1065,36075,50002,63929,98939])
    assert check(100019,[2,94727,11,0,1],[7371,31471,50010,68549,92649])
