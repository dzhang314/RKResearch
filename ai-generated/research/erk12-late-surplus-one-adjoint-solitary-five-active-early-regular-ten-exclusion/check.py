"""Transfer the pinned parallel/moment proof and check both fixed-anchor placements."""
from pathlib import Path
import runpy
import contextlib
import io
from itertools import permutations
from functools import lru_cache
import sympy as s
from flint import nmod_poly as Mod
base=Path(__file__).resolve().parent.parent
prefix="erk12-late-surplus-one-adjoint-"
with contextlib.redirect_stdout(io.StringIO()):
    runpy.run_path(str(base/(prefix+"thirteen-parallel-inlet")/"check.py"))
    d=runpy.run_path(str(base/(prefix+"thirteen-complete-exclusion")/"check.py"))
X,Y,xY,av,dv,rawY,fixed=[d[k] for k in ("X","Y","xY","av","dv","rawY","fixed")]
rho=s.symbols("rho")
assert s.cancel((xY-rho*Y)*(3*Y**2-15*Y+20)/Y-((2-3*rho)*Y**2+(-9+15*rho)*Y+10-20*rho))==0
print("Pinned parallel cubic relation and degree-eighteen marker proof independently replayed for all 40 checks at both primes.")
for p in (1321,10000019):
    assert s.isprime(p)
    var=Mod([0,1],p);one=Mod([1],p);zero=Mod([],p)
    ix=lambda n:pow(int(n)%p,-1,p)
    co=lambda u:int(s.numer(u))*ix(s.denom(u))%p
    def poly(f,v):return Mod([co(c) for c in reversed(s.Poly(f,v).all_coeffs())],p)
    def rational(f):
        u,v=s.cancel(f).as_numer_denom()
        return poly(u,Y),poly(v,Y)
    inp=[rational(f) for f in (xY,av,dv,rawY)]
    ff=poly(fixed,X)
    interior=sorted(int(z) for z,m in ff.roots() if m==1)
    nodes=[1]+interior
    assert ff.degree()==5 and len(set(nodes))==6 and 0 not in nodes
    for mode in ("resonance","third"):
        count=0
        for w in interior:
            for t in nodes:
                if w==t:continue
                rho=t*ix(w)%p
                h=var-2*ix(rho) if mode=="resonance" else (2-3*rho)*var**2+(-9+15*rho)*var+(10-20*rho)
                assert h.degree()==(1 if mode=="resonance" else 2)
                def inv(u):
                    g,v,_=u.xgcd(h)
                    assert g==one and (v*u)%h==one
                    return v%h
                def rat(r):return (r[0]*inv(r[1]))%h
                xx,aa,dd,guard=map(rat,inp)
                inv(guard);scale=w*inv(var)%h
                def mul(c,d):
                    out=[zero for _ in range(len(c)+len(d)-1)]
                    for i,v in enumerate(c):
                        for j,z in enumerate(d):out[i+j]=(out[i+j]+v*z)%h
                    return out
                q4=mul(mul([zero,one],[-one,one]),mul([-2*one,one],[-xx,one]))
                j=[zero]+[v*ix(i+1)%h for i,v in enumerate(q4)]
                q2=[-dd-one*ix(4),(dd-aa)%h,aa]
                g=mul(mul([zero,one],[-2*one,one]),mul([-xx,one],q2))
                m=mul(mul([zero,zero,one],mul([-2*one,one],[-2*one,one])),mul([-xx,one],[-xx,one]))
                m=[v*ix(4)%h for v in m]
                f=[zero]+[int(fixed.expand().coeff(X,i-1))*scale**i%h for i in range(1,7)]
                cols=[(c+[zero]*(7-len(c)))[1:7] for c in (j,[zero]+j,g,[zero]+g,m,f)]
                mat=[[c[i] for c in cols] for i in range(6)]
                @lru_cache(None)
                def det(i,mask):
                    if i==6:return one
                    d=zero;sgn=1
                    for j in range(6):
                        if mask>>j&1:
                            d=(d+sgn*mat[i][j]*det(i+1,mask^(1<<j)))%h
                            sgn=-sgn
                    return d
                inv(det(0,63))
                count+=1
        assert count==25
        print(f"{p}, fixed {mode}: all 25 ordered interior-first-truth/positive-exceptional node pairs preserve degree; Cramer guards and terminal determinant units.")
print("Every regular stage-ten first-truth chronology is excluded on the five-active two-rank-two chart; unrestricted ERK12 remains 19–20.")
