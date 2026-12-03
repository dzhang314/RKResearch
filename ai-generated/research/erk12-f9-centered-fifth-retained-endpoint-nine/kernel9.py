"""Exact five-receiver order-nine rows, using the sealed scalar real root."""
from hashlib import sha256
from pathlib import Path
import os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-centered-fifth-retained-endpoint-eight"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="25bc3e9943442ba48518184f9cb7cfabd4ab5909e662718970a6fb6e57e3853a"
for l in (base/"MANIFEST.sha256").read_text().splitlines():
    h,f=l.split()
    assert sha256((base/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from kernel import (I,rb,rad,sigma,mesh,AD,A0,D,K3,mean,defect,chi,sF,sqF,psi,gauss,
                    dot,integ,kbox,J1,J2,Z,O,arb,size,multi)
from itertools import product
L,R=[mesh(I(e),sigma)[0]for e in rb]
assert L<0<R and mesh(AD(rad,1),sigma)[0].d>0
zero=arb(0);one=arb(1)
def dd(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),zero)
def mx(v,A):return [dd(v,c)for c in zip(*A,strict=True)]
def jpow(f,n):
    for _ in range(n):f=integ(f)
    return sum((a/(i+1)for i,a in enumerate(f)),Z)
def jX2(f):
    return sum((a/((i+1)*(i+4))for i,a in enumerate(f)),Z)
def construct9():
    _,X,lam,q,ls=mesh(rad,sigma)
    assert all(abs(a)>I("1/125")for a in lam)
    assert all(abs(a-b)>I("1/100")for i,a in enumerate(X)for b in X[:i])
    T=[1-x for x in X]; W=[a*t for a,t in zip(lam,T,strict=True)]
    def ev(f):
        return [sum((kbox(a)*x**i for i,a in enumerate(f)),zero)for x in X]
    fs=[[Z]*i+K3 for i in range(4)]
    v2=[ev(f)for f in fs]+[q,[a*x for a,x in zip(q,X,strict=True)]]
    b2=[kbox(J2(f))for f in fs]+[zero,zero]
    ids=(0,1,3,4,5)
    F2=[v2[i][:5]for i in ids]
    gs=[]
    def guard(a):
        assert not a.contains(0)
        gs.append(a)
    pvt=lambda a: abs(float(a.mid()))
    def lin(A,b):return gauss(A,b,zero,guard,pvt)
    coeff=lin(list(zip(*F2,strict=True)),v2[2][:5])
    # The unique missing early donor direction, carried by an actual late tap.
    cR=[v2[2][j]-dd(coeff,[v2[i][j]for i in ids])for j in range(5,9)]
    bR=b2[2]-dd(coeff,[b2[i]for i in ids])
    a=W[5:9]
    c=[lam[i]*(X[i]*X[i]-1)for i in range(5,9)]
    e=[lam[i]*q[i]for i in range(5,9)]
    S=[[zero]*4,[one,zero,zero,zero],[one,-one,zero,zero],
        [one,-one,zero,zero]]
    L0=mx(a,S)
    piv=a[3]*cR[2]
    assert abs(piv)>I("1/25000")
    S[3][2]=(bR-dd(L0,cR))/piv
    assert I("43/100")<S[3][2]<I("45/100")
    d=mx(a,S)
    R0=[a,c,d,e]
    u_a=lin(F2,[b2[i]-dd(d,v2[i][5:9])for i in ids])
    hh=(mean,defect)
    hq=[ev(f)for f in hh]+[q]
    donor=(0,1,3)
    F3=[[f[i]for i in donor]for f in hq]
    def vec(v):
        out=[zero]*5
        for i,j in enumerate(donor):out[j]=v[i]
        return out
    cS=mx(c,S);dS=mx(d,S)
    rhs=[kbox(jX2(h))for h in hh]+[zero]
    u_c=vec(lin(F3,[b-dd(W,f)-dd(cS,f[5:9])for f,b in zip(hq,rhs,strict=True)]))
    rhs=[kbox(jpow(h,3))for h in hh]+[zero]
    u_d=vec(lin(F3,[b-dd(dS,f[5:9])for f,b in zip(hq,rhs,strict=True)]))
    old=ev([dot(r,sF)for r in D])
    vs=[a-b for a,b in zip(q,old,strict=True)]
    eS=mx(e,S)
    assert abs(vs[3])>I("6/5")
    u_e=[zero]*5
    u_e[3]=-dd(eS,vs[5:9])/vs[3]
    U=[[zero]*5 for _ in range(4)]
    for j,r in enumerate(zip(u_a,u_c,u_d,u_e,strict=True)):
        for i,f in enumerate(lin(R0,r)):U[i][j]=f
    B=[[zero]*10 for _ in range(5)]+[U[i]+S[i]+[zero]for i in range(4)]
    B.append([a/lam[9] for a in (W[j]-sum((lam[i]*B[i][j]for i in range(9)),zero)
                                  for j in range(10))])
    assert all(B[i][j]==zero for i in range(10)for j in range(i,10))
    assert abs(B[9][8])>I("6")
    # True covector model audit on all 34 declared gates.
    def powers(w,l=lam):
        for x0 in w:
            l=mx(l,B)if x0=="B"else [a*y for a,y in zip(l,X,strict=True)]
        return l
    def integword(f,w):
        for t in reversed(w):f=integ(f)if t=="B"else [Z]+f
        return sum((a/(i+1)for i,a in enumerate(f)),Z)
    errs=[]
    for j in range(1,4):
        hs=list(hh)if j==3 else [[Z]*i+K3 for i in range(6-j)]
        for w in ("".join(w)+"B"for w in product("BC",repeat=j-1)):
            errs += [dd(powers(w),ev(f))-kbox(integword(f,w))for f in hs]
        for w in map("".join,product("BC",repeat=j)):
            if "B" in w:errs.append(dd(powers(w),q))
    errs.append(dd(powers("B"),[a*a-b for a,b in zip(q,ev(sqF),strict=True)])+kbox(J1(sqF)))
    errs.append(dd(powers("B",[x*y for x,y in zip(lam,q,strict=True)]),vs))
    assert len(errs)==34
    assert all(x.contains(0)and abs(x)<I("1e-12")for x in errs)
    Jcols=[ev(integ(f))for f in zip(*D,strict=True)]
    Fcols=[ev(f)for f in zip(*D,strict=True)]
    A=[[kbox(a)for a in row]for row in A0]
    for i,u in enumerate(q):
        F=[p[i]+kbox(k)*u-dd(B[i],v)
           for p,k,v in zip(Jcols,chi,Fcols,strict=True)]
        A.append(F+B[i][:i])
    b=[zero]*9+lam
    b[0],b[7],b[8]=ls[0],ls[0]/2,ls[1]
    assert [len(row)for row in A]==list(range(19))
    for i,row in enumerate(A):
        for prev in A[:i]:
            assert any(not (v-(prev[j]if j<len(prev)else 0)).contains(0)for j,v in enumerate(row))
    assert all(abs(x)>I("1e-5")for x in gs)
    return A,b,[sum(row,zero)for row in A],B,q,len(gs)

# Fixed head, unscaled actual rank for the optional 3-receiver comparison:
DTX=lambda f:sum((a/((i+1)*(i+3)*(i+4))for i,a in enumerate(f)),Z)
DET3=J2(mean)*DTX(defect)-J2(defect)*DTX(mean)
assert I("-0.000001574")<kbox(DET3)<I("-0.000001573")
