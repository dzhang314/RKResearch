"""Exact residual recurrence with guarded original-profile response coordinates."""
from pathlib import Path
import sys
from functools import lru_cache
import sympy as sp
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-beta-off-reference-mixed-twin-eleven'))
from mixed_actual import *
def exact_factor():
    v,a,l=sp.symbols('v a lam')
    D=(1-v)*(1+2*l)-3*l*(1-a)
    mu=l*(1-a)/D
    gamma=(1+3*l)/(1-a)
    rho=gamma*(1+3*mu)/(1-v)
    rho2=rho-2*mu*(1+gamma*(1+a))
    B2=(1+2*v+3*v*v)/6
    discrepancy=rho2-rho*B2-sp.Rational(1,2)-gamma*(sp.Rational(1,3)+(v+a)/2)
    assert not sp.cancel(discrepancy-3*l*l*(v-a)/(2*D))
    return True

def solve_scope():
    z=I(0);one=I(1)
    A,c,b,p,S=physical_mixed()
    U={};D={};f12=[]
    for t in families(12):
        j=n(t)
        f=[prod((U[u][i]for u in t),start=one)for i in range(20)]
        if j<=8:D[t]=f
        if j<=11:U[t]=[j*dot(r,f[:i])for i,r in enumerate(A)]
        if j==12:f12.append((t,dot(b,f)-I(QF(1,12))))
    assert len(f12)==4766
    for i,r in ((6,12),(7,14),(8,16)):
        W=[u[:19]for t,u in D.items()if n(t)<=i]
        s,piv=solve_rect(W,[z]*len(W),r)
        assert all(I.box(v).sign()for v in piv)
    print('Actual original prefix V6,V7,V8 ranks',12,14,16,flush=True)
    def W(j):
        def T(x):return (1-x)*sum((k+1)*x**k for k in range(j+1))/((j+1)*(j+2))
        Q=out(A,[u*x**j for u,x in zip(p,c,strict=True)])
        return [u-v*T(x)for u,v,x in zip(Q,p,c,strict=True)]
    W2,W3=W(2),W(3)
    assert all(contains0(x-y)for x,y in zip(W2,S[2],strict=True))
    rP=dot(W2,[v**7 for v in c]);rT=W2[14]
    assert rP.sign()and rT.sign()
    assert exact_factor()
    d=certify_mixed();v,a,l=d['v'],d['a'],d['lam']
    den=(1-v)*(1+2*l)-3*l*(1-a)
    assert contains0(rP-d['scale']*3*l*l*(v-a)/(2*den))
    iq=[0,7,8,10,11,12,13,15]
    bp=[one/prod(c[i]-c[k]for k in iq if i!=k)for i in iq]
    p2={t:[rP*sum(w*f[i]for w,i in zip(bp,iq,strict=True)),rT*(f[14]-f[12]),z,z]
            for t,f in D.items()if n(t)<=8}
    assert all(contains0(sum(v)-dot(W2,D[t]))for t,v in p2.items())
    V6=[v for t,v in D.items()if n(t)<=6]
    taps=[]
    for i in (12,13):
        w,_=solve_rect([v[:12]for v in V6],[-v[i]for v in V6],12)
        taps.append(w+[z]*(i-12)+[one]+[z]*(19-i))
    W7=[t for t in D if n(t)<=7]
    rd=[[dot(w,D[t])for w in taps]for t in W7]
    ww=[dot(W3,D[t])for t in W7]
    coef,piv=solve_rect(rd,ww,2)
    assert all(t.sign()for t in coef)
    p3={t:[z,z,coef[0]*v[0],coef[1]*v[1]]for t,v in zip(W7,rd,strict=True)}
    assert all(contains0(sum(v)-dot(W3,D[t]))for t,v in p3.items())
    print('W2 ordinary degree-seven read:',rP.show(),'W2 physical twin read:',rT.show(),flush=True)
    print('W3 true d2,d3 source coordinates:',[q.show()for q in coef],flush=True)
    print('W3 C^6 bush:',dot(W3,[r**6 for r in c]).show(),flush=True)
    def wa(j,t):
        if j==2 and n(t)==8:return p2[t]
        if j==3 and n(t)==7:return p3[t]
        return [z]*4
    @lru_cache(None)
    def rp(t):
        if not t:return [z]*4
        u=max(t,key=n);k=n(u)
        if k<=5:return [z]*4
        j=10-k
        v=tuple(sorted(u+((),)*(j+1)))
        return [k*x-QF(k,j+2)*y for x,y in zip(wa(j,u),rp(v),strict=True)]
    def r12(t):
        u=max(t,key=n);k=n(u)
        if k<=5:return [z]*4
        j=11-k
        v=tuple(sorted(u+((),)*j))
        a=rp(v);out=[x*QF(k,j+1)for x in a]
        for i in range(j):out=[x-k*y for x,y in zip(out,wa(i,u),strict=True)]
        return out
    sup=[QF(0)]*4;lo=[QF(0)]*4
    sep=[0]*4;inv=0
    for t,on in f12:
        V=r12(t);assert contains0(on-sum(V)),t
        if on.sign():inv+=1
        for i,q in enumerate(V):
            sup[i]=max(sup[i],abs(q.hi),abs(q.lo))
            if q.sign():sep[i]+=1;lo[i]=max(lo[i],min(abs(q.lo),abs(q.hi)))
    print('All 4766 size-twelve original residuals agree with the four-mode exact decomposition.',flush=True)
    print('Selected mode-separated tree counts, max-absolute contributions:',sep,
          [(float(a),float(b))for a,b in zip(lo,sup,strict=True)],'total separated',inv,flush=True)
    t=((),)*4+(((),)*6,)
    l=r12(t)
    assert all(contains0(x)for x in l[:2])
    assert sum(l).sign()
    print('First ordinary12 failure directly from W3 (no W2/twin):',[r.show()for r in l],flush=True)
    t=((),)*3+(((),)*7,)
    u=r12(t)
    assert contains0(u[0]+8*rP)and all(contains0(x)for x in u[1:])
    assert u[0].sign()
    print('Pure size-eight bush isolates the scalar, not twin, obstruction:',u[0].show(),flush=True)
if __name__=='__main__':solve_scope()
