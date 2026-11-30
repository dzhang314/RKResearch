#!/usr/bin/env python3
"""Independent polynomial coefficients, degree-7 span and checked pivot witnesses."""
from itertools import permutations, combinations
from math import comb,isqrt
from algebra import lin, div_z, integer_J, det_int, det_mod
D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
DEN=840
PRIMES=(1237,1361,202751,202987)
L7=[(-1)**(7+k)*comb(7,k)*comb(7+k,k) for k in range(8)]
assert [56*c for c in D]==[i*L7[i] for i in range(1,8)]

def mons(n):
    return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]

def addexp(s,t):return tuple(x+y for x,y in zip(s,t))

def independent_pivot(A,p):
    C=[list(row) for row in A]; n=len(C); cols=len(C[0])
    idx=list(range(n)); r=0; select=[]
    for col in range(cols):
        i=next((k for k in range(r,n) if C[k][col]%p),None)
        if i is None:continue
        C[r],C[i]=C[i],C[r];idx[r],idx[i]=idx[i],idx[r]
        v=C[r][col]%p
        assert v
        iv=pow(v,-1,p)
        for k in range(r+1,n):
            m=C[k][col]*iv%p
            if m:C[k]=[(x-m*y)%p for x,y in zip(C[k],C[r])]
        select.append(col);r+=1
        if r==n:break
    return idx[:r],select

def witness(A,p,r):
    rows,cols=independent_pivot(A,p)
    assert len(rows)==len(cols)==r
    sub=[[A[i][j] for j in cols] for i in rows]
    v=det_mod(sub,p)
    assert v and v==det_int(sub)%p
    return v

EXPECTED={1237:(896,987),1361:(564,1356),
          202751:(147874,132033),202987:(103202,147794)}
for p in PRIMES:
    assert DEN%p and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=[a for a in range(p) if not lin(D,a)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    def fixedDiv(a,r):
        q,e=div_z(a,r);assert e%p==0
        return [c%p for c in q]
    zexp=(0,0,0)
    def C(v):return {zexp:v%p} if v%p else {}
    B={(1,0,0):1};D1={(0,1,0):1};E={(0,0,1):1}
    def add(a,b):
        o=a.copy()
        for k,v in b.items():
            x=(o.get(k,0)+v)%p
            if x:o[k]=x
            else:o.pop(k,None)
        return o
    def scale(a,t):return {k:w for k,v in a.items() if (w:=v*t%p)}
    def mul(a,b):
        out={}
        for l,u in a.items():
            for r,v in b.items():
                k=addexp(l,r)
                q=(out.get(k,0)+u*v)%p
                if q:out[k]=q
                else:out.pop(k,None)
        return out
    def val(a,s):
        return sum(v*pow(s[0],i,p)*pow(s[1],j,p)*pow(s[2],k,p) for (i,j,k),v in a.items())%p
    def evX(a,x):
        y={}
        for c in reversed(a):y=add(scale(y,x),c)
        return y
    def addX(a,b):
        return [add(a[i] if i<len(a) else {},b[i] if i<len(b) else {})
                for i in range(max(len(a),len(b)))]
    def mulX(a,b):
        t=[{} for _ in range(len(a)+len(b)-1)]
        for i,u in enumerate(a):
            for j,v in enumerate(b):t[i+j]=add(t[i+j],mul(u,v))
        return t
    def primX(a):
        return [{}]+[scale(c,pow(i,-1,p)) for i,c in enumerate(a,1)]
    def X(a):return list(map(C,a))
    md=mons(7);lookup={v:i for i,v in enumerate(md)}
    nums=[0,0];products=[1,1]
    for th,A in permutations(roots,2):
        om=[r for r in roots if r not in (th,A)]
        p0=fixedDiv(fixedDiv(D,th),A);pb=[v*pow(429,-1,p)%p for v in p0]
        assert pb[-1]==1 and pb[0] and lin(pb,th)%p
        U=[{}]*4;card=[];W=[];ell=[add(B,add(scale(D1,r),scale(E,r*r))) for r in om]
        for r,l in zip(om,ell):
            pqr=fixedDiv(pb,r);gqr=fixedDiv(G,r)
            der=lin(pqr,r)%p
            jp=integer_J(gqr,A)*pow(DEN,-1,p)%p
            assert jp==sum(c*pow(A,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(gqr))%p
            zeta=jp*pow(lin(gqr,r)%p,-1,p)%p
            w=zeta*der*(r-th)%p;assert w
            s=[v*pow(der,-1,p)%p for v in pqr]
            card.append(s);W.append(w)
            U=addX(U,[scale(l,v*pow(w,-1,p)) for v in s])
        H=X([0,-th,1])
        J0=primX(mulX(H,X(pb)))
        for hasZero in (False,True):
            if hasZero:
                tmp=addX(U,[scale(U[0],-v*pow(pb[0],-1,p)) for v in pb])
                assert tmp[0]=={}
                Ju=primX(mulX(H,tmp[1:]))
            else:
                t=addX([scale(U[0],429*v) for v in pb],[scale(c,-p0[0]) for c in U])
                assert t[0]=={}
                Ju=primX(mulX(X([-th,1]),t))
            BF=[]
            for Jp in (J0,Ju):
                Inter=[{}]*4
                for j,(r,w,Ca) in enumerate(zip(om,W,card)):
                    v=scale(evX(Jp,r),w*(r if hasZero else 1))
                    for i,l in enumerate(ell):
                        if j!=i:v=mul(v,l)
                    Inter=addX(Inter,[scale(v,u) for u in Ca])
                BF.append(Inter)
            B0,Bu=BF
            i=0 if hasZero else 3
            F=[B0[i],Bu[i],add(mul(evX(J0,th),evX(Bu,th)),scale(mul(evX(Ju,th),evX(B0,th)),-1))]
            rows=[]
            for v,d in zip(F,(3,4,4)):
                assert v and all(sum(k)==d for k in v)
                for mon in mons(7-d):
                    row=[0]*len(md)
                    for k,c in v.items():row[lookup[addexp(k,mon)]]=c
                    rows.append(row)
            assert len(rows)==35 and len(md)==36
            points=[(i*j%p,-i-j,1) for i,j in combinations(om,2)]
            assert all(val(v,g)==0 for v in F for g in points)
            vals=[[pow(a,i,p)*pow(b,j,p)*pow(c,k,p)%p for i,j,k in md] for a,b,c in points]
            witness(vals,p,6)
            d=witness(rows,p,30)
            products[int(hasZero)]=products[int(hasZero)]*d%p
            nums[int(hasZero)]+=1
    assert nums==[30,30]
    assert tuple(products)==EXPECTED[p]
    print(f"{p}: 30 pairs per origin chart, rank 30/36 with lifted pivot products {tuple(products)}.")
print("The independent integer Bareiss witnesses agree with modular rank in both charts.")
