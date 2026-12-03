#!/usr/bin/env python3
"""Exact shared-pole neutral fourth: original padded resultants, 2 backends."""
from fractions import Fraction as Q
from math import comb,isqrt
from hashlib import sha256
from sys import argv

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])

def trim(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    return p
def add(a,b):
    q=[0]*max(len(a),len(b))
    for i,v in enumerate(a):q[i]+=v
    for i,v in enumerate(b):q[i]+=v
    return trim(q)
def sc(a,k):return trim(k*v for v in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):z[i+j]+=u*v
    return trim(z)
def pw(a,n):
    z=[1]
    for _ in range(n):z=mul(a,z)
    return z
def ev(a,r):
    z=0
    for v in reversed(a):z=z*r+v
    return z
def prim(a):return [0]+[Q(v,j+1) for j,v in enumerate(a)]
def qr(a,b,p=None):
    no=(lambda z:trim(z)) if p is None else (lambda z:trim(v%p for v in z))
    aa=no(a);bb=no(b)
    assert bb
    out=[0]*max(0,len(aa)-len(bb)+1)
    while len(aa)>=len(bb):
        j=len(aa)-len(bb)
        if p is None:
            c,e=divmod(aa[-1],bb[-1]);assert e==0
        else:c=aa[-1]*pow(bb[-1],-1,p)%p
        out[j]=c;aa=no(sub(aa,[0]*j+sc(bb,c)))
    return no(out),aa
def gcd(a,b,p):
    while b:a,b=b,qr(a,b,p)[1]
    return sc([v*pow(a[-1],-1,p)%p for v in a],1)

r=[0,1];H=[1,-4,1];v=[0,-1,-1];M=[5,-14,5]
a=mul(pw(r,3),[2,-1]);b=[-1,2]
d=mul(mul(mul(pw(r,3),[-2,1]),[1,2,1]),M)

# Original first-three primitive H^4*Phi(v/H)=d*Phi(1).
assert add(add(sc(pw(v,4),3),sc(mul(mul([1,1],pw(v,3)),H),-4)),
           sc(mul(mul(r,pw(v,2)),pw(H,2)),6)) == mul(d,b)

P=[[] for _ in range(7)]; R=[[] for _ in range(7)]
for j in range(6):
    bj=mul(b,pw(r,j));U=mul(pw(H,5-j),pw(v,j))
    tab_P=[sub(bj,mul(r,a)),sub(a,bj)]
    tab_R=[sub(U,mul(v,d)),sub(mul(H,d),U)]
    for k in range(2):
        p,e=qr(tab_P[k],[-1,1]);q,f=qr(tab_R[k],[-1,1])
        assert not e and not f
        P[5-j+k].append((j,p));R[5-j+k].append((j,q))

N=[[0,0,0,20,20],[0,0,-20,-40,-20],[0,10,18,18,10],
   [0,-16,16,-16],[1,0,0,1]]
# Cross-check the normalized quartic in characteristic zero. Both
# polynomials in r have degree at most 4; these 5 exact evaluations suffice.
for k in map(Q,[0,1,-1,2,-3]):
    p3=[0,k,-(1+k),1];phi=prim(p3)
    p4=mul(p3,[-ev(v,k),ev(H,k)]) # the extra H factor avoids any division in r
    q=sc(sub(mul(p4,prim(phi)),mul(phi,prim(p4))),-240)
    assert q[:4]==[0]*4 and q[4:]==trim(ev(g,k) for g in N)
N=[[(0,g)] for g in N]

def ord_at(a,t):
    A=trim(sum(a[j]*comb(j,i)*t**(j-i) for j in range(i,len(a)))
           for i in range(len(a)))
    return next(i for i,v in enumerate(A) if v!=0)

def val(L,t):return [min(ord_at(g,t) for j,g in a if g) for a in L]
def deg(L):return [max(len(g)-1 for j,g in a if g) for a in L]

def bound(a,b,f):
    m,n=len(a)-1,len(b)-1
    rows=[[None]*j+a[::-1]+[None]*(n-j-1) for j in range(n)]
    rows += [[None]*j+b[::-1]+[None]*(m-j-1) for j in range(m)]
    cur={0:0}
    for row in rows:
        nxt={}
        for mask,s in cur.items():
            for j,w in enumerate(row):
                if w is None or (mask>>j)&1:continue
                k=mask|(1<<j)
                nxt[k]=f(nxt.get(k,s+w),s+w)
        cur=nxt
    return cur[(1<<(n+m))-1]

assert val(P,0)==val(R,0)==[4,3,3,2,1,0,0]
assert val(N,0)==[3,2,1,1,0]
assert val(P,-1)==[1,0,1,0,1,0,1]
assert val(R,-1)==[3,2,2,2,1,0,0]
assert val(N,-1)==[1,2,1,0,1]
assert deg(P)==[5,5,4,4,4,4,3]
assert deg(R)==[9]*7 and deg(N)==[4,4,4,3,3]
L=[]
for A in (P,R):
    L.append((bound(val(A,0),val(N,0),min),
              bound(val(A,-1),val(N,-1),min),
              bound(deg(A),deg(N),max)))
assert L==[(13,2,41),(13,5,60)]
print("Exact characteristic-zero padded valuation bounds r, r+1, degree:",L)

def combine(pol,c,p):
    a=[]
    for j,q in pol:a=add(a,sc(q,c[j]))
    return trim(v%p for v in a)

def syl_det(b,c,p):
    assert len(b)==7 and len(c)==5
    rows=[[0]*k+b[::-1]+[0]*(3-k) for k in range(4)]
    rows+=[[0]*k+c[::-1]+[0]*(5-k) for k in range(6)]
    val=1
    for j in range(10):
        k=next((k for k in range(j,10) if rows[k][j]%p),None)
        if k is None:return 0
        if k!=j:
            rows[k],rows[j]=rows[j],rows[k]
            val=-val
        d=rows[j][j]%p
        val=val*d%p;dinv=pow(d,-1,p)
        for i in range(j+1,10):
            a=rows[i][j]*dinv%p
            if a:
                for z in range(j+1,10):rows[i][z]=(rows[i][z]-a*rows[j][z])%p
    return val

def res_direct(A,B,degmax,p):
    ans=[];prod=[1]
    for t in range(degmax+1):
        left=[ev(x,t)%p for x in A]
        right=[ev(x,t)%p for x in B]
        d=syl_det(left,right,p)
        correction=(d-ev(ans,t))*pow(ev(prod,t)%p,-1,p)%p
        ans=trim(v%p for v in add(ans,sc(prod,correction)))
        prod=trim(v%p for v in mul(prod,[-t,1]))
    return ans

def res_fast(A,B,degmax,p):
    from flint import nmod_mpoly_ctx
    C=nmod_mpoly_ctx.get(["w","r"],p)
    a,b=[C.from_dict({(j,k):int(v) for j,row in enumerate(U)
                     for k,v in enumerate(row) if v}) for U in (A,B)]
    assert a.degrees()[0]==6 and b.degrees()[0]==4
    c=a.resultant(b,"w")
    assert c.degrees()==(0,degmax)
    z=c.to_dict()
    return trim(int(z.get((0,j),0)) for j in range(degmax+1))

def fixed_roots(p):
    D=[1,-27,225,-825,1485,-1287,429]
    roots=[u for u in range(p) if ev(D,u)%p==0]
    assert len(roots)==6 and not ({0,1}&set(roots))
    F=[1]
    for t in roots:F=trim(v%p for v in mul(F,[-t,1]))
    assert [429*v%p for v in F]==[v%p for v in D]
    return roots

def f_coeffs(roots,t,p):
    f=[1]
    for v in roots:
        if t!=v:f=trim(v%p for v in mul(f,[-v,1]))
    assert len(f)==6 and f[-1]==1
    if direct: return [sum(f[i]*comb(i,j) for i in range(j,6))*pow(t-1,j,p)%p for j in range(6)]
    g=[]
    for v in reversed(f):g=trim(z%p for z in add(mul(g,[1,t-1]),[v]))
    return g+[0]*(6-len(g))

for p in (2591,202751):
    assert 0!=429%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=fixed_roots(p);dig=sha256()
    for t in roots:
        co=f_coeffs(roots,t,p)
        nn=[combine(a,[1],p) for a in N]
        out=[]
        for a,m in ((P,41),(R,60)):
            aa=[combine(x,co,p) for x in a]
            raw=(res_direct if direct else res_fast)(aa,nn,m,p)
            assert len(raw)==m+1 and raw[-1]!=0
            assert not any(raw[:13])
            ans,rem=qr(raw[13:], [1,2,1],p)
            assert not rem and len(ans)==m+1-15 and ans[-1]!=0
            out.append(ans)
            for x in ans:dig.update(int(x).to_bytes(4,"big"))
        assert gcd(*out,p)==[1]
    print(f"{p}: 6 complete t assignments, divided resultant degrees 26/45, gcd 1 in all fibres; {dig.hexdigest()}.")
