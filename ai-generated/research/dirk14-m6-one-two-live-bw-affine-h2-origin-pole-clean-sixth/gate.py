#!/usr/bin/env python3
"""Exact unheaded forward-origin affine pole: distinct true sixth scaling."""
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


from functools import lru_cache
from itertools import permutations,product

P=[[] for _ in range(7)]; R=[[] for _ in range(7)]
for j in range(6):
    bj=mul(b,pw(r,j));U=mul(pw(H,5-j),pw(v,j))
    P_terms=[sub(bj,mul(r,a)),sub(a,bj)]
    Q_terms=[sub(U,mul(v,d)),sub(mul(H,d),U)]
    for k in range(2):
        g,e=qr(P_terms[k],[-1,1]);h,f=qr(Q_terms[k],[-1,1])
        assert not e and not f
        P[j+1-k].append((j,g));R[j+1-k].append((j,h))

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


P0=val(P,0);R0=val(R,0)
Pm=val(P,-1);Rm=val(R,-1)
assert P0==R0==[0,0,1,2,3,3,4]
assert Pm==[1,0,1,0,1,0,1] and Rm==[0,0,1,2,2,2,3]
assert deg(P)==[3,4,4,4,4,5,5] and deg(R)==[9]*7
# Coefficients of the H-scaled first-three hull in ascending A powers.
# H, -((1+r)H+v), rH+(1+r)v = -6r^2, -rv.
B=[H,sc(add(mul([1,1],H),v),-1),
   add(mul(r,H),mul([1,1],v)),sc(mul(r,v),-1)]
assert B[2]==[0,0,-6]
def cube_bound(u,op):
    return [op(sum(u[s] for s in tup) for tup in product(range(4),repeat=3) if sum(tup)==j)
            for j in range(10)]
F0=cube_bound([ord_at(a,0) for a in B],min)
Fm=cube_bound([ord_at(a,-1) for a in B],min)
Fd=cube_bound([len(a)-1 for a in B],max)
assert F0==[0,0,0,0,2,2,4,4,6,6]
assert Fm==[0,1,0,1,0,1,0,1,2,3]
assert Fd==[6,7,8,9,8,9,8,9,8,9]
L=[]
for U,V,U2,V2,U3,V3 in ((P0,R0,Pm,Rm,deg(P),deg(R)),
                          (P0,F0,Pm,Fm,deg(P),Fd),
                          (R0,F0,Rm,Fm,deg(R),Fd)):
    L.append((bound(U,V,min),bound(U2,V2,min),bound(U3,V3,max)))
assert L==[(19,3,84),(24,3,93),(24,9,135)]

# Improve the first minimum from 19 to 22 by computing the actual
# signed truncated determinant in Z[c0,...,c5][r], not a residue.
# A monomial has hex digit exponents at most 12, so encodings
# adding the digit code of each c_j can never carry.
def trunc_pq():
    table=lambda seq:[[(k,1<<(4*j),a) for j,c in e for k,a in enumerate(c) if a] for e in seq]
    a,b=table(P),table(R)
    rows=[[[]]*i+a[::-1]+[[]]*(5-i) for i in range(6)]
    rows += [[[]]*i+b[::-1]+[[]]*(5-i) for i in range(6)]
    orders=[[min(k for k,_,_ in c) if c else 100 for c in row] for row in rows]
    @lru_cache(None)
    def low(i,mask):
        if i==12:return 0
        return min(k+low(i+1,mask|(1<<j)) for j,k in enumerate(orders[i]) if not(mask&(1<<j)))
    assert low(0,0)==19
    state={0:{(0,0):1}}
    sizes=[]
    lim=21
    for i,row in enumerate(rows):
        nxt={}
        for mask,terms in state.items():
            for j,co in enumerate(row):
                if mask&(1<<j) or not co:continue
                m=mask|(1<<j);remain=low(i+1,m)
                if orders[i][j]+min(k for k,_ in terms)+remain>lim:continue
                out=nxt.setdefault(m,{})
                sign=-1 if (mask>>(j+1)).bit_count()%2 else 1
                for (va,mo),c in terms.items():
                    for k,jj,z in co:
                        if va+k+remain>lim:continue
                        y=va+k,mo+jj
                        old=out.get(y,0)+sign*c*z
                        if old:out[y]=old
                        else:out.pop(y,None)
        state={m:s for m,s in nxt.items() if s}
        sizes.append(sum(map(len,state.values())))
    assert not state and sizes==[21,106,445,1449,4184,8890,5400,2968,1404,572,156,0]
trunc_pq()
print("Exact unpadded coefficient data and padded bounds: orders r=(22,24,24), r+1=(3,3,9); degrees=(84,93,135).")

def combine(seq,c,p):
    z=[]
    for j,a in seq:z=add(z,sc(a,c[j]))
    return trim(x%p for x in z)

def fixed_roots(p):
    D=[1,-27,225,-825,1485,-1287,429]
    roots=[u for u in range(p) if ev(D,u)%p==0]
    assert len(roots)==6 and not ({0,1}&set(roots))
    z=[1]
    for t in roots:z=trim(x%p for x in mul(z,[-t,1]))
    assert [429*x%p for x in z]==[x%p for x in D]
    return roots

def data(ts,t,p):
    inv=lambda u:pow(u%p,-1,p)
    f=[1]
    for z in ts:
        if z!=t:f=trim(v%p for v in mul(f,[-z,1]))
    assert len(f)==6 and f[-1]==1 and ev(f,t)%p!=0
    Z=(1-t)%p; assert Z
    if direct:
        fc=[sum(f[i]*comb(i,j) for i in range(j,6))*pow(-Z,j,p)%p for j in range(6)]
    else:
        fc=[]
        for u in reversed(f):fc=trim(a%p for a in add(mul(fc,[1,-Z]),[u]))
        fc=fc+[0]*(6-len(fc))
    Ip=lambda q,u:sum(a*inv(j+1)*pow(u,j+1,p) for j,a in enumerate(q))%p
    P_t=sc([0]+f,inv(t*ev(f,t)))
    C_t=mul([0,-1,1],f)
    delta=Ip(P_t,t)
    beta=Ip(C_t,1)*inv(ev(C_t,t))%p
    L7=[(-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert beta and (56*beta*ev(L7,t)**2)%p==1
    assert delta==beta*(1-ev(L7,t)**2)*inv(2)%p
    lam=delta*inv(Z)%p
    t0=Ip(P_t,1)*inv(56*Z*beta)%p
    pi=inv(Z)
    Fp=ev(fc,pi)%p
    assert Fp and Fp==f[0]
    func0=[(inv(j+1)-lam-(t0 if j==0 else 0))%p for j in range(6)]
    func1=[(inv(j+2)-lam)%p for j in range(6)]
    assert sum(a*b for a,b in zip(fc,func0))%p==0
    assert sum(a*b for a,b in zip(fc,func1))%p==0
    if direct:
        LF=sum(a*sum(pow(pi,j-1-k,p)*func1[k] for k in range(j)) for j,a in enumerate(fc))%p
    else:
        V,er=qr(sub(fc,[Fp]),[-pi,1],p);assert not er
        LF=sum(a*func1[j] for j,a in enumerate(V))%p
    func2=[(pow(pi,j,p)*LF-Fp*sum(pow(pi,j-1-k,p)*func1[k] for k in range(j)))%p for j in range(6)]
    return [a*pow(pi,j,p)%p for j,a in enumerate(fc)],[func0,func1,func2],Z

def determinant(rows,ss,zero):
    out=zero
    for k in ss:
        y=rows[0][k[0]]*rows[1][k[1]]*rows[2][k[2]]
        if sum(k[i]>k[j] for i in range(3) for j in range(i+1,3))%2:y=-y
        out+=y
    return out
SS=list(permutations(range(3)))

def syl(b,c,p):
    n,m=len(b)-1,len(c)-1
    rows=[[0]*i+b[::-1]+[0]*(m-i-1) for i in range(m)]
    rows += [[0]*i+c[::-1]+[0]*(n-i-1) for i in range(n)]
    value=1
    for j in range(m+n):
        k=next((k for k in range(j,m+n) if rows[k][j]%p),None)
        if k is None:return 0
        if k!=j:rows[j],rows[k]=rows[k],rows[j];value=-value
        d=rows[j][j]%p;value=value*d%p;di=pow(d,-1,p)
        for i in range(j+1,m+n):
            u=rows[i][j]*di%p
            if u:
                for k in range(j+1,m+n):rows[i][k]=(rows[i][k]-u*rows[j][k])%p
    return value

def evaluate_W(C,rr,Z,p):
    V=[ev(c,rr)*pow(Z,3-j,p)%p for j,c in enumerate(B)];rows=[]
    for func in C:
        rows.append([[func[3-j+k]*V[j]%p for j in range(4)] for k in range(3)])
    v=[]
    for t in SS:
        q=mul(mul(rows[0][t[0]],rows[1][t[1]]),rows[2][t[2]])
        sign=(-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
        v=add(v,sc(q,sign))
    return [a%p for a in v]+[0]*(10-len(v))

def direct_res(A,C,M,p):
    out=[]
    for left,right,degree in ((A[0],A[1],84),(A[0],None,93),(A[1],None,135)):
        t=[];z=[1]
        for rr in range(degree+1):
            l=[ev(a,rr)%p for a in left]
            r=[ev(a,rr)%p for a in right] if right is not None else evaluate_W(C,rr,M,p)
            v=syl(l,r,p)
            d=(v-ev(t,rr))*pow(ev(z,rr)%p,-1,p)%p
            t=trim(a%p for a in add(t,sc(z,d)));z=trim(a%p for a in mul(z,[-rr,1]))
        out.append(t)
    return out

def fast_res(A,C,M,p):
    from flint import nmod_mpoly_ctx
    ctx=nmod_mpoly_ctx.get(["A","r"],p);a,r0=ctx.gens()
    pp,qq=[ctx.from_dict({(k,j):x for k,d in enumerate(f) for j,x in enumerate(d) if x}) for f in A]
    b=[sum(v*r0**k for k,v in enumerate(c))*a**j*pow(M,3-j,p) for j,c in enumerate(B)]
    W=determinant([[sum(b[3-j]*L[j+k] for j in range(4)) for k in range(3)]
                   for L in C],SS,ctx.constant(0))
    out=[]
    for P,Q,d in ((pp,qq,84),(pp,W,93),(qq,W,135)):
        v=P.resultant(Q,"A");assert v.degrees()==(0,d)
        s=v.to_dict();out.append([int(s.get((0,i),0)) for i in range(d+1)])
    return out

for p in (2591,202751):
    assert p%429 and all(p%j for j in range(2,isqrt(p)+1))
    roots=fixed_roots(p);dig=sha256()
    for t in roots:
        fc,C,Z=data(roots,t,p)
        src=[[combine(z,fc,p) for z in V] for V in (P,R)]
        res=(direct_res if direct else fast_res)(src,C,Z,p)
        assert tuple(len(a)-1 for a in res)==(84,93,135)
        us=[]
        for q0,j in zip(res,(59,68,110)):
            assert not any(q0[:22])
            v,er=qr(q0[22:],[1,3,3,1],p)
            assert not er and len(v)==j+1 and v[-1]
            us.append(v)
            for a in v:dig.update(int(a).to_bytes(4,"big"))
        assert gcd(gcd(us[0],us[1],p),us[2],p)==[1]
    print(f"{p}: 6 complete t assignments, divided determinant degrees 59/68/110, gcd 1; {dig.hexdigest()}.")
