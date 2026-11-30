#!/usr/bin/env python3
"""Stdlib fixed Krylov, one-late cubic, and two-late remainder certificates."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
DEN=840
PRIMES=(1237,1361,202751,202987)
EXPECTED={
    1361:(1330,248,136,512,1124,1177,1023,196,895,59,450),
    202751:(162974,127659,60754,32626,71407,26004,3425,107328,71145,122909,94953),
    202987:(39760,51815,12732,48545,130900,47970,125823,159628,21484,90845,18797),
}





def legendre(n):
    return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
assert [56*c for c in D]==[k*legendre(7)[k] for k in range(1,8)]
assert H==[a+b for a,b in zip(legendre(6)+[0],legendre(7))]

def lin(f,x):
    v=0
    for c in reversed(f):v=v*x+c
    return v

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def integer_J(f,z):
    assert all(DEN%(i+1)==0 for i in range(len(f)))
    return lin([0]+[c*(DEN//(i+1)) for i,c in enumerate(f)],z)

def det_int(A):
    M=[r[:] for r in A]; n=len(M); sign=prev=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];sign=-sign
        piv=M[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                num=piv*M[i][k]-M[i][j]*M[j][k]
                assert num%prev==0
                M[i][k]=num//prev
            M[i][j]=0
        prev=piv
    return sign*M[-1][-1]

def det_mod(A,p):
    M=[[x%p for x in r] for r in A]; n=len(M); v=1
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];v=-v
        piv=M[j][j]; v=v*piv%p; inv=pow(piv,-1,p)
        for i in range(j+1,n):
            t=M[i][j]*inv%p
            for k in range(j+1,n):M[i][k]=(M[i][k]-t*M[j][k])%p
    return v%p

def tr(A):return [list(row) for row in zip(*A)]
def crt_col(A,k,v):return [row[:k]+[a]+row[k+1:] for row,a in zip(A,v)]
def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def coeff(f,i):return f[i] if i<len(f) else 0

def div_z(f,a):
    q=[f[-1]]
    for c in reversed(f[1:-1]):q.append(c+a*q[-1])
    q.reverse()
    r=f[0]+a*q[0]
    assert [r-a*q[0]]+[q[i-1]-a*q[i] for i in range(1,len(q))]+[q[-1]]==f
    return q,r

from math import prod

class Prime:
    def __init__(self,p):
        self.p=p;self.zero=0;self.one=1;self.dim=1
    def add(self,a,b):return (a+b)%self.p
    def mul(self,a,b):return a*b%self.p
    def neg(self,a):return -a%self.p
    def sub(self,a,b):return (a-b)%self.p
    def cn(self,a):return a%self.p
    def expand(self,a):return [a]
    def lift(self,v):return v[0]

class Monic:
    def __init__(self,B,f):
        assert f[-1]==B.one
        self.b=B;self.f=tuple(f);self.n=len(f)-1
        self.p=B.p;self.dim=B.dim*self.n;self.zero=(B.zero,)*self.n
        self.one=self.emb(B.one)
        assert self.n>=2
        self.x=(B.zero,B.one)+(B.zero,)*(self.n-2)
    def emb(self,a):return (a,)+(self.b.zero,)*(self.n-1)
    def cn(self,a):return self.emb(self.b.cn(a))
    def add(self,a,b):return tuple(map(self.b.add,a,b))
    def sub(self,a,b):return tuple(map(self.b.sub,a,b))
    def neg(self,a):return tuple(map(self.b.neg,a))
    def mul(self,a,b):
        B=self.b;n=self.n
        c=[B.zero]*(2*n-1)
        for i,x in enumerate(a):
            if x==B.zero:continue
            for j,y in enumerate(b):
                if y!=B.zero:c[i+j]=B.add(c[i+j],B.mul(x,y))
        for j in range(2*n-2,n-1,-1):
            if c[j]==B.zero:continue
            for i,z in enumerate(self.f[:-1]):
                if z!=B.zero:c[j-n+i]=B.sub(c[j-n+i],B.mul(c[j],z))
        return tuple(c[:n])
    def expand(self,a):return [v for c in a for v in self.b.expand(c)]
    def lift(self,v):
        m=self.b.dim
        return tuple(self.b.lift(v[j:j+m]) for j in range(0,self.dim,m))
    def matrix(self,a):
        cols=[]
        for i in range(self.dim):
            e=[int(i==j) for j in range(self.dim)]
            cols.append(self.expand(self.mul(a,self.lift(e))))
        return tr(cols)
    def norm(self,a):
        M=self.matrix(a);d=det_mod(M,self.p)
        assert d==det_int(M)%self.p
        return d
    def inv(self,a):
        p=self.p;n=self.dim
        M=[r+[int(i==0)] for i,r in enumerate(self.matrix(a))]
        for j in range(n):
            piv=next((i for i in range(j,n) if M[i][j]%p),None)
            assert piv is not None,"nonunit inverse"
            M[piv],M[j]=M[j],M[piv]
            u=pow(M[j][j],-1,p)
            M[j]=[x*u%p for x in M[j]]
            for k in range(n):
                if k==j:continue
                s=M[k][j]
                if s:M[k]=[(x-s*y)%p for x,y in zip(M[k],M[j])]
        v=self.lift([r[-1] for r in M])
        assert self.mul(a,v)==self.one
        return v

def rs(R,a):
    out=R.zero
    for c in a:out=R.add(out,c)
    return out
def power(R,a,k):
    out=R.one
    for _ in range(k):out=R.mul(out,a)
    return out
def ev(R,f,z):
    v=R.zero
    for a in reversed(f):v=R.add(R.mul(v,z),a)
    return v
def horner_quot(R,f,r):
    q=[f[-1]]
    for a in reversed(f[1:-1]):q.append(R.add(a,R.mul(r,q[-1])))
    q.reverse()
    return q,R.add(f[0],R.mul(r,q[0]))
def pt(R,a):
    a=list(a)
    while a and a[-1]==R.zero:a.pop()
    return a
def pa(R,a,b):
    return pt(R,(R.add(a[i] if i<len(a) else R.zero,b[i] if i<len(b) else R.zero)
                 for i in range(max(len(a),len(b)))))
def ps(R,a,k):return pt(R,(R.mul(q,k) for q in a))
def pm(R,a,b):
    if not a or not b:return []
    out=[R.zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=R.add(out[i+j],R.mul(x,y))
    return pt(R,out)
def polydet(R,M):
    n=len(M)
    if n==1:return M[0][0]
    S=[]
    for k in range(n):
        N=polydet(R,[row[:k]+row[k+1:] for row in M[1:]])
        S=pa(R,S,ps(R,pm(R,M[0][k],N),R.cn((-1)**k)))
    return S

G=[0]+D;GF=conv([-1,1],D);GL=[0]+GF
GOOD=(1361,202751,202987)

def run(p):
    f=Prime(p)
    assert DEN%p and D[-1]%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if not lin(D,x)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    groups=("O_degree","O_squarefree","O_minors","late_den","late_class",
            "one_late_cubic","one_late_moving","one_late_fixed",
            "two_late_phi","two_late_pivots","two_late_result")
    ct={g:0 for g in groups}; P={g:1 for g in groups}
    def guard(name,v):
        assert v%p!=0,(p,theta,A,name)
        ct[name]+=1;P[name]=P[name]*v%p
    def jp(f,y):
        z=sum(a*pow(y,i+1,p)*pow(i+1,-1,p) for i,a in enumerate(f))%p
        assert z==integer_J(f,y)*pow(DEN,-1,p)%p
        return z
    def card(f,r,end,start=0):
        q,e=div_z(f,r);assert not e%p and lin(q,r)%p
        return (jp(q,end)-jp(q,start))*pow(lin(q,r)%p,-1,p)%p
    for theta,A in permutations(roots,2):
        omit=[r for r in roots if r not in (theta,A)]
        HA,HT=lin(H,A)%p,lin(H,theta)%p
        assert HA and HT
        r=HT*pow(HA,-1,p)%p
        ZA=[card(G,i,A) for i in omit];ZT=[card(G,i,theta) for i in omit]
        CF=[(u-r*v)%p for u,v in zip(ZT,ZA)]
        P0,e=div_z(D,theta);P0,e2=div_z(P0,A)
        assert e%p==e2%p==0 and P0[-1]==429
        pb=ps(f,P0,pow(429,-1,p))
        g=conv(conv([0,1],[-theta,1]),[-A,1])
        Card=[];Ubas=[];Bp=[];F=[]
        for u in omit:
            v,e=div_z(pb,u);assert not e%p
            der=lin(v,u)%p
            assert der and lin(g,u)%p
            row=ps(f,v,pow(der,-1,p))
            Card.append(row)
            us=ps(f,row,pow(lin(g,u)%p,-1,p))
            Ubas.append(us)
            psrc=conv(g,us)
            Bp.append([(jp(psrc,j)-lin(H,j)*pow(HT,-1,p)*jp(psrc,theta))%p for j in omit])
            ff=card(GF,u,1,A);ll=card(GL,u,1)
            assert ff and ll
            F.append((u-theta)*ff*pow(ll*der%p,-1,p)%p)
        B=tr(Bp)
        S=[[[B[i][j],(-omit[i])%p] if i==j else [B[i][j]] for j in range(4)] for i in range(4)]
        Rows=[[[v] for v in CF]]
        for _ in range(3):
            old=Rows[-1]; new=[]
            for j in range(4):
                v=[]
                for i in range(4):v=pa(f,v,pm(f,old[i],S[i][j]))
                new.append(v)
            Rows.append(new)
        O=polydet(f,Rows)
        assert len(O)==7
        guard("O_degree",O[-1])
        C=Monic(f,ps(f,O,pow(O[-1],-1,p)))
        guard("O_squarefree",C.norm(ev(C,list(map(C.cn,[i*c for i,c in enumerate(O)][1:])),C.x)))
        cof=[]
        for j in range(4):
            m=ps(f,polydet(f,[q[:j]+q[j+1:] for q in Rows[:3]]),(-1)**j)
            v=ev(C,list(map(C.cn,m)),C.x)
            guard("O_minors",C.norm(v));cof.append(v)
        def interp_C(bases,vals):
            return [rs(C,(C.mul(v,C.cn(coeff(q,i))) for v,q in zip(vals,bases))) for i in range(4)]
        U=interp_C(Ubas,cof)
        W=[C.mul(C.cn(fv),C.inv(w)) for fv,w in zip(F,cof)]
        x0=rs(C,W)
        x1=rs(C,(C.mul(v,C.cn(u)) for v,u in zip(W,omit)))
        guard("late_den",C.norm(x0))
        z=C.mul(x1,C.inv(x0))
        for z0 in (C.zero,C.cn(theta),C.cn(A)):guard("late_class",C.norm(C.sub(z,z0)))
        pz=ev(C,list(map(C.cn,pb)),z);uz=ev(C,U,z)
        guard("late_class",C.norm(pz))
        guard("late_den",C.norm(uz))
        lam=C.neg(C.mul(pz,C.inv(uz)))
        q=pa(C,list(map(C.cn,pb)),ps(C,U,lam))
        R3,rem=horner_quot(C,q,z)
        assert rem==C.zero and len(R3)==4 and R3[-1]==C.one
        for t in (C.zero,C.cn(theta),C.cn(A),z):
            guard("one_late_cubic",C.norm(ev(C,R3,t)))
        L=Monic(C,R3)
        guard("one_late_cubic",L.norm(ev(L,list(map(L.emb,[C.mul(C.cn(i),v) for i,v in enumerate(R3)][1:])),L.x)))
        def rel(R,x,y):
            def term(x,y):
                return R.mul(R.mul(power(R,x,3),R.sub(R.mul(R.cn(2),y),x)),ev(R,list(map(R.cn,P0)),y))
            return R.sub(term(x,y),term(y,x))
        for t in (theta,A):
            for x0,x1 in ((L.cn(t),L.x),(L.x,L.cn(t))):
                guard("one_late_moving",L.norm(rel(L,x0,x1)))
        guard("one_late_moving",L.norm(L.sub(L.cn(theta),L.mul(L.cn(2),L.x))))
        for x0,x1 in ((theta,A),(A,theta)):
            guard("one_late_fixed",rel(f,x0,x1))
        guard("one_late_fixed",theta-2*A)
        D0=L.add(L.add(L.mul(L.x,L.x),L.mul(L.emb(R3[2]),L.x)),L.emb(R3[1]))
        D1=L.add(L.x,L.emb(R3[2]))
        R2=Monic(L,[D0,D1,L.one])
        a,b=rel(R2,R2.emb(L.x),R2.x)
        det=L.add(L.mul(a,L.sub(a,L.mul(b,D1))),L.mul(L.mul(b,b),D0))
        guard("one_late_moving",L.norm(det))

        # Φ(z) misses infinity exactly when the degree-three leading coefficient is a unit.
        cv=[C.mul(C.cn(a),u) for a,u in zip(ZA,cof)]
        caps=[];Phi=[]
        for rho,a in zip(omit,cv):
            q=[a]
            for b in omit:
                if b!=rho:q=pm(C,q,[C.cn(b),C.cn(-1)])
            caps.append(q);Phi=pa(C,Phi,q)
        assert len(Phi)==4
        guard("two_late_phi",C.norm(Phi[-1]))
        E=Monic(C,ps(C,Phi,C.inv(Phi[-1])))
        raw=[]
        for i in range(4):
            q=[]
            for cap,b,ca in zip(caps,omit,Card):
                der=lin([i*c for i,c in enumerate(pb)][1:],b)%p
                q=pa(C,q,ps(C,cap,C.cn(der*coeff(ca,i))))
            raw.append(q)
        assert raw[3]==Phi
        la=ev(E,list(map(E.emb,raw[2])),E.x)
        guard("two_late_pivots",E.norm(la))
        qi=E.inv(la)
        q0,q1=[E.mul(ev(E,list(map(E.emb,raw[i])),E.x),qi) for i in range(2)]
        J=Monic(E,[q0,q1,E.one])
        gp=[J.cn(v) for v in conv(g,pb)]
        gu=[J.emb(E.emb(v)) for v in pm(C,list(map(C.cn,g)),U)]
        a0,a1=ev(J,gp,J.x);b0,b1=ev(J,gu,J.x)
        d=E.sub(E.mul(a0,b1),E.mul(a1,b0))
        guard("two_late_result",E.norm(d))
    assert list(ct.values())==[30,30,120,60,120,150,180,90,30,30,30]
    out=tuple(P.values())
    assert out==EXPECTED[p]
    print(f"{p}: 30 ordered pairs; {sum(ct.values())} grouped unit guards {out}.")
for p in GOOD:run(p)
print("Independent stdlib monic-algebra inversions and integer/modular determinants agree.")
