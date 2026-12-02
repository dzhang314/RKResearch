"""Exact original last/penultimate clock test over the three actual residue fields."""
from math import lcm
from sympy import Matrix, Poly, Rational, diag, symbols
from flint import fmpz_mpoly_ctx, fmpq_poly

s,p=symbols('s p')
def moment(j):
    return -Rational(1,(j+4)*(j+5))+s/((j+3)*(j+4))-p/((j+2)*(j+3))
H=Matrix(4,4,lambda i,j:moment(i+j+1))
H=H*lcm(*(int(Poly(v,s,p).clear_denoms()[0])for v in H))
AD=H.adjugate()
M=fmpz_mpoly_ctx.get(['s','p'])
FS,FP=M.gens()
def fl(e):
    d=Poly(e,s,p)
    assert all(c.q==1 for _,c in d.terms())
    return M.from_dict({m:int(c)for m,c in d.terms()})
DH=fl(H.det())
B=[fl(q)for q in (H*diag(2,3,4,5)*AD[:,0])]
F=(B[0]*B[2]-B[1]**2).primitive()[1]
G=(B[0]*B[3]-B[1]*B[2]).primitive()[1]
assert F.degrees()==G.degrees()==(8,8)
R=F.resultant(G,'p')
assert R.degrees()==(64,0)
factors=sorted(R.factor()[1],key=lambda v:v[0].degrees()[0])
assert [(f.degrees()[0],n)for f,n in factors]==[(6,4),(10,1),(30,1)]

def ipoly(f):
    v=[0]*(f.degrees()[0]+1)
    for (i,j),b in f.to_dict().items():
        assert j==0
        v[i]=int(b)
    return fmpq_poly(v)

class Fibre:
    def __init__(self,q):
        self.q=q
        self.o=fmpq_poly([1])
        self.z=fmpq_poly()
        self.x=fmpq_poly([0,1])
        self.X=[self.o]
    def fac(self,n):
        while len(self.X)<=n:
            self.X.append(self.X[-1]*self.x%self.q)
        return self.X[n]
    def inv(self,a):
        d,b,c=a.xgcd(self.q)
        assert d==self.o
        return b%self.q
    def norm(self,A):
        A=list(A)
        while A and not A[-1]:A.pop()
        return A
    def monic(self,A):
        if not A:return A
        r=self.inv(A[-1])
        return [a*r%self.q for a in A]
    def div(self,P,Q):
        P,Q=self.norm(P),self.norm(Q)
        assert Q
        x=self.inv(Q[-1])
        sol=[self.z]*max(0,len(P)-len(Q)+1)
        while len(P)>=len(Q):
            k=len(P)-len(Q);u=P[-1]*x%self.q
            sol[k]=u
            for j,v in enumerate(Q):P[j+k]=(P[j+k]-u*v)%self.q
            P=self.norm(P)
        return self.norm(sol),P
    def gcd(self,P,Q):
        while Q:
            P,Q=Q,self.div(P,Q)[1]
        return self.monic(P)
    def strip(self,Q,h):
        while len(Q)>1:
            q=self.gcd(Q,h)
            if len(q)<=1:break
            Q,r=self.div(Q,q)
            assert not r
        return Q
    def at_s(self,P):
        Q=[self.z]*(P.degrees()[1]+1)
        for (i,j),b in P.to_dict().items():
            Q[j]=(Q[j]+int(b)*self.fac(i))%self.q
        return self.norm(Q)
    def ev(self,P,q):
        r=self.z
        for v in reversed(P):r=(r*q+v)%self.q
        return r
    def pp(self,m,q):
        return self.ev(self.at_s(m),q)

def check(f):
    d=f.degrees()[0]
    K=Fibre(ipoly(f))
    j=K.gcd(K.at_s(F),K.at_s(G))
    assert len(j)-1=={6:2,10:1,30:1}[d]
    if d==6:
        assert K.strip(j,K.at_s(DH))==[K.o]
        print('Degree 6, original p gcd degree 2: all excluded by det H = 0',flush=True)
        return
    if d==10:
        assert K.strip(j,K.at_s(B[0]))==[K.o]
        print('Degree 10, original p gcd degree 1: excluded by B0 = 0',flush=True)
        return
    v=-j[0]
    for q in [DH,B[0],B[1],B[1]-B[0],FP,FP-FS+1,FS*FS-4*FP,
              B[1]*B[1]-FS*B[1]*B[0]+FP*B[0]*B[0]]:
        assert K.pp(q,v)
    W=[K.pp(q,v)for q in B]
    t=(W[1]*K.inv(W[0]))%K.q
    assert (W[2]-W[0]*t*t)%K.q==0 and (W[3]-W[0]*t**3)%K.q==0
    A=H*diag(30,20,15,12)*AD
    # These are the original three leading-polynomial coefficient rows,
    # with one nonzero common scaling factor 60 det H.
    Dm=[[K.pp(fl(A[i,j]),v)for j in range(4)]for i in range(1,4)]
    X1=[(b-t*a)%K.q for a,b in zip(Dm[0],Dm[1])]
    X2=[(b-t*t*a)%K.q for a,b in zip(Dm[0],Dm[2])]
    Y1,r1=K.div(X1,[-t,K.o]);assert not r1
    Y2,r2=K.div(X2,[-t,K.o]);assert not r2
    assert len(Y1)==len(Y2)==3
    assert K.gcd(Y1,Y2)==[K.o]
    print('Degree 30, same p linear fibre: both true penultimate quadratics coprime after only y6=y7 removal',flush=True)

if __name__=='__main__':
    print('Exact degree-64 latest-clock resultant: residue degrees 6 with multiplicity 4, 10, and 30',flush=True)
    for f,_ in factors:check(f)
