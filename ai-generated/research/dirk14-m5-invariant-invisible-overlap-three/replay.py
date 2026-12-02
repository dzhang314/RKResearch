#!/usr/bin/env python3
"""Fixed sixth/fifth proper common-root guards for the outside overlap."""
from itertools import combinations, permutations
from math import comb, isqrt, prod

D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D
ROOTS = {202751:[8122,39185,86172,116580,163567,194630],
         202987:[9318,19286,22445,180543,183702,193670]}

class Fp:
    def __init__(self,p):
        self.p=p
    def inv(self,x):
        return pow(x%self.p,-1,self.p)
    def trim(self,f):
        f=[a%self.p for a in f]
        while f and not f[-1]: f.pop()
        return f
    def coeff(self,f,i):
        return f[i] if i<len(f) else 0
    def sc(self,f,a):
        return self.trim([a*c for c in f])
    def add(self,f,g):
        return self.trim([self.coeff(f,i)+self.coeff(g,i) for i in range(max(len(f),len(g)))])
    def sub(self,f,g):
        return self.add(f,self.sc(g,-1))
    def mul(self,f,g):
        if not f or not g: return []
        r=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g): r[i+j]+=a*b
        return self.trim(r)
    def product(self,fs):
        r=[1]
        for f in fs:r=self.mul(r,f)
        return r
    def hull(self,rs):
        return self.product([-r,1] for r in rs)
    def ev(self,f,x):
        y=0
        for a in reversed(f):y=(x*y+a)%self.p
        return y
    def div(self,f,g):
        f,g=self.trim(f),self.trim(g)
        lead=self.inv(g[-1])
        q=[0]*max(0,len(f)-len(g)+1)
        while len(f)>=len(g):
            j=len(f)-len(g)
            q[j]=lead*f[-1]%self.p
            f=self.sub(f,[0]*j+self.sc(g,q[j]))
        return self.trim(q),f
    def rem(self,f,g):
        return self.div(f,g)[1]
    def exact(self,f,g):
        q,r=self.div(f,g)
        assert not r
        return q
    def gcd(self,f,g):
        f,g=self.trim(f),self.trim(g)
        while g:f,g=g,self.rem(f,g)
        return self.sc(f,self.inv(f[-1])) if f else []
    def multiplegcd(self,fs):
        ans=[]
        for f in fs:ans=self.gcd(ans,f)
        return ans
    def integral(self,f):
        return [0]+[a*self.inv(j+1)%self.p for j,a in enumerate(f)]
    def J(self,f,x):
        return self.ev(self.integral(f),x)
    def cardinal(self,X):
        return {r:self.sc(self.hull(t for t in X if t!=r),
                          self.inv(prod(r-t for t in X if t!=r))) for r in X}
    def interp(self,X,values):
        r=[]
        for a,v in zip(self.cardinal(X).values(),values):r=self.add(r,self.sc(a,v))
        return r
    def det(self,M):
        M=[list(row) for row in M]
        d=1
        for i in range(len(M)):
            k=next((k for k in range(i,len(M)) if M[k][i]%self.p),None)
            if k is None:return 0
            if k!=i:M[i],M[k]=M[k],M[i]; d=-d
            z=M[i][i]%self.p
            d=d*z%self.p
            w=self.inv(z)
            for j in range(i+1,len(M)):
                c=w*M[j][i]%self.p
                for h in range(i+1,len(M)):M[j][h]=(M[j][h]-c*M[i][h])%self.p
        return d
    def result(self,f,g):
        f,g=self.trim(f),self.trim(g)
        m,n=len(f)-1,len(g)-1
        return self.det([[0]*i+f+[0]*(n-1-i) for i in range(n)]
                        +[[0]*i+g+[0]*(m-1-i) for i in range(m)])
    def powersum(self,terms):
        a=[]
        for t in terms:a=self.add(a,t)
        return a
    def leg(self,n):
        return [(-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]

def setup(p):
    B=Fp(p)
    assert all(p%i for i in range(2,isqrt(p)+1)) and D[-1]%p
    assert all(B.inv(i) for i in range(1,15))
    rs=[x for x in range(p) if B.ev(D,x)==0]
    assert rs==ROOTS[p] and set(rs)=={(1-r)%p for r in rs}
    assert not (0 in rs or 1 in rs)
    assert B.trim(D)==B.sc(B.hull(rs),D[-1])
    assert all((a-2*b)%p for a,b in permutations(rs+[1],2))
    beta={x:B.J(f,1) for x,f in B.cardinal(rs+[0,1]).items()}
    gp=[i*v for i,v in enumerate(G)][1:]
    rho={r:B.ev(gp,1-r)*beta[(1-r)%p]%p for r in rs}
    assert all(rho.values())
    return B,rs,rho


def geval(B,f,n,d,m=6):
 return sum(B.coeff(f,i)*pow(n,i,B.p)*pow(d,m-i,B.p) for i in range(len(f)))%B.p

def matrices(B,R,r):
 P=B.exact(D,[-r,1])
 P=B.sc([a*pow(r,i,B.p)%B.p for i,a in enumerate(P)],B.inv(429))
 def eval_m(L):
   p=B.p;J=L+1;K=3*L+5;M=4*L+5
   C=B.trim([-24*L**3,36*L**2*K,-12*L*K*M,5*J*K*M])
   Q=B.trim([0]+[B.coeff(C,i)*B.inv(i+2) for i in range(4)])
   cols=[P,Q,[0]+Q,C,[0]+C,[0,0]+C]
   mat=[[B.coeff(col,i) for col in cols] for i in range(6)]
   num,den=35-L,5*(L+5)
   a=(5-3*L)*B.inv(30)%p;k=-L*B.inv(30)%p
   Q1=B.add(B.sc(Q,a),B.sc(B.mul([0,-1,1],C),k))
   er=[a*geval(B,P,num,den)%p,geval(B,Q1,num,den),geval(B,[0]+Q1,num,den),0,0,0]
   minors=[B.det(mat)]+[B.det(mat[:i]+mat[i+1:]+[er]) for i in range(6)]
   return minors
 return eval_m,P

def fifthclean(B,r):
 P=B.exact(D,[-r,1])
 K=B.trim([-4*r**3*B.inv(35),6*r**2*B.inv(7),-12*r*B.inv(7),1])
 N=B.trim([sum(B.coeff(K,k)*pow(r,k+1-i,B.p)*B.inv(k+1-i) for k in range(i+1,4)) for i in range(3)])
 return B.coeff(B.rem(B.mul(P,N),K),2)


def norm(B,f,h):
  cols=[B.rem([0]*i+h,f) for i in range(len(f)-1)]
  return B.det([[B.coeff(c,i) for c in cols] for i in range(len(f)-1)])

def sixth_common(B,r):
  P=B.sc(B.exact(D,[-r,1]),B.inv(429))
  J,K,M,H,T=[1,1],[5,3],[5,4],[5,2],[5,1]
  A=[35,-1]
  den=B.sc(B.mul([0,1],T),5*r)
  E=[[360],B.sc(J,240*P[4]),B.sc(B.mul(J,M),36*P[3]),
      B.sc(B.product([J,K,M]),6*P[2]),B.sc(B.product([H,J,K,M]),P[1])]
  F=[[576],B.sc(J,360*P[4]),B.sc(B.mul(J,M),48*P[3]),
      B.sc(B.product([J,K,M]),6*P[2]),[],B.sc(B.product([T,H,J,K,M]),-P[0])]
  h=lambda fs,n:B.powersum(B.product([f]+[A]*i+[den]*(n-i)) for i,f in enumerate(fs))
  e,f=h(E,4),h(F,5)
  assert len(e)==9 and len(f)==11
  return e[-1],f[-1],B.result(e,f)


def gaussian(B,a):
    K=B.trim([-4*a**3*B.inv(35),6*a**2*B.inv(7),-12*a*B.inv(7),1])
    R=B.trim([sum(B.coeff(K,k)*pow(a,k+1-i,B.p)*B.inv(k+1-i)
                  for k in range(i+1,4)) for i in range(3)])
    return K,R

EXPECTED={202751:[155223,181144,126892,189941,96638],
          202987:[56164,147641,119667,165471,76246]}
D5=[1071875,183750,-617750,-212200,68475,29578]

def replay(p):
    B,S,_=setup(p); goods=[1]*5; pairs=0
    for r in S:
        mm,_=matrices(B,S,r)
        f=B.interp(list(range(15)),[mm(L)[0] for L in range(15)])
        assert len(f)==15 and B.ev(f,15)==mm(15)[0]
        fs=B.exact(f,B.product(([0]*6+[1],[5,3],[5,3],[5,4])))
        assert len(fs)==6
        v=norm(B,fs,D5)
        assert v
        goods[2]=goods[2]*v%p
        for a in S:
            if a==r:continue
            T,R=gaussian(B,a)
            P5=B.exact(D,[-r,1])
            P4=B.exact(P5,[-a,1])
            x=B.coeff(B.rem(B.mul(P4,R),T),2)
            y=B.coeff(B.rem(B.mul(P5,R),T),0)
            w=B.ev(T,r)
            L,J,K,M,T5=[0,1],[1,1],[5,3],[5,4],[5,1]
            num=B.sc([35,-1],r)
            den=B.sc(T5,5*a)
            c=[B.sc(B.product([L,L,L]),-24),B.sc(B.product([L,L,K]),36),
               B.sc(B.product([L,K,M]),-12),B.sc(B.product([J,K,M]),5)]
            h=B.powersum(B.product([f]+[num]*i+[den]*(3-i)) for i,f in enumerate(c))
            z=norm(B,D5,h)
            assert x and y and w and z
            goods[0]=goods[0]*x%p
            goods[1]=goods[1]*y%p
            goods[3]=goods[3]*w%p
            goods[4]=goods[4]*z%p
            pairs+=1
    assert pairs==30 and goods==EXPECTED[p]
    print(f'{p}: six single and thirty ordered double contacts; products {goods}')

if __name__=='__main__':
    for p in ROOTS:replay(p)
