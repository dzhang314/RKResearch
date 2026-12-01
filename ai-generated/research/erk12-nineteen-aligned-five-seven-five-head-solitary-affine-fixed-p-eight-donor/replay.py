#!/usr/bin/env python3
"""Exact ordered-root quotient replay for the eight-donor fixed affine quartic."""
from math import prod
Q=479
S=(64,163,240,317,416)

def inv(a):
    if a%Q==0: raise ZeroDivisionError(a)
    return pow(a%Q,-1,Q)

def diff(cs, t): return sum(c*t**j for j,c in enumerate(cs))%Q

def poly(xs):
    a=[1]
    for x in xs:
        z=[0]*(len(a)+1)
        for j,c in enumerate(a):
            z[j]=(z[j]-x*c)%Q;z[j+1]=(z[j+1]+c)%Q
        a=z
    return a

def quot(cs,t):
    v=[0]*(len(cs)-1);v[-1]=cs[-1]
    for i in range(len(v)-2,-1,-1): v[i]=(cs[i+1]+t*v[i+1])%Q
    assert (cs[0]+t*v[0])%Q==0
    return v

def gauss(M, q):
    L=[list(row)+[b] for row,b in zip(M,q)]
    d=1
    for i in range(len(L)):
        j=next((j for j in range(i,len(L)) if L[j][i]%Q),None)
        if j is None: return 0,None
        if j!=i: L[i],L[j]=L[j],L[i];d=-d
        p=L[i][i]%Q;d=d*p%Q
        L[i]=[x*inv(p)%Q for x in L[i]]
        for j in range(len(L)):
            if j!=i:
                p=L[j][i]
                L[j]=[(a-p*b)%Q for a,b in zip(L[j],L[i])]
    return d%Q,[row[-1] for row in L]

class Ring:
    def __init__(self,C): self.C=C;self.guards=[]
    def scalar(self,a): return El(self,(a%Q,0,0,0,0,0))
    def basis(self,i): return El(self,tuple(int(j==i) for j in range(6)))
    def mod(self,d):
        c0,c1,c2,_=self.C
        for j in range(max(y for x,y in d),1,-1):
            for i in range(max(x for x,y in d),-1,-1):
                c=d.get((i,j),0)%Q
                if not c: continue
                d[i,j]=0
                for k,l,s in ((i,j-1,-c2),(i+1,j-1,-1),
                              (i,j-2,-c1),(i+1,j-2,-c2),(i+2,j-2,-1)):
                    d[k,l]=(d.get((k,l),0)+c*s)%Q
        for i in range(max(x for x,y in d),2,-1):
            for j in range(2):
                c=d.get((i,j),0)%Q
                if not c: continue
                d[i,j]=0
                for k,s in ((i-1,-c2),(i-2,-c1),(i-3,-c0)):
                    d[k,j]=(d.get((k,j),0)+c*s)%Q
        return tuple(d.get((i,j),0)%Q for j in range(2) for i in range(3))
    def coerce(self,a):return a if isinstance(a,El) else self.scalar(a)
    def matrix(self,a):
        cols=[(a*self.basis(j)).v for j in range(6)]
        return list(zip(*cols))

class El:
    def __init__(self,R,v): self.R=R;self.v=v
    def __add__(self,a):
        b=self.R.coerce(a)
        return El(self.R,tuple((x+y)%Q for x,y in zip(self.v,b.v)))
    __radd__=__add__
    def __neg__(self):return El(self.R,tuple(-x%Q for x in self.v))
    def __sub__(self,a):return self+(-self.R.coerce(a))
    def __rsub__(self,a):return self.R.coerce(a)+(-self)
    def __mul__(self,a):
        b=self.R.coerce(a);D={}
        for j,u in enumerate(self.v):
            for k,v in enumerate(b.v):
                pos=(j%3+k%3,j//3+k//3)
                D[pos]=(D.get(pos,0)+u*v)%Q
        return El(self.R,self.R.mod(D))
    __rmul__=__mul__
    def __pow__(self,k):
        return prod(self for _ in range(k))
    def inverse(self):
        d,z=gauss(self.R.matrix(self),[1,0,0,0,0,0])
        assert d,(self.R.C,self.v)
        self.R.guards.append(d)
        b=El(self.R,tuple(z))
        assert (self*b).v==(1,0,0,0,0,0)
        return b
    def __truediv__(self,a):return self*self.R.coerce(a).inverse()
    def __rtruediv__(self,a):return self.inverse()*a
    def __repr__(self):return str(self.v)

def ev(cs,x):return sum(c*x**j for j,c in enumerate(cs))

def polyr(cs):
    a=[1]
    for x in cs:
        b=[0]*(len(a)+1)
        for j,c in enumerate(a):b[j]-=x*c;b[j+1]+=c
        a=b
    return a

def interp(ps,vs,x):
    return sum(v*prod((x-q)/(p-q) for j,q in enumerate(ps) if i!=j)
               for i,(p,v) in enumerate(zip(ps,vs)))

def pool(nodes, moments):
    out=[]
    for i,x in enumerate(nodes):
        others=[r for j,r in enumerate(nodes) if j!=i]
        poly=polyr(others); den=x*prod(x-r for r in others)
        out.append(sum(u*v for u,v in zip(poly,moments))/den)
    return out

def one(p):
    t=p*inv(2)%Q
    P=poly([x for x in S if x!=p])
    Q2=[p*p*inv(5)%Q,-p%Q,1]
    k=diff(P,t)*inv(t*diff(Q2,t))%Q
    B4=[(P[j]-(k*Q2[j-1] if 1<=j<=3 else 0))%Q for j in range(5)]
    C=quot(B4,t)
    R=Ring(C)
    x,y=R.basis(1),R.basis(3)
    assert ev(C,x).v==(0,0,0,0,0,0)
    assert (y*y+(x+C[2])*y+x*x+C[2]*x+C[1]).v==(0,0,0,0,0,0)
    z=-C[-2]-x-y
    assert ev(C,z).v==(0,0,0,0,0,0)
    t,p=R.scalar(t),R.scalar(p)
    M=lambda a: ev(P,a)/ev(P,t)
    # Coefficient compensations refer to raw-2 removed scalar primitives.
    q1=lambda a:-t*t/2
    q2=lambda a:-t**3/3
    q3=lambda a:t**3*(a-p)/4
    mcoef=-t**3/5
    q=lambda i,a:[q1,q2,q3][i-1](a)
    def mom(k,a):return a**(k+1)/(k+1)+M(a)*q(k,a)
    def mfrom(a,ns,weights):
        return p*(t-a)*M(a)+sum(w*(u-p)*M(u) for u,w in zip(ns,weights))
    n6=[t,p]; B6=pool(n6,[mom(j,x) for j in range(1,3)])
    m6=mfrom(x,n6,B6)
    n7=[t,p,x]; B7=pool(n7,[mom(j,y) for j in range(1,4)])
    m7=mfrom(y,n7,B7)
    q4x=(sum(w*u**4 for w,u in zip(B6,n6))-x**5/5-mcoef*m6)/M(x)
    q4z=interp([t,p,x],[-t**5/5,2*t**5/5,q4x],z)
    m5=-4*t*t*(M(p)+1)/3
    mp=M(z)*interp([t,p,x,y],[R.scalar(0),m5/M(p),m6/M(x),m7/M(y)],z)
    n8=[t,p,x,y]; B8=pool(n8,[mom(j,z) for j in range(1,4)]+[z**5/5+M(z)*q4z+mcoef*mp])
    actual=mfrom(z,n8,B8)
    delta=actual-mp
    det,_=gauss(R.matrix(delta),[1,0,0,0,0,0])
    disc=(C[2]**2*C[1]**2 - 4*C[1]**3 - 4*C[2]**3*C[0] -27*C[0]**2 +18*C[2]*C[1]*C[0])%Q
    return C,disc,len(R.guards),prod(R.guards)%Q,delta.v,det

def main():
    D=(-1,20,-120,300,-330,132)
    assert 132*60 % Q and len(set(S))==5
    assert all(diff(D,r)==0 for r in S)
    actual = [one(a) for a in S]
    expected = [
       ([157,434,453,1],200,80,308,(261,376,74,221,249,110),27),
       ([339,434,6,1],161,80,128,(11,393,246,30,235,36),238),
       ([58,215,252,1],41,80,40,(423,460,306,459,384,234),28),
       ([467,248,162,1],101,80,442,(209,52,473,216,220,0),112),
       ([341,374,425,1],49,80,216,(446,473,347,254,276,159),234),
    ]
    assert actual == expected
    inverses = [
       (233,394,205,447,2,260),
       (141,376,376,63,288,432),
       (212,337,139,277,413,422),
       (116,139,39,317,107,251),
       (441,458,85,18,198,299),
    ]
    for row,z in zip(actual,inverses):
        C,disc,n,guards,s,d = row
        assert disc and guards and d and n==80
        R=Ring(C)
        assert (El(R,s)*El(R,z)).v == (1,0,0,0,0,0)
    values=[r[-1] for r in actual]
    assert prod(values)%Q==162
    print("EXACT: 5 fixed quartic branches, all 6 ordered-root embeddings, residual determinants",
          values, "mod 479")


if __name__ == "__main__":
    main()
