#!/usr/bin/env python3
"""Independent exact modular replay for the deficient active-four eight-donor chart."""
from math import prod

PR=479
D=(-1,20,-120,300,-330,132)
def evalint(P,x):
    return sum(a*x**j for j,a in enumerate(P))%PR

def gauss(mat, v):
    n=len(v); a=[list(r)+[b] for r,b in zip(mat,v)]
    det=1
    for i in range(n):
        k=next((j for j in range(i,n) if a[j][i]),None)
        if k is None: return 0,None
        if k!=i: a[k],a[i]=a[i],a[k];det=-det
        g=a[i][i];det=det*g%PR
        c=pow(g,-1,PR)
        a[i]=[x*c%PR for x in a[i]]
        for j in range(n):
            if j==i or a[j][i]==0: continue
            g=a[j][i]
            a[j]=[(x-g*y)%PR for x,y in zip(a[j],a[i])]
    return det,[r[-1] for r in a]

class Alg:
    def __init__(self,n,table):
        self.n=n;self.table=table
        self.cache={};self.guards=[];self.parents=[]
    def vector(self,v):
        return El(self,tuple(u%PR for u in v))
    def scalar(self,c):
        return self.vector([c]+[0]*(self.n-1))
    def basis(self,i):
        return self.vector([int(j==i) for j in range(self.n)])
    def coerce(self,c):
        if not isinstance(c,El): return self.scalar(c)
        if c.R is self: return c
        for parent in self.parents:
            if c.R is parent:
                return self.vector(list(c.v)+[0]*(self.n-c.R.n))
        raise ValueError("incompatible coefficients")
    def mul(self,a,b):
        out=[0]*self.n
        for i,u in enumerate(a.v):
            if not u: continue
            for j,v in enumerate(b.v):
                if not v:continue
                for k,w in self.table[i][j]:
                    out[k]+=u*v*w
        return self.vector(out)
    def matrix(self,a):
        return list(zip(*[(a*self.basis(i)).v for i in range(self.n)]))

class El:
    def __init__(self,R,v):self.R=R;self.v=v
    def __add__(self,a):
        if isinstance(a,El) and a.R is not self.R and self.R in a.R.parents:
            return a+self
        b=self.R.coerce(a)
        return self.R.vector([x+y for x,y in zip(self.v,b.v)])
    __radd__=__add__
    def __neg__(self):return self.R.vector([-x for x in self.v])
    def __sub__(self,a):return self+(-a)
    def __rsub__(self,a):return a+(-self)
    def __mul__(self,a):
        if isinstance(a,El) and a.R is not self.R and self.R in a.R.parents:
            return a*self
        return self.R.mul(self,self.R.coerce(a))
    __rmul__=__mul__
    def inverse(self):
        if self.v in self.R.cache:
            d,r=self.R.cache[self.v]
        else:
            d,b=gauss(self.R.matrix(self),self.R.scalar(1).v)
            if not d: raise ValueError(("denominator",self.v,len(self.R.guards)))
            r=self.R.vector(b)
            assert (self*r).v==self.R.scalar(1).v
            self.R.cache[self.v]=(d,r)
        self.R.guards.append(d)
        return r
    def __truediv__(self,a):
        if isinstance(a,El) and a.R is not self.R and self.R in a.R.parents:
            return a.R.coerce(self)/a
        return self*self.R.coerce(a).inverse()
    def __rtruediv__(self,a):return self.inverse()*a
    def __pow__(self,k):return prod(self for _ in range(k))
    def __repr__(self):return str(self.v)

def extend(R, q):
    # q carries the ascending coefficients below the monic term.
    q=[R.coerce(x) for x in q]
    m=len(q);n=R.n;z,o=R.scalar(0),R.scalar(1)
    powers=[[o if j==i else z for j in range(m)] for i in range(m)]
    for k in range(m,2*m-1):
        v=powers[-1]
        powers.append([(v[j-1] if j else z)-v[-1]*q[j] for j in range(m)])
    tab=[]
    for i in range(m*n):
        row=[]
        for j in range(m*n):
            u=R.basis(i%n)*R.basis(j%n)
            vv=[x for g in powers[i//n+j//n] for x in (g*u).v]
            row.append([(k,w) for k,w in enumerate(vv) if w])
        tab.append(row)
    A=Alg(n*m,tab)
    A.parents=R.parents+[R]
    return A,A.basis(n)

def poly(xs):
    a=[1]
    for x in xs:
        z=[0]*(len(a)+1)
        for j,c in enumerate(a):
            z[j]-=x*c;z[j+1]+=c
        a=z
    return a

def ev(cs,x): return sum(c*x**j for j,c in enumerate(cs))

def quot(cs,t):
    v=[0]*(len(cs)-1);v[-1]=cs[-1]
    for i in range(len(v)-2,-1,-1):v[i]=cs[i+1]+t*v[i+1]
    assert (cs[0]+t*v[0]).v==t.R.scalar(0).v
    return v

def interp(ps,vs,x):
    return sum(v*prod((x-q)/(p-q) for j,q in enumerate(ps) if i!=j)
               for i,(p,v) in enumerate(zip(ps,vs)))

def pool(nodes,mom):
    out=[]
    for i,d in enumerate(nodes):
        others=[r for j,r in enumerate(nodes) if j!=i]
        numerator=sum(a*b for a,b in zip(poly(others),mom))
        denominator=d*prod(d-r for r in others)
        out.append(numerator/denominator)
    return out

def disc(C):
    a,b,c=C
    return c*c*b*b-4*b**3-4*c**3*a-27*a*a+18*c*b*a

def run(xi,S):
    P=poly([r for r in S if r!=xi])
    # P(p)+4P(p/2) has monic scale 4/5.
    first4=[(a*(1+4*pow(2**j,-1,PR))*pow(5,-1,PR)*4)%PR
              for j,a in enumerate(P[:4])]
    F=Alg(1,[[[(0,1)]]])
    P0,p=extend(F,first4)
    pg=gauss(P0.matrix(ev([j*a for j,a in enumerate(first4+[1]) if j],p)),P0.scalar(1).v)[0]
    assert pg
    t=p/2
    hj=[P0.scalar(xi**(j+3))/ (j+3) -p*(P0.scalar(xi**(j+2))/(j+2)) for j in range(4)]
    H=[hj[1]*hj[3]-hj[2]**2,
       hj[1]*hj[2]-hj[0]*hj[3],
       hj[0]*hj[2]-hj[1]**2]
    kap=ev(P,t)/(t*ev(H,t))
    B4=[P0.coerce(P[j])-(kap*H[j-1] if 1<=j<=3 else 0) for j in range(5)]
    C=quot(B4,t)
    di=disc(C[:3]); di.inverse()
    P1,x=extend(P0,C[:3])
    P2,y=extend(P1,[x*x+C[2]*x+C[1],x+C[2]])
    x=P2.coerce(x);z=P2.coerce(-C[2])-x-y;t=P2.coerce(t);p=P2.coerce(p)
    g=lambda a:ev(P,a)/ev(P,t)
    assert (g(p)+4).v == P2.scalar(0).v
    q1=lambda a:-t*t/2
    q2=lambda a:-t**3/3
    q3=lambda a:t**3*(a-p)/4
    mu=-t**3/5
    q=lambda i,a:[q1,q2,q3][i-1](a)
    def mom(k,a):return a**(k+1)/(k+1)+g(a)*q(k,a)
    def mm(a,ns,w):
        return p*(t-a)*g(a)+sum(wt*(u-p)*g(u) for u,wt in zip(ns,w))
    n6=[t,p];B6=pool(n6,[mom(j,x) for j in range(1,3)])
    m6=mm(x,n6,B6)
    n7=[t,p,x];B7=pool(n7,[mom(j,y) for j in range(1,4)])
    m7=mm(y,n7,B7)
    q4x=(sum(w*u**4 for w,u in zip(B6,n6))-x**5/5-mu*m6)/g(x)
    q4z=interp([t,p,x],[-t**5/5,2*t**5/5,q4x],z)
    fit=g(z)*interp([t,p,x,y],[P2.scalar(0),-t*t,m6/g(x),m7/g(y)],z)
    n8=[t,p,x,y];B8=pool(n8,[mom(j,z) for j in range(1,4)]+[z**5/5+g(z)*q4z+mu*fit])
    actual=mm(z,n8,B8)
    de=actual-fit
    det,iv=gauss(P2.matrix(de),P2.scalar(1).v)
    assert det and (de*P2.vector(iv)).v == P2.scalar(1).v
    return first4,pg,[a.v for a in C[:3]],len(P0.guards),prod(P0.guards)%PR,len(P2.guards),prod(P2.guards)%PR,de.v,det,iv

def main():
    S=[i for i in range(PR) if evalint(D,i)==0]
    assert S == [64,163,240,317,416] and 132*60 % PR
    rows=[run(xi,S) for xi in S]
    assert [r[1] for r in rows] == [84,381,448,135,83]
    assert [r[3] for r in rows] == [11]*5
    assert [r[4] for r in rows] == [331,231,154,34,262]
    assert [r[5] for r in rows] == [77]*5
    assert [r[6] for r in rows] == [219,27,126,221,421]
    assert [r[8] for r in rows] == [159,305,200,191,218]
    assert [prod(r[k] for r in rows) % PR for k in (1,4,6,8)] == [414,464,161,384]
    print("EXACT: 5 fixed roots, all monic quartic/cubic/ordered-pair branches; unit residuals",
          [r[8] for r in rows], "mod479")


if __name__ == "__main__":
    main()
