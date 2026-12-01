"""Exact fourth-off obstruction, including both singular scalar pivots."""
from sympy import QQ,Poly,resultant,symbols
from sympy.polys.fields import field

class Calculus:
    def __init__(self,z,o):
        self.Z,self.O=z,o
    def power(self,x,j):
        return x**j if j else self.O
    def dot(self,a,b):
        return sum((u*v for u,v in zip(a,b)),self.Z)
    def mul(self,a,b):
        v=[self.Z]*(len(a)+len(b)-1)
        for i,s in enumerate(a):
            for j,t in enumerate(b):v[i+j]+=s*t
        return v
    def ev(self,p,x):
        a=self.Z
        for b in reversed(p):a=a*x+b
        return a
    def poly(self,coords):
        v=[self.O]
        for b in coords:v=self.mul(v,[-b,self.O])
        return v
    def card(self,coords):
        W=[]
        for j,c in enumerate(coords):
            p=self.poly([a for i,a in enumerate(coords)if i!=j])
            v=self.ev(p,c)
            W.append([x/v for x in p])
        return W
    def J(self,p,x):
        return self.ev([self.Z]+[u/(i+1)for i,u in enumerate(p)],x)
    def interp(self,x,y,v):
        return sum((b*self.ev(l,v)for b,l in zip(y,self.card(x))),self.Z)
    def data(self,X,T):
        cs=self.card(X)
        return [self.J(u,X[-1])for u in cs],[self.dot(u,T)for u in cs]
    def row(self,X,T):
        W,R=self.data(X,T)
        piv=6-R[1]
        val=W[1]/piv
        return [w+val*r for w,r in zip(W,R)],val,piv
    def defj(self,A,X,j):
        return self.dot(A,[self.power(u,j)for u in X])-X[-1]**(j+1)/(j+1)
    def first_two(self,x,y):
        Z,O=self.Z,self.O
        X=[Z,O,x]
        A2,s2,p2=self.row(X,[])
        c=self.defj(A2,X,3)/s2
        X.append(y)
        A3,s3,p3=self.row(X,[Z,Z,Z,c])
        ts=[self.defj(A2,X[:3],4)/s2,self.defj(A3,X,4)/s3]
        ss=[Z,O/12,s2,s3]
        rs=[self.dot(A2,ss)/s2,self.dot(A3,ss)/s3]
        return X,[A2,A3],ss,c,ts,rs
    def prefix_unified(self,x,r):
        Z=self.Z;y=x*r;v=r*r-4*r+1
        z=-x*r*(r+1)/v
        X,As,S,c,t4,r0=self.first_two(x,y)
        X.append(z)
        s4=z**3*(2-r)*(5*r*r-14*r+5)/(36*(x-1)*(r+1)*v)
        W,R=self.data(X,[Z,Z,Z,c,self.interp([x,y],t4,z)])
        A4=[a+s4*b for a,b in zip(W,R)]
        assert A4[1]==6*s4
        S.append(s4);As.append(A4)
        assert self.dot(A4,S)==s4*self.interp([x,y],r0,z)
        t5=[self.defj(A,X[:i+3],5)/S[i+2]for i,A in enumerate(As)]
        r1=[self.dot(A,[s*u for s,u in zip(S,X)])/S[i+2]for i,A in enumerate(As)]
        return X,S,c,t4,t5,r0,r1

def third():
    K,x,y,z=field('x,y,z',QQ);O,Z=K.one,K.zero
    M=Calculus(Z,O)
    X,A,S,c,t4,r0=M.first_two(x,y)
    X.append(z)
    Az,sz,pz=M.row(X,[Z,Z,Z,c,M.interp([x,y],t4,z)])
    d=x*y*(x+y)+z*(4*x*x-13*x*y+4*y*y)
    n=10*x*y-5*x*z-5*y*z+3*z*z
    g=x*y*(x+y)+z*(x*x-4*x*y+y*y)
    assert c==3*(1-x)*(2-x)
    assert S[2]==x**3/(36*(x-1))
    assert S[3]==y**3*(2*x-y)/(36*(1-x)*(x-2*y))
    assert pz==-3*d/(5*(2*x-y)*(y-1)*(z-1))
    assert sz==-z**3*(2*x-y)*n/(36*(x-1)*d)
    assert M.dot(Az,S+[sz])-sz*M.interp([x,y],r0,z)== \
        z**3*(x-z)*(y-z)*g*g/(12*(x-1)*(x-2*y)*d*d)
    assert (M.data(X,[Z,Z,Z,c,M.interp([x,y],t4,z)])[0][1] ==
            -z**3*n/(60*(1-x)*(1-y)*(1-z)))
    r,t=symbols('r t')
    dt=r*(r+1)+t*(4-13*r+4*r*r)
    nt=10*r-5*(1+r)*t+3*t*t
    assert Poly(resultant(dt,nt,t),r)==Poly(18*r*(2*r-5)*(5*r-2)*(r*r-3*r+1),r)
    for rr,tt in ((QQ(2,5),QQ(1)),(QQ(5,2),QQ(5,2))):
        D=Poly(dt.subs(r,rr),t)
        assert D.degree()==1 and D.eval(tt)==0
    q=Poly(r*r-3*r+1,r)
    assert Poly(dt-r*(r+1-t),r).rem(q).is_zero
    V=r*r-4*r+1
    t0=-r*(r+1)/V
    for expr,truth in ((dt,-3*r*(r+1)*(r*r-3*r+1)/V),
                       (nt,3*r*(r*r-3*r+1)*(5*r*r-14*r+5)/V**2)):
        assert (expr.subs(t,t0)-truth).cancel()==0
    print("Third-off regular square factor and singular-resultant branches: only the golden quadratic is separated.")

def singular_third():
    K,x,r,s=field('x,r,s',QQ);Z,O=K.zero,K.one
    m=Calculus(Z,O);y=x*r;z=x*(1+r)
    X,As,S,c,t4,r0=m.first_two(x,y)
    X.append(z)
    W,R=m.data(X,[Z,Z,Z,c,m.interp([x,y],t4,z)])
    g=m.dot([v+s*w for v,w in zip(W,R)],S+[s])-s*m.interp([x,y],r0,z)
    s0=-x**3*(1+r)**2*(2-r)/(36*(x-1))
    lead=-3*r*(x-1)/(x*x*(3*r-2))
    r0=r.as_expr();q=Poly(r0*r0-3*r0+1,r0,domain=QQ)
    def van(f):
        n=f.as_expr().as_numer_denom()[0]
        assert Poly(n,r0).rem(q).is_zero
    van(W[1]);van(R[1]-6)
    van(g-lead*(s-s0)**2)
    v=r*r-4*r+1
    van(z**3*(2-r)*(5*r*r-14*r+5)/(36*(x-1)*(r+1)*v)-s0)
    assert q.gcd(Poly(r0*(r0+1)*(3*r0-2)*(r0*r0-4*r0+1),r0,domain=QQ)).degree()==0
    print("Golden singular third row: exact nonzero square coefficient and forced height, equal to the unified value.")

def coeffs(r):
    A=3*(r-1)**2*(r*r-4*r+1)*(5*r*r-14*r+5)
    B=2*r*(r-2)*(r+1)*(2*r-1)*(7*r*r-19*r+7)
    C=-10*(r-2)*(r-1)**2*(2*r-1)*(r*r-4*r+1)
    D=-r*(r+1)*(35*r**4-169*r**3+276*r*r-169*r+35)
    E=2*r*r*(r-2)*(r+1)**2*(2*r-1)
    return A,B,C,D,E

def DN(r,t):
    d=((10*r**6-94*r**5+314*r**4-460*r**3+314*r*r-94*r+10)*t*t+
       (21*r**6-102*r**5+93*r**4+93*r**3-102*r*r+21*r)*t+
       (4*r**6-2*r**5-12*r**4-2*r**3+4*r*r))
    n=2*(r*r-4*r+1)*t**3+(-3*r**3+12*r*r+12*r-3)*t*t-30*r*r*t+10*r*r*(r+1)
    return d,n

def fourth():
    K,x,r,w=field('x,r,w',QQ);o,z0=K.one,K.zero
    m=Calculus(z0,o)
    X,S,c,t4,t5,r0,r1=m.prefix_unified(x,r)
    _,_,_,y,z=X
    W,R=m.data(X+[w],[z0,z0,z0,c,m.interp([x,y],t4,w),m.interp([x,y,z],t5,w)])
    d=6-R[1]
    v=r*r-4*r+1
    D0,N0=DN(r,w/x)
    D=x*x*D0
    assert d==3*x*D/(5*(r-2)*(w-1)*(y-1)*(5*r*r-14*r+5)*(v+(r*r+r)*x))
    assert W[1]==w**3*x**3*N0/(60*(x-1)*(w-1)*(y-1)*(v+(r*r+r)*x))
    sw=W[1]/d
    A=[a+sw*b for a,b in zip(W,R)]
    S=S+[sw];X=X+[w]
    a,b,c0,c1,c2=coeffs(r)
    common=w**3*(x-w)*(y-w)*(v*w+(r*r+r)*x)**3
    g0=m.dot(A,S)-sw*m.interp([x,y],r0,w)
    g1=m.dot(A,[a*b for a,b in zip(X,S)])-sw*m.interp([x,y,z],r1,w)
    assert g0 == -common*(a*w+b*x)/(18*x*(2*r-1)*(x-1)*D*D)
    assert g1 == common*(c0*w*w+c1*w*x+c2*x*x)/(36*x*(2*r-1)*(x-1)*D*D)
    r,t=symbols('r t')
    a,b,c0,c1,c2=coeffs(r)
    h=-10*r*r*(r-2)**3*(r-1)**2*(r+1)**2*(2*r-1)**3*(r*r-4*r+1)**3
    assert Poly(resultant(a*t+b,c0*t*t+c1*t+c2,t),r)==Poly(h,r)
    print("Regular fourth row: both true marked equations have resultant supported only at excluded ratio guards.")
    D,N=DN(r,t)
    qg=r*r-3*r+1;q1=7*r*r-22*r+7;q2=r**3-4*r*r+6*r-7;q3=7*r**3-6*r*r+4*r-1
    h=-20*r**4*(r+1)**2*(r*r-4*r+1)**3*qg*q1*q1*q2*q3
    assert Poly(resultant(D,N,t),r)==Poly(h,r)
    L=Poly(N,t).prem(Poly(D,t));assert L.degree()==1
    for q,u in ((qg,-r*(r+1)/(r*r-4*r+1)),
                (q1,-r*(r+1)/(r*r-4*r+1)),(q2,r),(q3,t**0)):
        qp=Poly(q,r,domain=QQ)
        assert qp.gcd(Poly(L.LC(),r,domain=QQ)).degree()==0
        den=u.as_numer_denom()[1]
        assert qp.gcd(Poly(den,r,domain=QQ)).degree()==0
        expr=L.as_expr().subs(t,u).cancel().as_numer_denom()[0]
        assert Poly(expr,r,domain=QQ).rem(qp).is_zero
    print("Singular fourth row: exact live linear pseudo-remainder forces w=z,z,y,x in the four remaining ratio cases.")

if __name__=='__main__':
    third()
    singular_third()
    fourth()
