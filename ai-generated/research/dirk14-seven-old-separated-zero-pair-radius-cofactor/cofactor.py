"""The two true Vandermonde h contacts, over exact fields or real balls."""
from functools import reduce

class PolyOps:
    def __init__(self,Z,O,nonzero):
        self.Z=Z;self.O=O;self.n=nonzero
    def val(self,p,x):
        return reduce(lambda y,c:y*x+c,reversed(p),self.Z)
    def mul(self,a,b):
        c=[self.Z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        return c
    def scale(self,p,x):
        return [x*y for y in p]
    def add(self,a,b):
        n=max(len(a),len(b))
        return [(a[i]if i<len(a)else self.Z)+(b[i]if i<len(b)else self.Z)for i in range(n)]
    def pro(self,a):
        return reduce(self.mul,a,[self.O])
    def syn(self,p,w):
        return [self.val(p[i+1:],w)for i in range(len(p)-1)]
    def mom(self,p):
        return sum((x/(i+1)for i,x in enumerate(p)if i%2==0),self.Z)
    def rem(self,p,q):
        assert q[-1]==self.O
        t=p[:] if len(p)>=len(q)-1 else p+[self.Z]*(len(q)-1-len(p))
        for i in range(len(t)-len(q),-1,-1):
            α=t[i+len(q)-1]
            for j in range(len(q)-1):t[i+j]-=α*q[j]
        return t[:len(q)-1]
    def vint(self,p):
        Q=[u/(2*(i+1))for i,u in enumerate(p)]
        return [sum(Q,self.Z),*[-u for u in Q]]
    def check(self,x):
        if not self.n(x):raise ZeroDivisionError
        return x


def calculation(a,delta,u,Z,O,sqrt,nz):
    k=PolyOps(Z,O,nz)
    b=9*O/121;c=O/9
    p=k.pro([[Z,O],*[[ -y,Z,O]for y in [b,c,delta]]])
    horn=k.pro([[ -O,Z,O],[-a,Z,O],p])
    kap=[k.mom(horn[i+1:]) if i%2==0 else Z for i in range(11)]
    # More directly, coefficient of U^i in the integrated divided difference
    # is I(sum_j horn[i+1+j] V^j). Parity gives an even polynomial.
    assert all(k.mom(horn[i+1:])==Z for i in range(1,11,2))
    Y=(b,c,delta)
    kapY=kap[::2]
    q=k.pro([[-O,Z,O],[-u,O],[-a,Z,O]])
    qs=(k.vint(q),k.vint([Z]+q))
    # Coefficients of the integrated divided difference of the tail hull.
    psi=[[k.mom(k.mul(Q,p[i+1:]))for i in range(7)]for Q in qs]
    cen=k.check(-u*kapY[0]*p[1])
    den=[k.check((w-u*u)*k.val(kapY,w)*2*w*
         reduce(lambda a,b:a*b,(w-y for j,y in enumerate(Y)if j!=i),O))
         for i,w in enumerate(Y)]
    def compat(basis):
        out=[]
        for f in psi:
            w=k.mul(basis,f)
            ev,od=w[::2],w[1::2]
            out.append(w[0]/cen+sum((2*(u*k.val(ev,y)+y*k.val(od,y))/z
                                     for y,z in zip(Y,den)),Z))
        return out

    r=sqrt(delta)
    x=(O+u)/2;y=(O-r)/2;z=(O+r)/2
    kr=k.val(kapY,delta)
    hy=x*x*y*y*kr/2
    hz=x*x*z*z*(3*y-z)*(z-x)*kr/(6*k.check(x-y)*k.check(y/3-z))
    alpha=(hy+hz)/2;beta=(hz-hy)/(2*k.check(r))
    A0=compat([alpha,beta])
    A2=compat([-delta,Z,O])
    A3=compat([Z,-delta,Z,O])
    det=lambda a,b:a[0]*b[1]-a[1]*b[0]
    return {
        'k':k,'p':p,'kap':kap,'q':q,'psi':psi,'qs':qs,'r':r,
        'ycontact':hy,'zcontact':hz,'compat':compat,
        'numerator':det(A0,A2),'denominator':det(A2,A3),
    }
