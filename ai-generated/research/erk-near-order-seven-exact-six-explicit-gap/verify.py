#!/usr/bin/env python3
"""Outward-exact rational interval certificate of a concrete p7 exact6 residual gap."""
from fractions import Fraction as F
from math import ceil, floor, factorial

class I:
    __slots__ = ('lo','hi')
    def __init__(self, lo, hi=None):
        if hi is None and isinstance(lo, I):
            self.lo,self.hi=lo.lo,lo.hi
        else:
            self.lo,self.hi=F(lo),F(lo if hi is None else hi)
            assert self.lo<=self.hi
    def __add__(self,b):
        b=I(b); return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,b): return self+-I(b)
    def __rsub__(self,b): return I(b)+-self
    def __mul__(self,b):
        b=I(b); t=[x*y for x in [self.lo,self.hi] for y in [b.lo,b.hi]]
        return I(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=I(b)
        if b.lo<=0<=b.hi:
            raise ZeroDivisionError(b.show())
        return self*I(1/b.hi,1/b.lo)
    def __rtruediv__(self,b):return I(b)/self
    def __pow__(self,n):
        assert n>=0
        if n==0:return I(1)
        vals=[self.lo**n,self.hi**n]
        if n%2==0 and self.lo<=0<=self.hi: vals.append(F(0))
        return I(min(vals),max(vals))
    def show(self,d=9):
        """Decimal interval with provably outward rounded endpoints."""
        N=10**d
        def fmt(x):
            return ("-" if x<0 else "")+str(abs(x)//N)+"."+str(abs(x)%N).zfill(d)
        return "["+fmt(floor(self.lo*N))+", "+fmt(ceil(self.hi*N))+"]"

def radius(x):
    return max(abs(x.lo),abs(x.hi))
def enclosing_zero(nodes):
    return I(min(F(0),*(v.lo for v in nodes)),max(F(0),*(v.hi for v in nodes)))
def affine_remainder(nodes,h0,hprime,mom):
    """R=z(A+Bz); A+Bz Hermite-interpolates h=f/(zG) at two nodes.
    The derivative enclosure on the connecting interval bounds B (including
    the repeated-node case). Since A=h(z_i)-z_i B, A-h(0) is bounded by
    |z_i| times the width of that derivative enclosure.
    """
    eb=min(map(radius,nodes))*(hprime.hi-hprime.lo)
    aa=h0+I(-eb,eb)
    return aa*mom[0]+hprime*mom[1]
def beta(n,m):
    # Integral of t^n (t-1)^m, for nonnegative integers n,m.
    return F((-1)**m*factorial(n)*factorial(m),factorial(n+m+1))

def bound(delta, verbose=True):
    assert delta<=F(1,1000)
    # For chi in [1-delta,1+delta], R>0 and R<6 from the exact determinant.
    # Then |(R-2)(R-3)| <= 42 delta/(1-delta), so min distance <= 85 delta.
    # Use the slightly more conservative radius 100 delta.
    E=I(-delta,delta)
    chi=1+E
    def rwt(t):return (1+E)*t
    results=[]
    for branch in (2,3):
        width=100*delta
        for _ in range(2):
            width=7*(branch+width)*delta/((1-delta)*(1-width))
        r=I(F(branch)-width,F(branch)+width)
        # All exact formulas originate in the determinant and annihilator identities.
        s=r*r+2*r+6
        lam=F(2,3)+1/(3*(r+1))
        gam=1/(360*(r+1)*chi)
        k=chi*(1+6/r)/7
        u=s*(2*chi-rwt(2))/(14*(2*r-3))
        v=s*(3*chi-rwt(3))/(14*(2*r-3))
        w=1+I(-7*delta,7*delta)/(chi*(r-4))
        theta=I(-delta/240,delta/240)/(rwt(F(1,1008))-lam/720)
        x=1+2*theta*(lam-1)/(1+2*theta)
        B=(rwt(6)-14*(u+v)+42*u*v)/(k*(k-u)*(k-v))
        a=2-(6+r)*u
        # Isolate stage 4 by monic degree-six polynomial.
        dw,dx=w-1,x-1
        H=[I(0),u*v,-(u+v),I(1)]
        T=[I(0),dw*dx,-(dw+dx),I(1)]
        b4=(sum((H[j]*T[m]*beta(j,m) for j in (1,2,3) for m in (1,2,3)),I(0))+E/7)/(k*(k-u)*(k-v)*(k-w)*(k-x)*(k-1))
        q4=((6+r)*k*k-2*k-14*r/B)/a
        ell4=gam*B+b4*(1-k)*(k-lam)
        # Exact b^T diag(q)[c²(c-k)]/u=0. Its head and tail cluster
        # remainders have simple factored rational expressions.
        headmom=[sum((T[m]*(beta(j+1,m)-k*beta(j,m))for m in (1,2,3)),I(0))+(E/7 if j==2 else I(0)) for j in (1,2)]
        # h_head(t)=t²((6+R)t-2)/(a*(t-w)*(t-x)*(t-1)).
        z=enclosing_zero([u,v]); L=(6+r)*z-2
        D=(z-w)*(z-x)*(z-1)
        n=z*z*L
        nd=2*z*L+z*z*(6+r)
        ld=1/(z-w)+1/(z-x)+1/(z-1)
        hp=(nd-n*ld)/(a*D)
        hhead=affine_remainder([u,v],I(0),hp,headmom)

        tailmom=[sum((H[m]*(beta(m+1,j)-k*beta(m,j))for m in (1,2,3)),I(0))+(E/7 if j==2 else I(0)) for j in (1,2)]
        # h_tail(z)= -t(t-lambda)/[(t-u)(t-v)], t=1+z.
        t=1+enclosing_zero([dw,dx])
        Dt=(t-u)*(t-v)
        h0=-(1-lam)/((1-u)*(1-v))
        hp=((u+v-lam)*t*t+u*v*(lam-2*t))/(Dt*Dt)
        htail=affine_remainder([dw,dx],h0,hp,tailmom)
        # Multiply exact hhead+(sigma/u) htail=0 by ell4 and use
        # (sigma/u)ell4=b4(q4/u); no division by ell4.
        total=ell4*hhead+b4*q4*htail
        if verbose:
            print("R~",branch,"u",u.show(),"v",v.show(),"k",k.show(),"w",w.show(),"x",x.show())
            print("  head",hhead.show(),"tail",htail.show(),"ell4",ell4.show(),"b4*q4/u",(b4*q4).show(),"sum",total.show())
        results.append(total.lo)
    return min(results)

if __name__=='__main__':
    import sys
    delta=F(sys.argv[1]) if len(sys.argv)>1 else F(1,1000)
    lower=bound(delta)
    assert lower>0
    print("Exact rational interval certificate: delta <=",delta,"is impossible.")
