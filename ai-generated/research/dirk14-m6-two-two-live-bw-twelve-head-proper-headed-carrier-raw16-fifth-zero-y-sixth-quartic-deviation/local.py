from flint import nmod_poly,nmod
from math import prod
def pp(p,L):return nmod_poly([int(i) for i in L],p)
def val(A,x):return A(x)
def I(A):
    return pp(A.modulus(),[0]+[a/(j+1) for j,a in enumerate(A.coeffs())])
def reconstruct(p,x,w,direct=False):
    x=nmod(x,p);w=nmod(w,p)
    X=pp(p,[0,1]); O=pp(p,[1])
    def hull(ss):return prod((X-int(s) for s in ss),start=O)
    def ip(ss,vs):
        out=O*0
        for i,(s,b) in enumerate(zip(ss,vs)):
            if direct:
                r=hull(ss[:i]); out+=r*int((b-out(s))/r(s))
            else:
                r=hull(ss[:i]+ss[i+1:]); out+=r*int(b/r(s))
        return out
    q2=x*x-4*x+1; m=(x-2)*(2*x-1); d0=5*x*x-14*x+5
    y=-x*(x+1)/q2; mu=q2/(10*m); a0=-x*(x+1)/(5*m)-y; k=6*(x-1)**2/(5*m)
    slope=1-(1+w)*(k+mu/w)
    u=(y+(1+w)*a0)/slope; v=u+w*(u-y)
    p3=hull((0,1,x));p4=p3*(X-int(y));p6=p4*(X-int(u))*(X-int(v))
    L=I(p3); N=w*p4(u)-L(u); H=u-y-a0-k*v
    S=mu*v*p4(v)/H; Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
    ss=(nmod(1,p),y,u,v); Bs=(-L(1),-L(y),N,Bv)
    assert S-L(v)==Bv
    if direct:
        sy=hull((nmod(0,p),nmod(1,p),y))
        g0=w*p4(u)/sy(u);g1=S/sy(v)
        lin=(X-int(u))*int((g1-g0)/(v-u))+int(g0)
        f=sy*lin-L
    else:
        f=ip((nmod(0,p),)+ss,(nmod(0,p),)+Bs)
    assert f(0)==0 and all(f(s)==b for s,b in zip(ss,Bs))
    P=X*hull(ss); IP=I(P); I2P=I(IP)
    result=[]
    for q in (O,X,X*X):
        g=I(q*f); S=ip(ss,[-g(s)/b for s,b in zip(ss,Bs)])
        T,rem=divmod(g+f*S,P); assert not rem and T.degree()<=2
        result.append(T)
    return result
