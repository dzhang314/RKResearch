"""Reconstruct the original coefficient-ring polynomials and paid diagonal filter."""
from flint import nmod_poly,nmod
from math import prod

def pp(p, cs):
    return nmod_poly([int(t) for t in cs], p)

def primitives(p, a, w, direct=False):
    x, w = nmod(a,p), nmod(w,p)
    zero=nmod(0,p)
    X,O=pp(p,[0,1]),pp(p,[1])
    def i(g):return pp(p,[0]+[v/(j+1) for j,v in enumerate(g.coeffs())])
    def hull(ss):return prod((X-int(s) for s in ss),start=O)
    def interp(ss,vs):
        h=O*0
        for j,(s,b) in enumerate(zip(ss,vs)):
            if direct:
                r=hull(ss[:j])
                h+=r*int((b-h(s))/r(s))
            else:
                r=hull(ss[:j]+ss[j+1:])
                h+=r*int(b/r(s))
        return h
    def quo(s,t):
        q,r=divmod(s,t)
        assert not r
        return q
    q2=x*x-4*x+1; m=(x-2)*(2*x-1); d0=5*x*x-14*x+5
    assert x*(x-1)*(x+1)*w*(w+1)*q2*m*d0
    y=-x*(x+1)/q2; mu=q2/(10*m); a0=-x*(x+1)/(5*m)-y; k=6*(x-1)**2/(5*m)
    slope=1-(1+w)*(k+mu/w)
    u=(y+(1+w)*a0)/slope; v=u+w*(u-y)
    s=(nmod(1,p),y,u,v)
    assert len(set(map(int,(zero,x)+s)))==6
    P=hull((zero,)+s); p3=hull((zero,s[0],x)); p4=p3*(X-int(y)); p6=P*(X-int(x))
    L=i(p3); N=w*p4(u)-L(u); H=u-y-a0-k*v
    S=mu*v*p4(v)/H
    Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
    assert S-L(v)==Bv
    B=(-L(1),-L(y),N,Bv)
    assert all(B)
    if direct:
        r=interp((u,v),(w*(u-x),mu*v*(v-x)/H))
        f=-L+hull((zero,s[0],y))*r
    else:
        f=interp((zero,)+s,(zero,)+B)
    assert all(f(a)==b for a,b in zip((zero,)+s,(zero,)+B))
    IP,A=i(P),i(i(P))
    IF,J,K=i(f),i(i(f)),i(i(i(f)))
    psi0,psi1,psi2=[interp(s,[-i(q*f)(a)/b for a,b in zip(s,B)]) for q in (O,X,X**2)]
    W=psi1-X*psi0
    V=-(psi2-2*X*psi1+X**2*psi0)*int(nmod(1,p)/2)
    tau=interp(s,[IP(a)/b for a,b in zip(s,B)])
    if direct:
        R=interp(s,[A(a)/b for a,b in zip(s,B)])+hull(s)*int(tau[3])
    else:
        R=interp(s,[-i(p6)(a)/b for a,b in zip(s,B)])+(X-int(x))*tau
    C1=quo(A*W-J*R,X**2*P)
    C2=quo(A*V-K*R,X**2*P)
    C3=quo(J*V-K*W,X**2*P)
    D=quo(f*R-A,P)
    M=quo(IF*R+A*psi0,X*P)
    N0=quo(IP*R-A*tau,X*P)
    assert 2*M[0]==D[0] and 2*N0[0]==R[0]
    C0=quo(M*R-N0*D,X)
    assert D.degree()<=3 and M.degree()<=4 and N0.degree()<=4 and C0.degree()<=7
    return C1,C2,C3,C0
