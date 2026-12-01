"""RRA regular fourth builder over a coefficient ring for parameter r.
Lists carry ascending powers of the separate clock x.
"""

def build(P,inv,lambda_coeffs):
    O,Z=P((1,)),P()
    r=P((0,1))
    def pol(a):
        a=list(a)
        while a and a[-1].is_zero():a.pop()
        return a
    def add(a,b,sign=1):
        return pol((a[j] if j<len(a) else Z)+sign*(b[j] if j<len(b) else Z)
                   for j in range(max(len(a),len(b))))
    def scale(a,b):return pol(c*b for c in a)
    def product(a,b):
        if not a or not b:return []
        out=[Z]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):out[i+j]=out[i+j]+c*d
        return pol(out)
    def exact(a,b):
        q,rem=divmod(a,b)
        assert rem.is_zero()
        return q
    def divexact(a,b):
        q=[Z]*max(0,len(a)-len(b)+1)
        while a and len(a)>=len(b):
            j=len(a)-len(b)
            c=exact(a[-1],b[-1]);q[j]=c
            a=add(a,[Z]*j+scale(b,c),-1)
        assert not a
        return pol(q)
    def integ(a):return [Z]+[v*inv(i+1) for i,v in enumerate(a)]
    H=r*r-4*r+1
    g0=-(r+1)
    G=r*g0
    F=5*(2-r)*(2*r-1)
    L=[r*(r+1),-6*(r-1)**2]
    Hl=add(scale(L,H),[F*G],-1)
    phi=[Z,Z,r*inv(2),-(1+r)*inv(3),O*inv(4)]
    p4=product(product([Z,O],[-r,O]),product([-O,O],[-G,H]))
    g=integ(p4)
    e0=scale(add(product(p4,integ(phi)),product(phi,g),-1),F)
    e1=add(add(scale(product(p4,add([Z,F],L,-1)),-1),scale(g,F)),product(phi,Hl))
    e2=scale(Hl,-1)
    c=tuple(lambda_coeffs)+(0,)*(5-len(lambda_coeffs))
    W=pol(c[j]*H**j*G**(4-j) for j in range(5))
    Wa=sum(W,Z)
    Wb=sum((c[j]*H**j*g0**(4-j) for j in range(5)),Z)
    assert sum((u*r**j for j,u in enumerate(W)),Z)==r**4*Wb
    U=scale(W,-(2*r-1)*(2-r)*inv(12))
    V=pol(exact(t,r-1) for t in add(scale([-r,O],(2-r)*Wa),scale([-O,O],r*(2*r-1)*Wb),-1))
    E=add(add(product(e0,product(V,V)),product(e1,product(U,V))),product(e2,product(U,U)))
    S=product(product([-r,O],[-r,O]),product([-O,O],[-O,O]))
    q=divexact(E,S)
    B=pol(exact(t,r*(r+1)*(r-2)*(2*r-1)) for t in q)
    assert len(B)<=7
    return B,U,V,Wa,Wb
