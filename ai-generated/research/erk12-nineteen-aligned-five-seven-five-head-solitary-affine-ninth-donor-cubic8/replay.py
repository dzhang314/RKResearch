import json,sys
from flint import fmpz_mod_poly_ctx
E=479
F=fmpz_mod_poly_ctx(E)

def run(xi):
    # P monic X quartic, represented first as a polynomial of p.
    D=F([-1,20,-120,300,-330,132])/132
    P=D//F([-xi,1])
    assert P*F([-xi,1])==D
    g=(P*2+F.gen()*P.derivative())/6
    assert g.degree()==4 and g.leading_coefficient()==1
    def R(a):return F(a)%g
    zero,one,p=R(0),R(1),R(F.gen())
    t=p/2
    U=R(t**3)
    Pp=R(P)
    def inv(a):
        d,b,c=a.xgcd(g)
        assert d==1 and R(a*b)==one
        return R(b)
    ti,ui,pi,ppi=inv(t),inv(U),inv(p),inv(Pp)
    def ev(a,s):
        ans=zero
        for c in a[::-1]:
            ans=R(ans*s+c)
        return ans
    PX=[R(int(a)) for a in P.coeffs()]
    Pt=ev(PX,t)
    guard=inv(Pt)
    def j(a,k=0):return R(sum((xi**(i+k+1)%E)*c/(i+k+1) for i,c in enumerate(a)))
    def mul(a,b):
        out=[zero]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                out[i+j]=R(out[i+j]+c*d)
        return out
    def res(a,b,sign=1):
        out=[zero]*max(len(a),len(b))
        for i,c in enumerate(a):out[i]+=c
        for i,d in enumerate(b):out[i]+=sign*d
        return [R(a) for a in out]
    def quo(a,s):
        out=[zero]*(len(a)-1);out[-1]=a[-1]
        for i in range(len(out)-2,-1,-1):out[i]=R(out[i+1]*s+a[i+1])
        assert not R(out[0]*s+a[0])
        return out
    Fshape=[zero,zero,R(p*ui),R(-ui)]
    Bstar=res(PX,[R(c*Pt) for c in Fshape],-1)
    # V=(t^3/(3Pp)) Bstar, and (p-X)M=(p-X)M0 + t²(X-3t)/3 + V.
    V=[R(c*U*ppi/3) for c in Bstar]
    M0=[R(8*t*t/3),-2*t]
    Mn=res(mul([p,-one],M0),res([-U,R(t*t/3)],V))
    M=[-a for a in quo(Mn,p)]
    M3=M[-1]
    assert M3==R(-U*ppi/3)
    # Monic quadratic remaining after the p double root in the next actual read.
    base=[R(4*U*a) for a in PX]
    we=quo(quo(res(base,[zero,R(-20*t*t*Pp),R(15*t*Pp),R(-3*Pp)]),p),p)
    we=[R(a*ui/4) for a in we]
    assert we[-1]==one
    K=j(mul([zero,-p,one],PX))
    ccor=R(j(mul([-p,one],PX))*M[0]*pi + R(4*t*t*pi/3)*j(PX,1))
    def m_gate(w):
        B7=mul([zero,-p,one],mul([-w,one],Bstar))
        h=res(mul(PX,M),[R(c*M3) for c in B7],-1)
        assert not h[-1]
        return R(j(h)-h[6]*K+ccor)
    r0=m_gate(zero)
    r1=R(m_gate(one)-r0)
    norm=R(r0*r0-we[1]*r0*r1+we[0]*r1*r1)
    g0,a0,b0=norm.xgcd(g)
    assert g0==1 and R(norm*a0)==one
    dV=F([int(x) for x in g.coeffs()])
    nr=F([int(x) for x in norm.coeffs()])
    def coeffs(a,n):
        assert a.degree()<n
        return [int(a[i]) for i in range(n)]
    determinant=int(norm.resultant(g))
    assert determinant!=0
    print(f'ξ={xi}: rank-eight determinant {determinant}',file=sys.stderr)
    return [xi,coeffs(g,5),
            [[coeffs(a,4),coeffs(b,4)] for a,b in
             [(p,pi),(t,ti),(U,ui),(Pp,ppi),(Pt,guard),(norm,a0)]]]

if __name__=='__main__':
    data=[run(xi) for xi in [64,163,240,317,416]]
    if '--json' in sys.argv:
        print(json.dumps(data,separators=(',',':')))
