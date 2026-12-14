"""Reusable exact odd-linear-coefficient chart kernel (SymPy ring arithmetic)."""
if not __debug__:
    raise RuntimeError("Run without Python optimization")

from sympy.polys.rings import ring
from sympy import GF
from functools import cache


def check_chart(p,star,first_clock,clock_scale,trace):
    """One opening for P=r(Y)-KY Z-QZ², with Y=first_clock+clock_scale*X.

    The caller supplies the scalar trace r (coefficients in ascending powers)
    and affine clock parameters over F_p. Checks cover the whole gap/fourth
    quotient, not just its F_p-rational roots.
    """
    assert p>10 and all(p % j for j in range(2,p))
    F=GF(p);R,X,Z,V,u=ring("X,Z,V,u",F);U,vv=ring("u",F)
    def rat(n,d=1):return F(n)/F(d)
    Gamma,s=F(first_clock),F(clock_scale)
    assert Gamma and s and (s-2*Gamma)
    assert len(trace)==5 and F(trace[-1])==1
    def r(y):
        ans=F.zero
        for c in reversed(trace):
            ans=ans*y+F(c)
        return ans
    hu=1+2*vv-vv*vv
    du=vv**3-4*vv*vv-vv+2
    lu=4*vv**3-12*vv*vv+3*vv+2
    g2=Gamma+s*vv;g3=Gamma+s*(2-vv if star else 2*vv)
    n=r(g2)-hu*hu*r(Gamma)
    den=g2-Gamma*hu
    exc=(2*Gamma-s)/Gamma
    assert n.evaluate(vv,exc)
    if star:
        G=(den*(r(g3)-r(Gamma)*hu*hu)-n*(g3-Gamma*hu)).exquo(vv*(vv-1)*(vv-2))
    else:
        G=(den*(r(g3)*du*du-r(Gamma)*hu*hu*lu*lu)-n*lu*(g3*du-Gamma*hu*lu)).exquo(vv**3)
    assert G.degree()==(2 if star else 8)
    def push(w):return R.from_dict({(0,0,0,i):a for (i,),a in w.items()})
    def pull(w):
        assert not w or all(a==0 for a in w.degrees()[:3]),('wrong type',w)
        return U.from_dict({(i,):a for (_,_,_,i),a in w.items()})
    Umod=push(G*rat(1,G.LC))
    def Ui(f):
        aa,bb,g=pull(f).gcdex(G)
        assert g==1,('u nonunit',f,g)
        return push(aa)
    def coeff(poly,size,j=0):
        return [R.from_dict({idx[:j]+(0,)+idx[j+1:]:v for idx,v in poly.items() if idx[j]==i}) for i in range(size)]
    def det(mat,reduce):
        n=len(mat)
        @cache
        def at(mask):
            if mask==0:return R.one
            row=n-mask.bit_count()
            return reduce(sum(((-1)**pos*mat[row][i]*at(mask^(1<<i)) for pos,i in enumerate([i for i in range(n) if mask>>i&1]) if mat[row][i]),R.zero))
        return at((1<<n)-1)

    h=1+2*u-u*u;d=u**3-4*u*u-u+2;X3=2-u if star else 2*u
    KA=((r(Gamma+s*u)-h*h*r(Gamma))*Ui((Gamma+s*u)*h-Gamma*h*h))%Umod
    QA=(r(Gamma)-Gamma*KA)%Umod
    Qi=Ui(QA)
    z3=h if star else h*(4*u**3-12*u*u+3*u+2)*Ui(d)
    for v in [u,X3,u-X3,h,z3]:Ui(v%Umod)
    A0,B0=(R(2),R(-1)) if star else (2*(u-2)*(u*u+u-1)*Ui(d),-(u-2)*(u-1)**2*Ui(d))
    f0=1+A0*X+B0*X*X
    j=X+A0*rat(1,2)*(X*X-1-2*X)+B0*rat(1,3)*(X**3+1-3*X*X)
    eta=X*Ui(h%Umod)-A0*rat(1,2)-B0*rat(1,3)*(X-1+X*Ui(h%Umod))
    for a in [R.zero,u,X3]:Ui(eta.compose(X,a)%Umod)
    Y=Gamma+s*X
    J=(r(Y)*eta*eta-KA*Y*j*eta-QA*j*j)%Umod
    P3=X*(X-u)*(X-X3)
    C,e=J.div([P3])
    assert not e%Umod
    C=C[0]%Umod
    assert C.degree()==3
    C=(C*Ui(coeff(C,4)[3]))%Umod
    Vmod=C.compose(X,V)
    M=[Vmod,Umod]
    red=lambda f:R(f).rem(M)
    # Invert an element modulo the fourth-clock cubic over the gap quotient.
    def vi(f):
        m=[coeff(red(f*V**i),3,2) for i in range(3)]
        jj=det(m,red); ji=Ui(jj)
        c=[R.one,R.zero,R.zero]
        zz=[det(m[:i]+[c]+m[i+1:],red) for i in range(3)]
        val=red(sum(w*V**i for i,w in enumerate(zz))*ji)
        assert red(f*val)==1
        return val
    z4=red(j.compose(X,V)*vi(red(eta.compose(X,V))))
    df4=red(z4-f0.compose(X,V))
    E=[(R.zero,R.one),(u,red(h)),(X3,red(z3)),(V,z4)]
    Zi=[vi(w) for x,w in E]
    def val(f,x,z):
        return red(f.compose([(X,R(x)),(Z,R(z))]))
    # Through the first four pairs: interpolate on 1,X,X^2,Z.
    def interp(profile):
        close=R.zero
        for i,(x,z) in enumerate(E[:3]):
            a,b=[x for j,(x,z) in enumerate(E[:3]) if j!=i]
            close+=val(profile,x,z)*Ui(red((x-a)*(x-b)))*(X-a)*(X-b)
        diff=red((val(profile,V,z4)-close.compose(X,V))*vi(df4))
        return red(close),diff
    Pz=Z*Z+KA*Y*Qi*Z-r(Y)*Qi
    # Apply the same two genuine grade-four identities in both openings.
    Qt=[]
    for H,Phi in [(X*Z,R.zero),(X**3,rat(1,4)*(X**4-1))]:
        q0,q1=interp(H)
        k0,k1,k2=coeff(q0,3)
        delta=Z-(1+2*X-X*X)
        NH=k0*X+k1*rat(1,2)*delta+k2*rat(1,3)*((X-1)*delta+X*(Z*Ui(h%Umod)-1))+q1*(eta*Z-j)
        p4=red(H+NH-Phi)
        vals=[red(val(p4,x,z)*inv) for (x,z),inv in zip(E,Zi)]
        Q0=R.zero
        for i,(x,z) in enumerate(E[:3]):
            a,b=[x for j,(x,z) in enumerate(E[:3]) if j!=i]
            Q0+=vals[i]*Ui(red((x-a)*(x-b)))*(X-a)*(X-b)
        Q1=red((vals[3]-Q0.compose(X,V))*vi(df4))
        P5=red(p4-Z*(Q0+Q1*(Z-f0)))
        assert all(not val(P5,x,z) for x,z in E)
        Qt.append(P5)
    # Test the alternate defect at each already used abscissa.
    for x,z in E:
        other=red(-KA*(Gamma+s*x)*Qi-z)
        vi(val(Qt[0],x,other))
    C=[]
    # Remove the four known clocks from both degree-eight norms.
    PP=red(P3*(X-V))
    for H in Qt:
        assert H.degree(1)<=2
        H=red(H-coeff(H,3,1)[2]*Pz)
        a,b=coeff(H,2,1)
        NN=red(a*a-KA*Y*Qi*a*b-r(Y)*Qi*b*b)
        Q5,rem=NN.div([PP])
        assert not red(rem)
        f=red(Q5[0])
        assert f.degree(0)<=4
        C.append(f)
    mat=[]
    for H in C:
        for i in range(4):
            mat.append([R.zero]*i+coeff(H,5)+[R.zero]*(3-i))
    res=det(mat,red)
    vi(res)
    return G.degree()
