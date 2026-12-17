"""Exact pole and actual early raw VAA tests for the living-origin distinct shadow residual.

Requires SymPy. Run without arguments.
"""

from sympy.polys.agca.extensions import FiniteExtension

import sympy as S
from sympy.polys.rings import ring
zz=S.symbols('z')
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

def projection(K,z):
    A,l=ring('l',K)
    W,x=ring('x',A)
    W0,x0=ring('x0',K)
    h=K(1)/K(2)
    B=x0*x0*(x0-1)**2;q=5*x0*x0-5*x0+1
    p1=B*(x0-h);p2=x0*p1
    F=z*x0*D(z*x0)
    J=lambda f:W0.from_dict({(i+1,):c/(i+1) for (i,),c in f.items()})
    def lift(v):return W.from_dict({i:A(w) for i,w in v.items()})
    def at_l(v):return A.from_dict(dict(v.items()))
    F4=F.exquo(x0*(x0-1))
    jf=J(F);j1=J(p1);j2=J(p2)
    n=(j2-jf*(j2(1)/jf(1))).exquo(B)
    rat=(6*n+24*n(h)*x0*(x0-1)).exquo(x0-h)
    f=rat.get((0,),K.zero)/(rat.get((2,),K.zero)+rat.get((1,),K.zero))
    assert f and f+1
    fr=F.rem(q);fb=fr(h);bb=fr.get((1,),K.zero)
    bk=at_l(B); kl=6*at_l(F4)
    T=(x-1)*(-25*bk*bb+(-kl*2/3-500*bk*fb)*(x-A(h)))
    H=kl*lift(j1)-bk*lift(F)
    w=x0*x0*(x0-1)*(x0-h)
    ph=(H-lift(w)*T).exquo(x*(x-1)*lift(q))
    assert ph.degree()==2
    I0,_,g=w.gcdex(q);assert g==W0.one
    def prem(v,h,N):
       d=h.LC; q=W.zero
       for j in range(N,h.degree()-1,-1):
          u=v.get((j,),A.zero)*x**(j-h.degree())
          q=d*q+u;v=d*v-u*h
       return q,v
    d=ph.LC
    wrem=prem(lift(w),ph,4)[1]
    w1,w0=wrem.get((1,),A.zero),wrem.get((0,),A.zero)
    _,b,f0=[ph.get((i,),A.zero) for i in (2,1,0)]
    DD=d*w0*w0-b*w0*w1+f0*w1*w1
    tm=d*d*DD
    adj=d*w0-b*w1-d*w1*x
    # True cubic multiplied by m=d^2 Delta (fixed-degree pseudo-remainders).
    def Ubar(SJ):
       U0=-(SJ*lift(I0)).rem(lift(q))
       SQ=(SJ+lift(w)*U0).exquo(lift(q))
       R0=prem(SQ,ph,5)[1]
       return tm*U0-lift(q)*prem(adj*R0,ph,2)[1]
    r=S.symbols('r')
    js=[W0.from_dict({i:K.convert(v)*z**i[0] for i,v in S.Poly(S.jacobi(j,1,1,2*r-1),r).terms()})
        for j in (6,5,4)]
    Jj=[lift(j) for j in js]
    Us=[Ubar(x*j) for j in Jj]
    X0=A(f)*(1-l);X1=l+f
    hom=lambda v,num,den,N:sum((w*num**i*den**(N-i) for (i,),w in v.items()),A.zero)
    EE=[sum((v*l**i for (i,),v in J.items()),A.zero) for J in Jj]
    GG=[hom(tm*T*x*J+H*U,X0,X1,9) for J,U in zip(Jj,Us)]
    v6=EE[1]*GG[2]-EE[2]*GG[1]
    v5=EE[2]*GG[0]-EE[0]*GG[2]
    v4=EE[0]*GG[1]-EE[1]*GG[0]
    hull=v6*Jj[0]+v5*Jj[1]+v4*Jj[2]
    Usum=v6*Us[0]+v5*Us[1]+v4*Us[2]
    # No division by the ordinary leading cofactor.
    Hout=hull.exquo(x-l)
    L=hom(T.exquo(x-1),X0,X1,1)
    Z=L*(tm*x*hull+lift(w)*Usum)+X0*lift(q)*ph*Usum
    E,r0=prem(Z,X1*x-X0,7);assert not r0
    Ao,r0=prem(E,lift(q)*ph,6);assert not r0

    edge=l*(l-1)
    Dbo=d**5*edge**6*(l-A(h))*kl*(l*X1-X0)*hom(ph,X0,X1,2)*hom(lift(q),X0,X1,2)
    Dao=(Dbo*X1**7*d**5*DD).exquo(edge)
    def cancel(F,s):
       return W.from_dict({i:c0.exquo(s) for i,c0 in F.items()})
    Bo,AP=cancel(Hout,Dbo),cancel(Ao,Dao)
    # At every simple kl root, AP still quadratic and divides Bo.
    # The padded Sylvester matrix has nullity >=2 there.
    assert AP.LC.gcd(kl).degree()==0
    rb=prem(Bo,AP,5)[1]
    assert all(not v.rem(kl) for v in rb.values())
    assert kl.gcd(kl.diff(l)).degree()==0
    assert Bo.degree()==5 and AP.degree()==2 and kl.degree()==4
    assert (Dbo.degree(),Dao.degree())==(47,100)
    bounds=tuple(max(v.degree() for v in P.values()) for P in (Bo,AP))
    assert bounds==(7,10)
    print('exact guarded content and degree lift','midpoint' if K==S.QQ else 'quartic',47,100,*bounds,64-2*kl.degree(),flush=True)
    return Bo,AP,kl,f

def finite(K,data,p,z):
    K0=S.GF(p)
    inv=lambda n:pow(int(n)%p,-1,p)
    def rat(v):
        return K0(int(v.numerator)*inv(v.denominator))
    def cv(v):
        if K==S.QQ:
            return rat(v)
        h=K0.zero
        for u in v.to_list():
            h=h*K0(z)+rat(u)
        return h
    A,l=ring('l',K0); W,x=ring('x',A)
    def reduce_l(q):
        return A.from_dict({i:cv(v) for i,v in q.items()})
    def reduce_x(q):
        return W.from_dict({i:reduce_l(v) for i,v in q.items()})
    Bo,Ap,g,f=data
    Bo,Ap,g,f=reduce_x(Bo),reduce_x(Ap),reduce_l(g),cv(f)
    assert g.degree()==4 and Bo.degree()==5 and Ap.degree()==2 and f and f+1
    def syl(F,G):
        n,m=F.degree(),G.degree();q=n+m
        U=[F.get((i,),A.zero) for i in range(n,-1,-1)]
        V=[G.get((i,),A.zero) for i in range(m,-1,-1)]
        C=[[A.zero]*i+U+[A.zero]*(m-i-1) for i in range(m)]
        C+=[[A.zero]*i+V+[A.zero]*(n-i-1) for i in range(n)]
        d=A.one;sgn=1
        for i in range(q-1):
            j=next((j for j in range(i,q) if C[j][i]),None)
            if j is None:
                return A.zero
            if j!=i:
                C[i],C[j]=C[j],C[i]
                sgn=-sgn
            e=C[i][i]
            for j in range(i+1,q):
                for t in range(i+1,q):
                    C[j][t]=(e*C[j][t]-C[j][i]*C[i][t]).exquo(d)
                C[j][i]=A.zero
            d=e
        return sgn*C[-1][-1]
    E=syl(Bo,Ap)
    R=E.exquo(g*g)
    assert E.degree()==64 and R.degree()==56
    assert R.gcd(Bo.LC).degree()==0 and R.gcd(l+f).degree()==0
    V=S.symbols('V')
    P=S.Poly(sum(int(v)*V**i for (i,),v in R.items()),V,modulus=p)
    out=[]
    for fac,mul in P.factor_list()[1]:
        assert mul==1 and fac.is_irreducible
        K2=FiniteExtension(fac.monic()); assert K2.is_Field
        v=K2.generator
        D2,a=ring('a',K2)
        cv2=lambda c:K2.convert(int(c)%p)
        red=lambda F:sum((cv2(c)*v**i for (i,),c in F.items()),K2.zero)
        t=cv2(f)*(1-v)/(v+cv2(f))
        y0=K2.one-cv2(z)*t
        def reflect(B):
            return sum((D2(red(e))*((1-a)/cv2(z))**i for (i,),e in B.items()),D2.zero)
        Bp,App=reflect(Bo),reflect(Ap)
        assert Bp.degree()==5 and App.degree()==2
        def div(f,g):
            r=f; q=D2.zero
            while r and r.degree()>=g.degree():
                u=D2(r.LC/g.LC)*a**(r.degree()-g.degree())
                q+=u; r-=u*g
            return q,r
        def gcd(f,g):
            while g:
                f,g=g,div(f,g)[1]
            return f
        H=gcd(Bp,App)
        assert H.degree()==1
        Ma=lambda y:(D2(6*y*y)-15*a*y+10*a*a)*(y*y/cv2(120))
        Da,rem=div(D(a),a-1+cv2(z)); assert not rem
        D0=Da(0); Dr=Da+a*Da.diff(a)
        N0=Dr*(-30*Bp(0))
        Na=-30*a*D0*Bp.diff(a)
        raw=a**5*D0*Dr*Bp(y0)-4*(Na*y0+(a-y0)*N0)*(Da*Ma(y0)-a**4/cv2(120)*Da(y0))
        gg=gcd(H,raw)
        assert gg.degree()==0
        out.append((fac.degree(),H.degree(),gg.degree()))
    return sorted(out)

def main():
    K=S.QQ.algebraic_field(S.CRootOf(66*zz**4-132*zz**3+84*zz**2-18*zz+1,0))
    parts=[(S.QQ,S.QQ(1)/2,113,57,[1,3,8,20,24]),
           (K,K.unit,61,7,[1,2,2,2,2,3,4,5,12,23])]
    for A,z,p,u,d in parts:
        assert D(u)%p==0 and ((2*u-1)%p==0)==(A==S.QQ)
        out=finite(A,projection(A,z),p,u)
        assert out==[(i,1,0) for i in d]
        print('living-origin distinct shadow: one pole then raw cut',p,u,out,flush=True)

if __name__=='__main__':
    main()
