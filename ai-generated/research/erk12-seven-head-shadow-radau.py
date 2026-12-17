"""Exact Radau and forward-equal tests of the seven-head shadow mixed residual."""

import sympy as S
from sympy.polys.rings import ring
zz=S.symbols('z')
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

def projection(K,z,reduced=False):
    A,l=ring('l',K)
    W,x=ring('x',A)
    W0,x0=ring('x0',K)
    Z=A(z); h=K(1)/K(2)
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
    r=S.symbols('r')
    lg=lambda j:W0.from_dict({(i,):K.convert(c)*z**i for (i,),c in S.Poly(S.legendre(j,2*r-1),r).terms()})
    R5=(lg(6)-lg(5)).exquo(z*x0-1)
    S7=x*(lift(F)*at_l(R5)-lift(R5)*at_l(F))
    I0,_,gg=w.gcdex(q);assert gg==W0.one
    U0=-(S7*lift(I0)).rem(lift(q))
    SQ=(S7+lift(w)*U0).exquo(lift(q))
    def prem(g,p,h):
       d=p.LC
       for k in range(h,1,-1):
          g=d*g-g.get((k,),A.zero)*x**(k-2)*p
       assert g.degree()<2
       return g
    wrem=prem(lift(w),ph,4)
    Brem=prem(SQ,ph,5)
    a1,a0=wrem.get((1,),A.zero),wrem.get((0,),A.zero)
    d,b,c=ph.LC,ph.get((1,),A.zero),ph.get((0,),A.zero)
    delt=d*a0*a0-b*a0*a1+c*a1*a1
    assert delt
    Dw=(d*a0-b*a1)-d*a1*x
    Rnum=prem(Brem*Dw,ph,2)
    tm=d*d*delt
    Ubar=tm*U0-lift(q)*Rnum
    eq=tm*S7*T+H*Ubar
    tv0=A(f)*(1-l);tv1=l+f
    E=sum((v*tv0**i*tv1**(9-i) for (i,),v in eq.items()),A.zero)
    guards=tm*tv1*at_l(F)*at_l(R5)*kl*l*(l-1)*(2*l-1)*(l*tv1-tv0)
    assert E and guards
    assert E.degree()==55 and guards
    g=E.gcd(guards)
    assert g.degree()==44
    if not reduced:
        return E.degree(),g.degree()
    R=E.exquo(g)
    assert R.degree()==11 and R.gcd(guards).degree()==0
    return R


from sympy.polys.agca.extensions import FiniteExtension
from itertools import combinations
from math import prod

X=S.symbols('X')
AA,BB,CC=S.symbols('A B C')
rs=S.symbols('r:4')
ff,gg,sub=S.symmetrize(S.prod(AA+BB*(u+v)+CC*u*v for u,v in combinations(rs,2)),*rs,formal=True)
assert not gg
SEP=S.Poly(ff,AA,BB,CC,*[a for a,b in sub]).terms()
assert len(SEP)==71 and max(sum(e[3:]) for e,c in SEP)==3

def frame(p,z):
    Pf=lambda q:S.Poly(q,X,modulus=p)
    iv=lambda n:pow(int(n)%p,-1,p)
    J=lambda f:Pf(sum(int(c)*iv(i+1)*X**(i+1) for (i,),c in f.terms()))
    h=iv(2)
    B=Pf(X*X*(X-1)**2); p1=B*Pf(X-h)
    F=Pf(z*X*D(z*X)); jf=J(F); J1=J(p1); J2=J(Pf(X)*p1)
    assert jf.eval(1)
    n=(J2-jf.mul_ground(int(J2.eval(1))*iv(jf.eval(1)))).exquo(B)
    W=(6*n+24*int(n.eval(h))*Pf(X*(X-1))).exquo(Pf(X-h))
    f=int(W.nth(0))*iv(int(W.nth(2))+int(W.nth(1)))%p
    assert f and (1+f)%p
    return Pf,iv,F,J1,6*n-Pf(X*X*(X-1)),f

def quotring(K,xname):
    Q,x=ring(xname,K)
    def div(f,g):
        r=f;q=Q.zero
        while r and r.degree()>=g.degree():
            s=Q(r.LC/g.LC)*x**(r.degree()-g.degree());q+=s;r-=s*g
        return q,r
    def gcd(f,g):
        while g:f,g=g,div(f,g)[1]
        return f
    def inv(f,g):
        a,b=g,div(f,g)[1];u,v=Q.zero,Q.one
        while b:
            q,r=div(a,b);a,b=b,r;u,v=v,u-q*v
        assert a.degree()==0
        return div(Q(a.LC.inverse())*u,g)[1]
    return Q,x,div,gcd,inv

def inlet_or_raw(p,z,K,l,K6,raw_t=None):
    """K6 is the physical proper hull written in normalized forward x."""
    Q,a,div,gcd,inv=quotring(K,'a')
    cv=lambda v:Q(K.convert(int(v)%p))
    iv=lambda n:pow(int(n)%p,-1,p)
    ell=K.one-K.convert(z)*l
    H=sum((Q(v)*((1-a)*iv(z))**i for (i,),v in K6.items()),Q.zero).exquo(a-Q(ell))
    assert H.degree()==5 and H.LC
    R=lambda q:div(q,H)[1]
    Ds=D(a).exquo(a-(1-z))
    Rel=Ds+a*Ds.diff(a)
    N0=-30*Q(H(0))*Rel
    Na=-30*a*Q(Ds(0))*H.diff(a)
    if raw_t is not None:
        x0=Q(K.one-K.convert(z)*raw_t)
        ma=lambda x:x*x*(6*x*x-15*a*x+10*a*a)*iv(120)
        bracket=Ds*ma(x0)-a**4*iv(120)*Q(Ds(x0.LC))
        eq=R(a**5*Q(Ds(0))*Rel*Q(H(x0.LC))-4*(x0*Na+(a-x0)*N0)*bracket)
        return gcd(H,eq).degree()
    qs=[Q(H.get((5,),K.zero))]
    for i in range(4,0,-1):qs.append(R(Q(H.get((i,),K.zero))+a*qs[-1]))
    qs.reverse();assert not R(Q(H.get((0,),K.zero))+a*qs[0])
    q0,q1,q2,q3,q4=qs
    inputs=(R(a*a*N0),R(-a*N0),R(N0+Na),-q3,q2,-q1,q0)
    test=Q.zero
    for ex,c in SEP:
        w=cv(c)
        for t,e in zip(inputs,ex):
            for _ in range(e):w=R(w*t)
        for _ in range(3-sum(ex[3:])):w=R(w*q4)
        test+=w
    return gcd(H,R(test)).degree()

def finite(p,z,mode):
    Pf,iv,F,J1,EC,f=frame(p,z)
    if mode=='radau_distinct':
        E=projection(S.GF(p),S.GF(p)(z),True)
        ep=Pf(sum(int(v)*X**i for (i,),v in E.items()))
        assert ep.degree()==11
    else:
        ep=EC
        assert ep.degree()==3
    out=[]
    for fac,m in ep.factor_list()[1]:
        assert m==1 and fac.is_irreducible
        K=FiniteExtension(fac.monic());assert K.is_Field
        Q,x,div,gcd,inv=quotring(K,'x')
        l=K.generator
        cv=lambda v:Q.from_dict({j:K.convert(int(c)%p) for j,c in v.terms()})
        ev=lambda v:sum((c*l**i for (i,),c in v.items()),K.zero)
        Fz=cv(F)
        assert l and l-1 and ev(Fz)
        if mode=='lobatto_pair_forward':
            k=ev(cv(J1))/ev(Fz)
            Q2=5*x*x-5*x+1;h=K.convert(iv(2))
            rem=div(Fz,Q2)[1]
            b=rem.get((1,),K.zero);fb=rem(h)
            Ta=(x-1)*(Q(-25*k*b)+(x-h)*(-2*K.convert(iv(3))-500*k*fb))
            W0=x*x*(x-1)*(x-h)
            G=(cv(J1)-Fz*k-W0*Ta).exquo(x*(x-1))
            assert G.degree()==4 and G.LC
            wi=inv(W0,G)
            js=[cv(Pf(S.jacobi(j,1,1,2*z*X-1))) for j in (6,5,4)]
            es=[ev(q) for q in js]
            ms=[ev(-div(x*q*wi,G)[1]) for q in js]
            r6=es[1]*ms[2]-es[2]*ms[1]
            r5=es[2]*ms[0]-es[0]*ms[2]
            r4=es[0]*ms[1]-es[1]*ms[0]
            assert r6
            K6=js[0]+js[1]*(r5/r6)+js[2]*(r4/r6)
        else:
            L6=cv(Pf(S.legendre(6,2*z*X-1)));L5=cv(Pf(S.legendre(5,2*z*X-1)))
            R5=(L6-L5).exquo(z*x-1)
            assert ev(R5)
            K6=Fz-R5*(ev(Fz)/ev(R5))
        assert K6.degree()==6 and not ev(K6)
        if mode=='radau_distinct':
            fk=K.convert(f); assert l+fk
            t=fk*(1-l)/(l+fk)
            test=inlet_or_raw(p,z,K,l,K6,t)
        else:
            test=inlet_or_raw(p,z,K,l,K6)
        assert test==0
        out.append((fac.degree(),test))
    return sorted(out)

def main():
    p113=[7,57];p239=[61,120]
    assert all(D(z)%113==0 for z in p113) and p113[1]==pow(2,-1,113)
    assert all(D(z)%239==0 for z in p239) and p239[1]==pow(2,-1,239)
    Q5=66*zz**4-132*zz**3+84*zz**2-18*zz+1
    kz=S.QQ.algebraic_field(S.CRootOf(Q5,0))
    done=[projection(S.QQ,S.QQ(1,2)),projection(kz,kz.unit)]
    assert done==[(55,44),(55,44)]
    print("radau distinct exact cleared degree and guarded factor lower bound",done,flush=True)
    T=[(p113,113,'radau_distinct',[[2,2,3,4],[1,1,2,3,4]]),
       (p113,113,'radau_equal',[[1,2],[1,1,1]]),
       (p239,239,'lobatto_pair_forward',[[1,2],[1,2]])]
    for zs,p,mode,want in T:
        got=[finite(p,z,mode) for z in zs]
        assert got==[[(i,0) for i in row] for row in want]
        print(mode, p, list(zip(zs,got)),flush=True)

if __name__=='__main__':
    main()
