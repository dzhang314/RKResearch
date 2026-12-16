#!/usr/bin/env python3
"""Shared exact late missing-third clock projections; no real fibre or stage claim."""
from math import factorial, prod
from pathlib import Path
from runpy import run_path
from sys import argv
from sympy import Poly, symbols
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Ext
from sympy.polys.domains import GF
from sympy.polys.rings import ring

assert __debug__
base=Path(__file__).resolve().parent
H=run_path(str(base/"sdirk16-nonsparse-third-old-kernel-endpoint-ranks.py"))
P0=run_path(str(base/"sdirk16-weak-mean-nonproportional-fixed-missing.py"))
p,RB,VB=H["p"],H["RB"],H["VB"]
assert p==1019
gf=GF(p)
Z,Y,C,rs=P0["z"],P0["y"],P0["c"],P0["r"]
BANK={}
for name in ("P5","p0","p1","Fm","An"):
    f=P0[name]
    a=Poly(f.as_expr() if isinstance(f,Poly) else f,Z,Y,C,*rs)
    BANK[name]=(a.degree(Z),a.degree(Y),a.terms())

def model(K,t):
    return [sum(K.convert(v)*t**i for i,v in enumerate(row))for row in zip(*RB)]

def grid(K,c,values,name):
    n,m,terms=BANK[name]
    A=[[K.zero]*(m+1)for i in range(n+1)]
    for (i,j,a,*e),v in terms:
        w=K.convert(int(v.p)*pow(int(v.q),-1,p)%p)
        A[i][j]+=w*c**a*prod((b**k for b,k in zip(values,e)),start=K.one)
    return A

def homogeneous_terminal_cut(R,c,y,z,T,d,ny,nz,Rc,*,check=False,reduce=lambda x:x):
    one=R.o
    if check:
        assert d*ny*nz
    u=reduce(d*R.ev(R.mu([-c,one]),y)+ny*c*c*pow(2,-1,p))
    v=reduce(d*R.ev(R.mu([c,-(c+one),one]),y)-ny*c*c*(3-c)*pow(6,-1,p))
    L=reduce((one-c)*v-u)
    N=reduce((2-3*c)*v-c*u)
    sites=[y,z,c,one]
    if check:
        assert L
        a=N/L
        known=sites+[a]
        for j,x in enumerate(known):
            assert all(x-r for r in known[:j])
    B5=[reduce(w)for w in R.mul(R.hull(*sites),[-N,L])]
    lam,eta=reduce(R.M(B5)),reduce(R.M([R.z]+B5))
    if check:
        assert lam
        last=eta/lam
        assert all(last-x for x in known)
    if T!=c:
        V=R.ev(R.mul(B5,[-eta,lam]),T)
    else:
        Q=R.mul([-N,L],[-eta,lam])
        dy,dz,dc=[reduce(R.M(R.mul(R.hull(*(sites[:i]+sites[i+1:])),Q)))for i in range(3)]
        Deriv=prod(c-x for x in (y,z,one))*(L*c-N)*(lam*c-eta)
        V=(d*(z-y)*dc-ny*(z-c)*dy-nz*(c-y)*dz)*Rc-d*(z-y)*Deriv
    return reduce(V*(z-one)*(L*y-N)*(L*z-N))


def terminal_cut(K,c,y,z,T,d,ny,nz):
    R=H["ResidueRows"](K)
    R.m=[K.convert(m)for m in H["mom"]]
    Rc=R.ev(model(K,T),c) if T==c else K.zero
    return homogeneous_terminal_cut(R,c,y,z,T,d,ny,nz,Rc,check=True)


def finite_old():
    W,z,y=ring("z y",gf)
    S=W.drop(z)
    sy=S.gens[0]
    c=2

    def coeffs(name,values):
        a=grid(gf,gf.convert(c),[gf.convert(v)for v in values],name)
        return W.from_dict({(i,j):v for i,row in enumerate(a)for j,v in enumerate(row)if v})

    def rt(t):
        return [int(v)for v in model(gf,gf.convert(t))]

    T=symbols("T")
    tc=Poly(sum(T**i*sum(RB[i][j]*pow(c,j,p)for j in range(5))for i in range(3)),T,modulus=p)
    assert tc.degree()==2 and int(tc.LC())%p==852
    assert tc.eval(895)==tc.eval(328)==0
    Pz,a0,a1=[coeffs(name,[1]*5)for name in ("P5","p0","p1")]
    Lead=S.from_dict({(j,):u for (i,j),u in Pz.items()if i==5})
    for t,lc,factors in ((2,27,(1,2,3,6)),(895,328,(1,2,4,5)),(328,33,(1,1,4,6))):
        R=rt(t)
        if t==c:
            V=coeffs("Fm",R)
        else:
            assert sum(u*c**j for j,u in enumerate(R))%p==0
            Q=R[1:]
            for j in (2,1,0):
                Q[j]=(R[j+1]+c*Q[j+1])%p
            V=coeffs("An",Q+[0])
        assert Pz.degree(z)==5 and V.degree(z)==2
        G=Pz.resultant(V).exquo(sy**4*(sy-c)**8)
        assert G.degree()==12 and int(G.LC)%p==lc
        assert G.gcd(Lead).degree()==0
        Yp=Poly.from_dict({(j,):int(v)for (j,),v in G.items()},Y,modulus=p)
        ff=Yp.factor_list()[1]
        assert tuple(f.degree()for f,e in ff)==factors and all(e==1 and f.is_irreducible for f,e in ff)
        for f,_ in ff:
            K=Ext(f.monic())
            yy=K.generator
            cc=K.convert(c)
            def at(U):
                A=[K.zero]*(U.degree(z)+1)
                for (i,j),u in U.items():
                    A[i]+=K.convert(int(u))*yy**j
                return A
            q=H["univ_gcd"](at(Pz),at(V))
            assert len(q)==2 and q[1]==K.one
            zz=-q[0]
            assert cc*yy*(yy-cc)*(zz-cc)*(zz-yy)
            def ev(U):
                return sum(u*zz**i for i,u in enumerate(at(U)))
            assert not ev(Pz) and not ev(V)
            u,v=ev(a0),ev(a1)
            d=cc*cc*u*(yy-cc)**2
            ny=-yy*yy*v*(yy-cc)**2
            nz=-u*v
            assert terminal_cut(K,cc,yy,zz,K.convert(t),d,ny,nz)
        print("Residue terminal",t,"first pad",12,"leading",lc,"factors",factors,
              "all common linear seconds and strict cleared terminal cuts.",flush=True)


def padded_z_resultant(K,A,B):
    zero = K.zero
    a,b = len(A)-1,len(B)-1
    n = a+b
    M = [[zero]*j+C+[zero]*(m-1-j) for C,m in ((A,b),(B,a)) for j in range(m)]
    s = K.one
    for i in range(n):
        j = next((j for j in range(i,n) if M[j][i]),-1)
        if j<0:
            return zero
        if i!=j:
            M[i],M[j] = M[j],M[i]
            s = -s
        d = M[i][i]
        s *= d
        u = d.inverse()
        for j in range(i+1,n):
            v = M[j][i]*u
            if v:
                for k in range(i+1,n):
                    M[j][k] -= v*M[i][k]
    return s


def terminal_c_penultimate_one():
    R,y,c=ring("y c",GF(p))
    x=symbols("c")
    def univariate(f):
        return Poly.from_dict({(j,):int(a)for (j,),a in f.items()},x,modulus=p)
    def ycoeff(f,k):
        return R.drop(y).from_dict({(j,):a for (i,j),a in f.items()if i==k})
    def ccoeff(f,k):
        return R.drop(c).from_dict({(i,):a for (i,j),a in f.items()if j==k})
    def phi(a):
        return sum((v*factorial(i)for i,v in enumerate(a)),R.zero)
    def ev(a,t):
        return sum((v*t**i for i,v in enumerate(a)),R.zero)
    def D(a,t):
        return sum((v*(factorial(i)//factorial(i-j))*t**(i-j)
                    for i,v in enumerate(a)for j in range(1,i+1)),R.zero)
    def dd(a):
        return (D(a,y)-D(a,c)).exquo(y-c)

    Rc=[sum(a*c**j for j,a in enumerate(b))for b in zip(*RB)]
    Vc=[a+b*c for a,b in zip(*VB)]
    R1=[sum(b)%p for b in zip(*RB)]
    P=[a*ev(Vc,c)-b*ev(R1,c)for a,b in zip(R1,Vc)]
    r,t=D(Rc,c),D(P,c)
    f,g=phi(Rc),phi(P)
    Delta=f*t-g*r
    K1=f*dd(P)-g*dd(Rc)
    eps=r*dd(P)-t*dd(Rc)
    def ell(a):
        return eps*phi(a)+Delta*dd(a)-K1*D(a,c)

    Q=[y*c,-y-c,1]
    A0,A1,A2=[ell([0]*j+Q)for j in range(3)]
    L0=eps*(Delta+(1-c)*K1)-K1*K1
    L1=eps*(Delta+(2-c)*K1)+Delta*K1-(c+2)*K1*K1
    F=A0*A2-A1*A1
    E=A0*L1-A1*L0
    assert (F.degree(y),E.degree(y),F.degree(c),E.degree(c))==(6,6,20,27)
    assert not ccoeff(E,27)+ccoeff(K1,9)*ccoeff(F,20)
    delta=univariate(Delta.drop(y))
    assert delta.degree()==10
    assert delta.gcd(univariate(f.drop(y))).degree()==0
    assert delta.gcd(univariate(ycoeff(K1,2))).degree()==0
    raw=F.resultant(E)
    assert (raw.degree(),int(raw.LC)%p)==(276,246)
    old=univariate(raw).exquo(delta**12)
    assert (old.degree(),int(old.LC())%p)==(156,125)

    def factors(a,wanted):
        u=a.factor_list()[1]
        assert tuple(g.degree()for g,m in u)==wanted
        assert all(m==1 and g.is_irreducible for g,m in u)
        return [g.monic()for g,m in u]
    def at_c(K,cc,f):
        a=[K.zero]*(f.degree(y)+1)
        for (i,j),v in f.items():
            a[i]+=K.convert(int(v))*cc**j
        return a
    def peval(a,b):
        return sum((v*b**i for i,v in enumerate(a)),b*0)
    def at(K,cc,yy,f):
        return peval(at_c(K,cc,f),yy)

    def early(K,cc):
        r=model(K,cc)
        return r,[grid(K,cc,r,name)for name in ("P5","Fm")]

    def actual_zrows(data,yy):
        return [[peval(a,yy)for a in g]for g in data[1]]
    def ylead(K,cc,data):
        rr,(A,B)=data
        b=4*cc*cc*rr[4]
        P1=[g[2]for g in A]
        F1=[g[3]for g in B]
        C0=[8-2*cc,2*cc-6,K.one]
        V=[b*u for u in P1]
        for i,u in enumerate(C0):
            for j,v in enumerate(F1):
                V[i+j]-=u*v
        B0=[cc,-cc-3,K.one]
        return bool(b) and len(H["univ_gcd"](B0,V))==1

    by_kind=[[],[],[]]
    for f in factors(old,(1,3,4,6,9,19,20,28,29,37)):
        K=Ext(f)
        cc=K.generator
        F0,E0=at_c(K,cc,F),at_c(K,cc,E)
        g=H["univ_gcd"](F0,E0)
        if f.degree() in (1,19):
            assert not F0[6] and not E0[6]
            assert len(g)==1 and ylead(K,cc,early(K,cc))
            by_kind[0].append(f.degree())
            continue
        assert F0[6] and E0[6] and len(g)==2 and g[1]==K.one
        yy=-g[0]
        aa,bb=at(K,cc,yy,A0),at(K,cc,yy,A1)
        if f.degree() in (3,37):
            assert not aa and not bb
            h,j=actual_zrows(early(K,cc),yy)
            assert h[-1] and not j[-1] and len(H["univ_gcd"](h,j))==1
            by_kind[1].append(f.degree())
            continue
        assert aa
        zz=bb/aa
        dr,ek,es=[at(K,cc,yy,g)for g in (Delta,K1,eps)]
        assert dr and cc*yy*(yy-cc)*(zz-cc)*(zz-yy)
        ky=(dr+(yy-cc)*ek)/dr
        # ell((X-y)(X-z)) / ell((X-y)(X-c)) is the actual kappa_z.
        kz=(es*(2-yy-zz+yy*zz)+2*dr-ek*(2*cc+2-yy-zz))/aa
        assert ky*kz
        assert terminal_cut(K,cc,yy,zz,cc,K.one,ky,kz)
        by_kind[2].append(f.degree())
    assert by_kind==[[1,19],[3,37],[4,6,9,20,28,29]]

    ds=[]
    for f in factors(delta,(1,2,7)):
        K=Ext(f)
        cc=K.generator
        kk=at_c(K,cc,K1)
        assert kk[2]
        data=early(K,cc)
        assert ylead(K,cc,data)
        # Polynomial interpolation of the exact universally saturated y-degree-12 row.
        nodes=[K.convert(i)for i in range(1,16)if K.convert(i)!=cc][:13]
        g=[K.zero]*13
        for u in nodes:
            B=[K.one]
            for v in nodes:
                if v!=u:
                    C=[K.zero]*(len(B)+1)
                    for j,b in enumerate(B):
                        C[j]-=v*b
                        C[j+1]+=b
                    B=C
            v=padded_z_resultant(K,*actual_zrows(data,u))/(u**4*(u-cc)**8)
            v/=prod((u-x for x in nodes if x!=u),start=K.one)
            g=[a+v*b for a,b in zip(g,B)]
        assert g[12] and len(H["univ_gcd"](kk,g))==1
        ds.append(f.degree())

    print("Old pads 276/156, leading residues 246/125; Delta degree 10.",flush=True)
    print("Restored ordered fibres: first infinity",by_kind[0],
          "second pivot",by_kind[1],"terminal own",by_kind[2],"Delta",ds,flush=True)


def literal_second_one():
    S,y,T,c=ring("y T c",gf)
    assert RB[2][4]
    def term(name,r):
        # The literal z=1 specialization discards only the z exponent.
        return sum((y**i*c**j*(int(v.p)*pow(int(v.q),-1,p)%p)
                    *prod(a**n for a,n in zip(r,ee)if n)for (_,i,j,*ee),v in BANK[name][2]),S.zero)
    def ev(a,x):
        return sum((v*x**i for i,v in enumerate(a)),S.zero)
    def rT(T):
        return [sum(a*T**i for i,a in enumerate(row))for row in zip(*RB)]

    P3,p0,p1=[term(u,[S.one]*5)for u in ("P5","p0","p1")]
    assert P3==-6*(y**3+(2*c-3)*y*y+(2*c*c+6*c)*y+c*c*(c-3))
    Fm=term("Fm",rT(c))
    h=rT(T)[1:]
    for j in (2,1,0):
        h[j]=rT(T)[j+1]+c*h[j+1]
    Fn=term("An",h+[S.zero])
    cvar=symbols("c")

    def completion(K,c,y,t,k,l):
        one=K.one; zero=K.zero
        R=H["ResidueRows"](K)
        R.m=[K.convert(x)for x in H["mom"]]
        def mu(F,y):
            return R.ev(R.mu(F),y)
        u=mu([-c,one],y)+k*c*c*K.convert(pow(2,-1,p))
        v=mu([c,-c-one,one],y)-k*c*c*(3-c)*K.convert(pow(6,-1,p))
        L=(one-c)*v-u
        assert L
        a=((2-3*c)*v-c*u)/L
        q=R.hull(c,y,one)
        def guard(sites):
            for j,x in enumerate(sites):
                assert all(x-z for z in sites[:j])
        def third(x,d,dy,dz):
            pi=(k*dy*(one-x)+l*dz*(x-y))/(one-y)
            return (y-c)*k*mu(q,x)*d-(x-c)*pi*mu(q,y)+k*pi*(x-y)*mu(q,c)

        X=[y,one,c,a]
        guard(X)
        if t!=c:
            X.append(t)
            guard(X)
            B=R.hull(*X)
            D=R.M(B)
            assert D
            w=R.M([zero]+B)/D
            X.append(w)
            guard(X)
            dy,dz,da,dw=[R.M(R.hull(*(X[:i]+X[i+1:])))for i in (0,1,3,5)]
            assert third(a,da,dy,dz) and third(w,dw,dy,dz)
            return
        B=R.hull(*X)
        Rc=model(K,c)
        def row(V):
            dy,dz,dc=[R.M(R.mul(R.hull(*(X[:i]+X[i+1:])),V))for i in (0,1,2)]
            pc=(k*dy*(one-c)+l*dz*(c-y))/(one-y)
            return R.M(R.mul(B,V)),(dc-pc)*R.ev(Rc,c)-prod(c-z for z in (y,one,a))*R.ev(V,c)
        A,C,D=[row([zero]*i+[one])for i in range(3)]
        d=A[0]*C[1]-C[0]*A[1]
        assert d
        v=(D[0]*A[1]-A[0]*D[1])/d
        u=(C[0]*D[1]-D[0]*C[1])/d
        Q=[u,v,one]
        dy,dz,da=[R.M(R.mul(R.hull(*(X[:i]+X[i+1:])),Q))for i in (0,1,3)]
        assert third(a,da,dy,dz)
        # For a root w of Q, the true cardinal numerator there is M(B*(X+w+v)).
        D,w=ring("w",K)
        dw=w*R.M(B)+D.one*(R.M([zero]+B)+v*R.M(B))
        k1=(l*dz-k*dy)/(one-y)
        pi=w*k1+D.one*(k*dy-y*k1)
        muw=sum((w**i*g for i,g in enumerate(R.mu(q))),D.zero)
        test=dw*muw*((y-c)*k)-(w-c)*pi*mu(q,y)+(w-y)*pi*(k*mu(q,c))
        def co(F):
            return [F.get((i,),K.zero)for i in range(F.degree()+1)]if F else []
        assert len(H["univ_gcd"](co(w*w+w*v+D.one*u),co(test)))==1

    for missing,Q,degree,lead,wanted in (
        (True,Fm,22,397,(1,2,2,3,4)),
        (False,Fn,42,337,(1,1,1,6,7,18)),
    ):
        inn=P3.resultant(Q)
        tt=T.drop(y)
        old=inn.drop(tt)if missing else ev(rT(T),c).drop(y).resultant(inn)
        G=Poly.from_dict({(j,):int(v)for (j,),v in old.items()},cvar,modulus=p)
        assert G.degree()==degree and int(G.LC())%p==lead
        ghost=Poly(cvar**(8 if missing else 4)*(cvar-3)**(2 if missing else 4),cvar,modulus=p)
        reduced=G.exquo(ghost)
        ff=reduced.factor_list()[1]
        assert tuple(f.degree()for f,e in ff)==wanted and all(e==1 and f.is_irreducible for f,e in ff)
        for f,_ in ff:
            K=Ext(f.monic());cc=K.generator
            assert cc*(cc-1)*(cc-3)
            if missing:
                T0=cc
            else:
                R=[sum(K.convert(v)*cc**i for i,v in enumerate(row))for row in RB]
                assert R[-1]
                A=[sum((K.convert(int(v))*cc**j for (i,j),v in inn.items()if i==q),K.zero)
                   for q in range(inn.degree()+1)]
                g=H["univ_gcd"](R,A)
                assert len(g)==2 and g[1]==K.one
                T0=-g[0]
                assert (T0-cc)*(T0-1)
            def at(F):
                E=[K.zero]*(F.degree(y)+1)
                for (i,j,k),v in F.items():
                    E[i]+=K.convert(int(v))*T0**j*cc**k
                return E
            g=H["univ_gcd"](at(P3),at(Q))
            assert len(g)==2 and g[1]==K.one
            yy=-g[0]
            assert yy*(yy-1)*(yy-cc)
            def value(U):
                return sum(v*yy**i for i,v in enumerate(at(U)))
            u,v=value(p0),value(p1)
            assert u*v
            ky=-yy*yy*v/(cc*cc*u)
            kz=-v/(cc*cc*(yy-cc)**2)
            assert ky*kz
            completion(K,cc,yy,T0,ky,kz)
        print("Literal second 1", "T=c" if missing else "T!=c",
              "old degrees",degree,reduced.degree(),"strict third fields",wanted,flush=True)


def literal_missing_middle(H, RB, grid, *, fifth_one=False, fifth_third_one=False, terminal_v_regular=False, terminal_w_regular=False):
    assert __debug__
    p, m = H["p"], H["mom"]
    assert p == 1019 and RB[2][4]
    if fifth_third_one:
        R, s, T, c = ring("s T c", GF(p))
    else:
        R, T, c = ring("T c", GF(p))
    zero, one = R.zero, R.one

    def mu(a):
        return [x-y for x,y in zip(
            [zero]+[v*pow(j+1,-1,p) for j,v in enumerate(a)], a+[zero])]

    def mul(a,b):
        r = [zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                r[i+j] += x*y
        return r

    def M(a):
        return sum((a[j]*m[j] for j in range(len(a))), zero)

    def ev(a,t):
        return sum((v*t**i for i,v in enumerate(a)), zero)

    def quo(a):
        h = a[1:]
        for j in range(len(h)-2,-1,-1):
            h[j] += c*h[j+1]
        return h

    def det(A):
        a,b,c = A
        return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
                +a[2]*(b[0]*c[1]-b[1]*c[0]))

    def cof(A):
        return [(-1)**i*det([g[:i]+g[i+1:] for g in A]) for i in range(4)]

    def Lambda(a):
        return M(mul([-T,one],mu(a)))

    if terminal_v_regular or terminal_w_regular:
        def Phi(a):
            return sum((v*factorial(i) for i,v in enumerate(a)),zero)

        def Dj(a):
            return [sum((v*(factorial(i)//factorial(j))
                         for i,v in enumerate(a) if i>j),zero) for j in range(4)]

        def lc(a):
            return M(mul([-c,one],mu(a)))

        R = [ev(list(col),c) for col in zip(*RB)]
        S = [ev(list(col),T) for col in zip(*RB)]
        V = [a+b*c for a,b in zip(*H["VB"])]
        A,v,f = ev(R,c),ev(V,c),Phi(R)
        sc = ev(S,c)
        P = [v*a-sc*b for a,b in zip(S,V)]
        g = Phi(P)
        k = Dj([f*a-g*b for a,b in zip(P,R)])
        if terminal_w_regular:
            def psi(a):
                return M(mul(mul([-c,one],[-T,one]),a))

            def upsilon(a):
                return v*M(mul([T,-one],mu(a)))+sc*M(mul([-c,one],a))

            q,l,u = [[F(a) for a in (k,[zero]+k)] for F in (psi,lc,upsilon)]
            def wedge(a,b):
                return a[0]*b[1]-a[1]*b[0]

            W = [wedge(q,l),wedge(q,u),wedge(l,u)]
            assert [a.degrees() for a in W] == [(5,16),(6,20),(6,20)]
            raw = [W[0].resultant(a) for a in W[1:]]
            assert [(a.degree(),int(a.LC)) for a in raw] == [(196,913),(196,291)]
            Kc = A.ring.drop(T)
            Av,Vv,Fv = [a.drop(T) for a in (A,v,f)]
            named = [Av,Vv,Fv]
            assert [a.degree() for a in named] == [6,5,2]
            assert all(a.gcd(a.diff(Kc.gens[0])).degree() == 0 for a in named)
            assert all(a.gcd(b).degree() == 0 for i,a in enumerate(named) for b in named[:i])

            def coef(a,j):
                return Kc.from_dict({(i,):v for (k,i),v in a.items() if k==j})

            def guard(a,b):
                z,h,j = [coef(b,i) for i in range(3)]
                return a.gcd(j).degree() == a.gcd(h*h-4*z*j).degree() == 0

            assert guard(Vv,sc) and guard(Fv,g)
            x0 = Av**6*Vv**12*Fv**8
            q0,q1 = [a.exquo(x0) for a in raw]
            assert [(a.degree(),int(a.LC)) for a in (q0,q1)] == [(84,1005),(84,596)]
            proj = q0.gcd(q1)
            assert proj.degree() == 56
            var = symbols("cc")
            pp = Poly.from_dict({(i,):int(a) for (i,),a in proj.items()},var,modulus=p)
            fs = pp.factor_list()[1]
            assert tuple((h.degree(),e) for h,e in fs) == ((11,1),(45,1))
            assert all(h.is_irreducible for h,e in fs)
            ugcd = H["univ_gcd"]
            for h,_ in fs:
                K = Ext(h.monic())
                cc = K.generator

                def at_c(a,pad):
                    o = [K.zero]*(pad+1)
                    for (i,j),v in a.items():
                        o[i] += K.convert(int(v))*cc**j
                    return o

                g0,g1,g2 = [at_c(a,d) for a,d in zip(W,(5,6,6))]
                assert g0[-1] or g1[-1] or g2[-1]
                tau = ugcd(ugcd(g0,g1),g2)
                assert len(tau) == 2 and tau[1] == K.one
                tt = -tau[0]

                def pe(a,x):
                    return sum(v*x**j for j,v in enumerate(a))

                rr,kk = [list(map(lambda a:pe(at_c(a,2),tt),row)) for row in (R,k)]
                ac,kc,k1,r1 = pe(rr,cc),pe(kk,cc),sum(kk),sum(rr)
                assert ac*kc*k1*r1
                hc = (K.one-cc)*k1
                b = r1*kc-ac*k1
                D = [ac*hc-cc*b,b]
                Krows = H["ResidueRows"](K)
                Q = [x-y*hc*kc for x,y in zip(Krows.mul(D,kk),rr)]
                for a in (cc,K.one):
                    assert not pe(Q,a)
                    Q = Q[1:]
                    for j in range(len(Q)-2,-1,-1):
                        Q[j] += a*Q[j+1]
                assert Q[2]
                v0,u0 = [a/Q[2] for a in Q[:2]]
                P,y = ring("y",K)
                b2 = y*y+y*u0+P.one*v0
                z = -y-P.one*u0
                rows = grid(K,cc,rr,"P5")
                val = sum(((z**i*y**j)*a for i,row in enumerate(rows)
                           for j,a in enumerate(row)),P.zero).rem(b2)
                assert len(ugcd([v0,u0,K.one],[val.get((i,),K.zero) for i in range(2)])) == 1
            print("Terminal c, literal third one regular: raw 196/913, 196/291;",
                  "quotients 84/1005, 84/596; joint degree56.",flush=True)
            print("Terminal c, literal third one regular: fields (11,45);",
                  "both ordered pure early cuts.",flush=True)
            return

        C = mul([-one,one],k)
        Q0 = M(mul(mul([-c,one],[-T,one]),C))
        Q1 = lc(C)
        W = det([[a[i] for i in (0,2,3)] for a in (R,mu(k),C)])
        assert [a.degree(T) for a in (Q0,Q1,W)] == [3,2,4]
        old = [Q1.resultant(a) for a in (Q0,W)]
        assert [(a.degree(),int(a.LC)) for a in old] == [(40,222),(64,133)]

        Kc = A.ring.drop(T)
        V0,F0,A0 = [a.drop(T) for a in (v,f,A)]
        assert [a.degree() for a in (V0,F0,A0)] == [5,2,6]
        named = [V0,F0,A0]
        assert all(a.gcd(a.diff(Kc.gens[0])).degree() == 0 for a in named)
        assert all(a.gcd(b).degree() == 0 for i,a in enumerate(named) for b in named[:i])
        def leading(a,j):
            return Kc.from_dict({(i,):v for (k,i),v in a.items() if k==j})

        assert V0.gcd(leading(sc,2)).degree() == F0.gcd(leading(g,2)).degree() == 0
        B0,B1 = [a.exquo(V0**2*F0**2*A0) for a in old]
        assert [(a.degree(),int(a.LC)) for a in (B0,B1)] == [(20,365),(44,159)]
        assert B0.gcd(B1).degree() == 0
        print("Terminal c, literal fourth one regular: raw old 40/222, 64/133;",
              "exactly guarded quotients 20/365, 44/159; gcd degree 0.",flush=True)
        return

    rc = [ev(list(col),T) for col in zip(*RB)]
    r0 = ev(rc,c)
    assert r0.degree(T) == 2
    h = quo(rc)
    assert Lambda(mul([-c,one],h)) == -r0*Lambda([one])
    if fifth_one or fifth_third_one:
        def psi(a):
            return M(mul(mul([-T,one],[-c,one]),a))

        def J(a):
            return [zero]+[v*pow(j+1,-1,p) for j,v in enumerate(a)]

        D0 = [psi(mu(h)),Lambda(mu(h))]
        assert D0[0] == M(mul([-T,one],J(J(h))))-r0*Lambda([one])
        assert [a.degree(T) for a in D0] == [3,3]
        B0 = [(r0.drop(s).resultant(a.drop(s)) if fifth_third_one else r0.resultant(a))
              for a in D0]
        assert [(a.degree(),int(a.LC)) for a in B0] == [(10,578),(10,578)]
        assert B0[0].gcd(B0[1]).degree() == 0

        if fifth_third_one:
            def Phi(a):
                return sum((v*factorial(i) for i,v in enumerate(a)),zero)

            def Dj(a):
                return [sum((v*(factorial(i)//factorial(j))
                             for i,v in enumerate(a) if i>j),zero) for j in range(4)]

            V = [a+b*T for a,b in zip(*H["VB"])]
            Rdiv = [b+(c+T)*d for a,b,d in zip(*RB)]
            fR,fV,fD = map(Phi,(rc,V,Rdiv))
            A = Dj([fR*a-fD*b for a,b in zip(Rdiv,rc)])
            B = Dj([fR*a-fV*b for a,b in zip(V,rc)])
            assert max(a.degree(T) for a in A) == 1
            assert max(b.degree(T) for b in B) == 3
            K = [a+s*b for a,b in zip(A,B)]
            d,n = psi(K),psi([zero]+K)
            G = mul([-n,d],K)
            assert not psi(G)
            W = Lambda(G)
            L = M(mu(G))-s*M(mul([-T,one],G))
            assert (W.degree(s),L.degree(s)) == (2,3)
            N = W.resultant(L)
            assert N.degrees() == (28,9)
            main_old = r0.drop(s).resultant(N)
            zero_old = r0.drop(s).resultant(fR.drop(s))
            assert (main_old.degree(),int(main_old.LC)) == (130,19)
            assert (zero_old.degree(),int(zero_old.LC)) == (8,133)

            var = symbols("cc")
            def as_poly(a):
                return Poly.from_dict({(i,):int(v) for (i,),v in a.items()},var,modulus=p)

            def fields(a,expected):
                ans = as_poly(a).factor_list()[1]
                assert tuple((f.degree(),e) for f,e in ans) == expected
                assert all(f.is_irreducible for f,e in ans)
                return [f.monic() for f,e in ans]

            ugcd = H["univ_gcd"]
            def at_T(E,cc,a,pad):
                ret = [E.zero]*(pad+1)
                for (j,i),v in a.items():
                    ret[j] += E.convert(int(v))*cc**i
                return ret

            def one_terminal(f,norm,pad):
                E = Ext(f)
                cc = E.generator
                coeffs = at_T(E,cc,r0.drop(s),2)
                assert coeffs[2]
                lin = ugcd(coeffs,at_T(E,cc,norm,pad))
                assert len(lin) == 2 and lin[1] == E.one
                tt = -lin[0]

                def val(a):
                    return sum(v*tt**j for j,v in enumerate(at_T(E,cc,a.drop(s),3)))

                return E,cc,tt,val

            def pure_early(E,cc,hh,kk):
                a,b = sum(hh),sum(kk)
                assert a
                q = [a*y-b*x for x,y in zip(hh,kk)]
                assert q[-1] and not sum(q)
                v,u = (q[1]+q[2]+q[3])/q[3],(q[2]+q[3])/q[3]
                Y,y = ring("y",E)
                hull = y*y+y*u+Y.one*v
                z = -y-Y.one*u
                terms = grid(E,cc,[E.one]*5,"P5")
                Q = sum(((z**i*y**j)*a for i,row in enumerate(terms)
                         for j,a in enumerate(row)),Y.zero).rem(hull)
                assert len(ugcd([v,u,E.one],[Q.get((i,),E.zero) for i in range(2)])) == 1

            small_fields = fields(zero_old,((1,1),(1,1),(2,1),(4,1)))
            for f in small_fields:
                E,cc,tt,val = one_terminal(f,fR.drop(s),2)
                assert not val(fR) and val(fV)
                # Alternate projective model frame when Phi(R_T)=0.
                aa = [val(x) for x in Dj(rc)]
                bb = [val(x) for x in Dj([fV*a-fD*b for a,b in zip(Rdiv,V)])]
                rr = H["ResidueRows"](E)
                rr.m = [E.convert(v) for v in m]
                zz = E.zero

                def ps(a):
                    return rr.M(rr.mul(rr.hull(tt,cc),a))

                def lm(a):
                    return rr.M(rr.mul(rr.hull(tt),rr.mu(a)))

                def pf(a):
                    return sum((a[j]*factorial(j) for j in range(len(a))),zz)

                d0,n0 = [ps(a) for a in (aa,bb)],[ps([zz]+a) for a in (aa,bb)]

                def eq(other):
                    r,t = [other(a) for a in (aa,bb)],[other([zz]+a) for a in (aa,bb)]
                    return [x-y for x,y in zip(rr.mul(d0,t),rr.mul(n0,r))]

                f0,f1 = map(eq,(pf,lm))
                assert f0[2] or f1[2]
                assert len(ugcd(f0,f1)) == 1
                pure_early(E,cc,[val(a) for a in h],aa)

            expected = ((1,1),(1,1),(1,4),(1,4),(2,4),(3,1),(3,1),
                        (4,4),(6,1),(7,1),(8,1),(69,1))
            regular,restored = [],[]
            for f in fields(main_old,expected):
                E,cc,tt,val = one_terminal(f,N,28)
                if not val(fR):
                    assert f in small_fields
                    restored.append(f.degree())
                    continue

                def at_s(F,pad):
                    a = [E.zero]*(pad+1)
                    for (i,j,k),v in F.items():
                        a[i] += E.convert(int(v))*tt**j*cc**k
                    return a

                ws,ls = at_s(W,2),at_s(L,3)
                assert ws[2] or ls[3]
                ks = ugcd(ws,ls)
                assert len(ks) == 2 and ks[1] == E.one
                ss = -ks[0]
                pure_early(E,cc,[val(a) for a in h],
                           [val(a)+ss*val(b) for a,b in zip(A,B)])
                regular.append(f.degree())
            assert regular == [1,1,3,3,6,7,8,69] and restored == [1,1,2,4]

            print("Missing actual fifth, third one: exact old caps/leaders",
                  "130/19, 8/133 (Phi restore).",flush=True)
            print("Missing actual fifth, third one: regular fields",
                  tuple(regular),"; restored",tuple(restored),"; all pure early cuts.",flush=True)
            return

        U = [[],[],[]]
        for j in range(4):
            b = [zero]*j+[one]
            U[0].append(psi(mu(b)))
            U[1].append(Lambda(mu(b)))
            U[2].append(psi(mul([-one,one],b)))
        k = cof(U)
        col = [rc,mu(k),mul([-one,one],k)]
        W = [det([[a[j] for j in ix] for a in col]) for ix in ((0,1,2),(0,2,3))]
        assert [a.degree(T) for a in W] == [8,8]
        B = [r0.resultant(a) for a in W]
        assert [(a.degree(),int(a.LC)) for a in B] == [(40,942),(40,661)]
        assert B[0].gcd(B[1]).degree() == 0
        print("Missing actual fifth: proportional cubic old caps/leaders",
              "10/578, 10/578; joint gcd degree 0.",flush=True)
        print("Missing actual fifth, fourth one: old caps/leaders",
              "40/942, 40/661; joint gcd degree 0.",flush=True)
        return

    F = [[],[],[]]
    for j in range(4):
        b = [zero]*j+[one]
        F[0].append(ev(mu(b),c))
        F[1].append(Lambda(mul([-c,one],b)))
        F[2].append(Lambda(mu(b)))
    k = cof(F)
    assert not ev(mu(k),c)
    g = quo(mu(k))
    assert not Lambda(mul([-c,one],k)) and not Lambda(mul([-c,one],g))
    W = cof([h,k,g])
    J = [M(mul(mul([-T,one],[-one,one]),mul([-c,one],a))) for a in (k,g)]
    assert J[0] and J[1]
    assert [a.degree(T) for a in W+J] == [6,6,6,6,3,3]
    A = [r0.resultant(a) for a in W+J]
    receipts = [(a.degree(),int(a.LC)) for a in A]
    assert receipts == [(40,597),(40,49),(40,972),(40,789),(24,695),(22,94)]
    D = A[0]
    for a in A[1:4]:
        D = D.gcd(a)
    assert D.degree() == 34 and D.gcd(A[4]).gcd(A[5]).degree() == 0

    var = symbols("cc")
    d = Poly.from_dict({(i,):int(a) for (i,),a in D.items()},var,modulus=p)
    fields = d.factor_list()[1]
    degs = tuple(f.degree() for f,e in fields)
    assert degs == (1,2,3,4,24) and all(e == 1 and f.is_irreducible for f,e in fields)
    ugcd = H["univ_gcd"]

    for f,_ in fields:
        E = Ext(f.monic())
        cc = E.generator

        def at_c(F):
            a = [E.zero]*(F.degree(T)+1)
            for (i,j),v in F.items():
                a[i] += E.convert(int(v))*cc**j
            return a

        tpoly = at_c(r0)
        assert len(tpoly) == 3 and tpoly[2]
        for a in W:
            tpoly = ugcd(tpoly,at_c(a))
        assert len(tpoly) == 2 and tpoly[1] == E.one
        tt = -tpoly[0]

        def at(F):
            return sum(v*tt**j for j,v in enumerate(at_c(F)))

        hv,kv = [[at(a) for a in row] for row in (h,k)]
        assert any(hv[i]*kv[j]-hv[j]*kv[i] for i in range(4) for j in range(i))
        aa,bb = sum(hv),sum(kv)
        q = [aa*y-bb*x for x,y in zip(hv,kv)]
        assert q[-1]
        q2 = [q[1]+q[2]+q[3],q[2]+q[3],q[3]]
        assert not q[0]+q2[0]

        S,y = ring("y",E)
        v,u = [x/q2[2] for x in q2[:2]]
        early = y*y+y*u+S.one*v
        z = -y-S.one*u
        values = grid(E,cc,[E.one]*5,"P5")
        test = S.zero
        for i,row in enumerate(values):
            for j,b in enumerate(row):
                test += (z**i*y**j)*b
        test = test.rem(early)
        coeffs = [test.get((i,),E.zero) for i in range(2)]
        assert len(ugcd([v,u,E.one],coeffs)) == 1

    print("Missing actual fourth: old pads/leaders",receipts,
          "; old penultimate one joint gcd degree 0.",flush=True)
    print("Missing actual fourth: third one fields",degs,
          "; all ordered early pure cuts coprime.",flush=True)


def terminal_c_zero_eta(H,RB,grid):
    assert __debug__
    p,m = H["p"],H["mom"]
    assert p == 1019 and RB[2][4]
    R,r,c = ring("r c",GF(p))
    zero,one = R.zero,R.one

    def mu(a):
        return [x-y for x,y in zip(
            [zero]+[v*pow(j+1,-1,p) for j,v in enumerate(a)],a+[zero])]

    def two_marks(a):
        return sum(v*(m[j+1]-c*m[j]) for j,v in enumerate(mu(mu(a))))

    Rc = [sum(a*c**i for i,a in enumerate(row)) for row in zip(*RB)]
    R0 = sum(v*r**j for j,v in enumerate(Rc))
    U = Rc[1:]
    for j in range(2,-1,-1):
        U[j] += r*U[j+1]
    N = two_marks(U)
    assert (R0.degree(r),N.degree(r)) == (4,3)
    old = R0.resultant(N)
    assert (old.degree(),int(old.LC)) == (18,42)

    var = symbols("cc")
    def univariate(a):
        return Poly.from_dict({(i,):int(v) for (i,),v in a.items()},var,modulus=p)

    r4 = univariate(Rc[4].drop(r))
    trunc = univariate(two_marks(Rc[:4]).drop(r))
    assert r4.degree() == 2 and r4.gcd(trunc).degree() == 0

    def pe(a,x):
        return sum(v*x**i for i,v in enumerate(a))

    ugcd = H["univ_gcd"]
    factors = univariate(old).factor_list()[1]
    assert tuple((f.degree(),e) for f,e in factors) == ((1,1),(1,1),(2,4),(8,1))
    finite, infinity = [],[]
    for f,e in factors:
        K = Ext(f.monic())
        cc = K.generator

        def at_c(F):
            a = [K.zero]*(F.degree(r)+1)
            for (i,j),v in F.items():
                a[i] += K.convert(int(v))*cc**j
            return a

        A,B = at_c(R0),at_c(N)
        g = ugcd(A,B)
        if f.degree() == 2:
            assert not A[4] and not B[3] and len(g) == 1
            assert r4.rem(f).is_zero and not trunc.rem(f).is_zero
            infinity.append(f.degree())
            continue
        assert A[4] and len(g) == 2 and g[1] == K.one
        rr = -g[0]
        values = [at_c(v)[0] for v in Rc]
        den = pe(values,cc)
        assert den and cc!=rr
        k = [(cc-rr)*pe(at_c(a),rr)/den for a in U]
        Rr = H["ResidueRows"](K)
        Rr.m = [K.convert(v) for v in m]

        def interp(fn,points):
            out = [K.zero]*len(points)
            for i,x in enumerate(points):
                h = Rr.hull(*(points[:i]+points[i+1:]))
                t = fn(x)/pe(h,x)
                out = [a+t*b for a,b in zip(out,h)]
            return out

        P,F,p0,p1 = [grid(K,cc,values,name) for name in ("P5","Fm","p0","p1")]
        def at(row,y):
            return [pe(a,y) for a in row]

        yy = interp(lambda y:padded_z_resultant(K,at(P,y),at(F,y))/(y**4*(y-cc)**8),
                    [K.convert(i) for i in range(1,16) if K.convert(i)!=cc][:13])
        assert yy[12]

        def calibrated(y):
            A,B = at(p0,y),at(p1,y)
            return padded_z_resultant(K,at(F,y),
                                     [a*cc**2*pe(k,y)+b*y*y for a,b in zip(A,B)])

        Kc = interp(calibrated,[K.convert(i) for i in range(23)])
        assert len(ugcd(yy,Kc)) == 1
        finite.append(f.degree())
    assert finite == [1,1,8] and infinity == [2]
    print("Terminal c, zero eta: old pad/lead 18/42; constant D absent.",flush=True)
    print("Terminal c, zero eta: finite r fields",tuple(finite),
          "; reciprocal restore",tuple(infinity),"; all calibrated early cuts.",flush=True)


def terminal_c_old_poles():
    assert __debug__
    O,c=ring("c",gf)
    R=[sum(a*c**i for i,a in enumerate(row))for row in zip(*RB)]
    V=[a+b*c for a,b in zip(*VB)]
    old=[sum(a*c**i for i,a in enumerate(V)),
         sum(a*factorial(i)for i,a in enumerate(R)),sum(R)]
    assert [a.degree()for a in old]==[5,2,2]
    var=symbols("c")
    ugcd=H["univ_gcd"]
    sigma=[]
    for a,wanted in zip(old,((1,1,3),(1,1),(1,1))):
        F=Poly.from_dict({(i,):int(a)for (i,),a in a.items()},var,modulus=p)
        fields=F.factor_list()[1]
        assert tuple(h.degree()for h,e in fields)==wanted
        assert all(e==1 and h.is_irreducible for h,e in fields)
        for h,_ in fields:
            K=Ext(h.monic())
            cc=K.generator
            rr=model(K,cc)
            rows={name:grid(K,cc,rr,name)for name in ("P5","Fm","p0","p1")}
            rk=H["ResidueRows"](K)
            rk.m=[K.convert(a)for a in H["mom"]]
            Y,y=ring("y",K)
            one,zero=Y.one,Y.zero
            C=one*cc

            pts=[K.convert(i)for i in range(1,16)if K.convert(i)!=cc][:13]
            ys=[K.zero]*13
            for i,x in enumerate(pts):
                A=rk.hull(*(pts[:i]+pts[i+1:]))
                P,F=[[rk.ev(row,x)for row in rows[n]]for n in ("P5","Fm")]
                t=padded_z_resultant(K,P,F)/(x**4*(x-cc)**8*rk.ev(A,x))
                ys=[a+t*b for a,b in zip(ys,A)]
            assert ys[12]
            ys=[a/ys[12]for a in ys]
            Q=sum((y**i*a for i,a in enumerate(ys)),zero)

            def reduce(a):
                return a.rem(Q)

            def co(a):
                return [a.get((i,),K.zero)for i in range(a.degree()+1)] if a else []

            def inv(a):
                h,j=Q,reduce(a)
                v,u=zero,one
                while j:
                    i=j.LC.inverse()
                    j,u=j*i,u*i
                    q,r=h.div(j)
                    h,j=j,r
                    v,u=u,v-q*u
                assert h.degree()==0
                return reduce(v*h.LC.inverse())

            def coeffs(name):
                return [sum((y**j*a for j,a in enumerate(row)),zero)for row in rows[name]]

            P=coeffs("P5")
            f0,f1,f2=coeffs("Fm")
            while len(P)>2:
                a=P[-1]
                P=[reduce(f2*v)for v in P[:-1]]
                P[-2]=reduce(P[-2]-a*f0)
                P[-1]=reduce(P[-1]-a*f1)
            assert len(ugcd(ys,co(P[1])))==1
            z=reduce(-P[0]*inv(P[1]))
            RY=H["ResidueRows"](Y)
            RY.m=[one*K.convert(a)for a in H["mom"]]
            p0,p1=[reduce(RY.ev(coeffs(name),z))for name in ("p0","p1")]
            d,ny,nz=[reduce(a)for a in (C*C*p0*(y-C)**2,-y*y*p1*(y-C)**2,-p0*p1)]
            J=homogeneous_terminal_cut(RY,C,y,z,C,d,ny,nz,one*rk.ev(rr,cc),
                                       reduce=reduce)
            assert len(ugcd(ys,co(J)))==1
        sigma.append(wanted)

    print("Terminal c old poles V_c(c), Phi(R_c), R_c(1): residue fields",
          *sigma,"; all genuine terminal J cuts coprime.",flush=True)


if __name__=="__main__":
    if not argv[1:]:
        finite_old()
    elif argv[1:]==["--terminal-c-penultimate-one"]:
        terminal_c_penultimate_one()
    elif argv[1:]==["--literal-second-one"]:
        literal_second_one()
    elif argv[1:]==["--literal-missing-fourth"]:
        literal_missing_middle(H,RB,grid)
    elif argv[1:]==["--literal-missing-fifth-fourth-one"]:
        literal_missing_middle(H,RB,grid,fifth_one=True)
    elif argv[1:]==["--literal-missing-fifth-third-one"]:
        literal_missing_middle(H,RB,grid,fifth_third_one=True)
    elif argv[1:]==["--terminal-c-zero-eta"]:
        terminal_c_zero_eta(H,RB,grid)
    elif argv[1:]==["--terminal-c-old-poles"]:
        terminal_c_old_poles()
    elif argv[1:]==["--terminal-c-fourth-one-regular"]:
        literal_missing_middle(H,RB,grid,terminal_v_regular=True)
    elif argv[1:]==["--terminal-c-third-one-regular"]:
        literal_missing_middle(H,RB,grid,terminal_w_regular=True)
    else:
        raise SystemExit("Optional modes: --terminal-c-penultimate-one, --literal-second-one, --literal-missing-fourth, --literal-missing-fifth-fourth-one, --literal-missing-fifth-third-one, --terminal-c-zero-eta, --terminal-c-old-poles, --terminal-c-fourth-one-regular, --terminal-c-third-one-regular")
