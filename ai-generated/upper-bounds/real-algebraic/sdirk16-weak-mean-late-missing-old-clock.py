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

def terminal_cut(K,c,y,z,T,d,ny,nz):
    one=K.one
    R=H["ResidueRows"](K)
    R.m=[K.convert(m)for m in H["mom"]]
    assert d*ny*nz
    u=d*R.ev(R.mu([-c,one]),y)+ny*c*c*K.convert(pow(2,-1,p))
    v=d*R.ev(R.mu([c,-(c+one),one]),y)-ny*c*c*(3-c)*K.convert(pow(6,-1,p))
    L=(one-c)*v-u
    N=(2-3*c)*v-c*u
    assert L
    a=N/L
    sites=[y,z,c,one]
    known=sites+[a]
    for j,x in enumerate(known):
        assert all(x-r for r in known[:j])
    B5=R.mul(R.hull(*sites),[-N,L])
    lam,eta=R.M(B5),R.M([K.zero]+B5)
    assert lam
    last=eta/lam
    assert all(last-x for x in known)
    B6=R.mul(B5,[-eta,lam])
    if T!=c:
        V=R.ev(B6,T)
    else:
        Q=R.mul([-N,L],[-eta,lam])
        dy,dz,dc=[R.M(R.mul(R.hull(*(sites[:i]+sites[i+1:])),Q))for i in range(3)]
        Rc=R.ev(model(K,T),c)
        Deriv=prod(c-x for x in (y,z,one))*(L*c-N)*(lam*c-eta)
        V=(d*(z-y)*dc-ny*(z-c)*dy-nz*(c-y)*dz)*Rc-d*(z-y)*Deriv
    return V*(z-one)*(L*y-N)*(L*z-N)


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

    def small_res(K,A,B):
        zero=K.zero
        M=[[zero]*j+C+[zero]*(n-1-j)for C,n in ((A,2),(B,5))for j in range(n)]
        s=K.one
        for i in range(7):
            j=next((j for j in range(i,7)if M[j][i]),-1)
            if j<0:
                return zero
            if i!=j:
                M[i],M[j]=M[j],M[i]
                s=-s
            d=M[i][i]
            s*=d
            u=d.inverse()
            for j in range(i+1,7):
                v=M[j][i]*u
                if v:
                    for k in range(i+1,7):
                        M[j][k]-=v*M[i][k]
        return s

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
            v=small_res(K,*actual_zrows(data,u))/(u**4*(u-cc)**8)
            v/=prod((u-x for x in nodes if x!=u),start=K.one)
            g=[a+v*b for a,b in zip(g,B)]
        assert g[12] and len(H["univ_gcd"](kk,g))==1
        ds.append(f.degree())

    print("Old pads 276/156, leading residues 246/125; Delta degree 10.",flush=True)
    print("Restored ordered fibres: first infinity",by_kind[0],
          "second pivot",by_kind[1],"terminal own",by_kind[2],"Delta",ds,flush=True)


if __name__=="__main__":
    if not argv[1:]:
        finite_old()
    elif argv[1:]==["--terminal-c-penultimate-one"]:
        terminal_c_penultimate_one()
    else:
        raise SystemExit("Optional mode: --terminal-c-penultimate-one")
