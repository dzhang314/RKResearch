from zero_model import *
from residue_tools import mod,factors,read,extend
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import permutations
from collections import Counter

def uni(A,p,t,u):
    oo=[0]*(A.degrees()[2]+1)
    for (i,j,k,r,s),v in A.to_dict().items():
        assert not (r or s)
        oo[k]=(oo[k]+mod(v,p)*pow(t,i,p)*pow(u,j,p))%p
    return nmod_poly(oo,p)

def poly_comp(F,X):
    v=X*0
    for q in reversed(F.coeffs()):v=v*X+q
    return v

def read_W(F,P):
    val=[0]*F.degree()
    for n in range(1,F.degree()+1):
        for j in range(n):val[n-1-j]+=F[n]/(j+1)
    return P(val)

def fifth_gate(K,P,G,rho,qs,Dstar,s0,A,B,m,ha,hb,hs):
    Y=P.gen()
    QY=poly_comp(qs,G*Y)
    ww=poly_comp(read_W(Dstar,P),G*Y)
    Delta=G*(B-A)
    hv=Delta*(G*Y-rho)*QY/44100
    def mom(Y,H,D):
        return ((Y-1)*D-2*H,(Y*Y/2-Y)*D-2*H,(Y**3/3-Y*Y)*D-4*H/3)
    M0,M1,M2=mom(s0,hs,K(1))
    pa=(B*M0-M1)/(B-A);pb=M0-pa
    assert pa*A*A+pb*B*B==M2
    def vals(X,h,Ax,Cx):return (h,X*h,h+Ax,X**3-X**4/4+2*h+Cx)
    rows=[
        vals(A,ha,K(0),K(0)),
        vals(B,hb,m*ha,m*A**3),
        vals(s0,hs,pa*ha+pb*hb,pa*A**3+pb*B**3)
    ]
    nodes=(A,B,s0);hs=(ha,hb,hs)
    E3=(Y-A)*(Y-B)*(Y-s0)
    I=P(0)
    for i,x in enumerate(nodes):
        G0=P(1)
        for j,rr in enumerate(nodes):
            if i!=j:G0*= (Y-rr)/(x-rr)
        I+=hs[i]*G0
    cF=Y**3-E3
    assert cF.degree()<=2 and I.degree()<=2
    M=mom(Y,hv,ww)
    f=lambda C:sum(C[j]*M[j] for j in range(3))
    row=[hv,Y*hv,hv+f(I),(Y**3-Y**4/4)*ww+2*hv+f(cF)]
    out=P(0)
    for e in permutations(range(4)):
        sg=(-1)**sum(e[i]>e[j] for i in range(4) for j in range(i+1,4))
        out+=sg*rows[0][e[0]]*rows[1][e[1]]*rows[2][e[2]]*row[e[3]]
    out,r=divmod(out,E3)
    assert not r
    return out

def run(front,p,t0,u0):
    main,H,Q0,gs=model(front)
    N=uni(main,p,t0,u0)
    assert N.degree()==main.degrees()[2]==9
    outs=Counter()
    fs=factors(N)
    assert sum(f.degree()*e for f,e in fs)==9
    for f,fe in fs:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(K)
        G=K.gen()
        get=lambda a:read(a,K,P,K(t0),K(u0),G,K(0),4)
        A,B,m,ha,hb,a,b,c,x,d,k=[get(q)[0] for q in gs[:-1]]
        S4=P([mod(x,p) for x in L4]);S5=P([mod(x,p) for x in L5])
        E=tuple([a,b,c,x]);Qs=get(Q0);Y=P.gen()
        h4=get(gs[-1])
        assert G != 0 and ha != 0 and hb != 0 and Qs.degree()==1
        assert all(m!=n for i,m in enumerate(E) for n in E[i+1:]) and all(S4(z) != 0 and Qs(z) != 0 for z in E)
        h4p=get(H)
        assert h4p.degree()==2
        assert sum(j.degree()*e for j,e in factors(h4p))==2
        for j,je in factors(h4p):
            U,V,ip,s=extend(K,P,j)
            G0=ip(G);Y=V.gen()
            A,B,m,ha,hb=[ip(z) for z in [get(q)[0] for q in gs[:5]]]
            a,b,c,x,d,k=[ip(z) for z in [get(q)[0] for q in gs[5:-1]]]
            q=G0*s
            hs=V([ip(z) for z in h4.coeffs()])(s)
            E=(a,b,c,x)
            S4=V([mod(z,p) for z in L4]);S5=V([mod(z,p) for z in L5])
            QQ=V([ip(z) for z in get(Q0).coeffs()])
            Z=QQ**2*S5
            E4=V(1);R0=V(0);R1=V(0)
            for i,h in enumerate(E):
                poly=V(1);E4*=Y-h
                for ni,r in enumerate(E):
                    if i!=ni:poly*=(Y-r)/(h-r)
                w=-Z(h)/S4(h)
                R0+=h*w*poly;R1-=w*poly
            D0=Y*Z+S4*R0
            D1=-Z+S4*R1
            T=S4*E4
            assert T(q) != 0
            D0-=D0(q)/T(q)*T;D1-=D1(q)/T(q)*T
            assert all(D0(h)==D1(h)==0 for h in (*E,q))
            h00,h01=[D.derivative()(c) for D in (D0,D1)]
            j00,j01=[D.derivative()(x) for D in (D0,D1)]
            Tt=k*QQ(x)*(x-Y)*(h00+h01*Y)-2*QQ(c)*(c-Y)*(j00+j01*Y)
            assert Tt.degree()==2
            assert sum(r.degree()*e for r,e in factors(Tt))==2
            for r,re in factors(Tt):
                K0,P0,emb,rho=extend(U,V,r)
                z=P0.gen()
                dd=[P0([emb(w) for w in A.coeffs()]) for A in (D0,D1)]
                Dstar=dd[0]+rho*dd[1]
                qs=P0([emb(w) for w in QQ.coeffs()])
                SS,gg=emb(s),emb(G0)
                X=gg*z
                E5=P0(1)
                for w in (a,b,c,x,q):E5*=z-emb(w)
                Miss,rem=divmod(Dstar,E5);assert not rem
                A1,B1,m1,H1,H2,H3=[emb(v) for v in (A,B,m,ha,hb,hs)]
                F5=fifth_gate(K0,P0,gg,rho,qs,Dstar,SS,A1,B1,m1,H1,H2,H3)
                y=poly_comp(Miss,X)
                gcd=F5.gcd(y)
                outs['fifth',f.degree(),j.degree(),r.degree(),y.degree(),F5.degree(),gcd.degree()]+=1
                assert y.degree()==3 and F5.degree()<=8 and gcd.degree()==0
    print(front,t0,'gamma full factors',[(f.degree(),e) for f,e in fs],'all local fields:',outs,flush=True)
    return outs

if __name__=='__main__':
    tt=monotonic()
    p=1031
    tx=nmod_poly([0,1],p)
    U=tx**3-4*tx**2-tx+2
    # Irreducible cubic over Q by the rational-root test; hence it is
    # linearly disjoint from Q(sqrt(2)). Check the selected p-adic places.
    assert all(z**3-4*z*z-z+2 for z in (-2,-1,1,2))
    assert U(316)==0 and U.derivative()(316)!=0
    assert 2*279**2%p==2*752**2%p==1 and 279+752==p
    for f,expected in (('star',(4,4)),('arithmetic',(11,14))):
        for t0,n in zip((279,752),expected):
            assert sum(run(f,p,t0,316).values())==n
    print('All zero-adjacent-cubic shared quintic fibers excluded; elapsed',monotonic()-tt,flush=True)
