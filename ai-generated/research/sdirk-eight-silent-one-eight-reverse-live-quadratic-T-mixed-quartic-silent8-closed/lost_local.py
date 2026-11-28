from lost import *
from residue_tools import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,extend,read
from itertools import combinations
from collections import Counter

def poly_eval(P,X):
    a=X*0
    for v in reversed(P.coeffs()):a=a*X+v
    return a

def lost_one(front,p,t0,u0):
    G0,rows=lost(front)
    G=uni(G0,p,t0,u0)
    assert G.degree()==7
    out=Counter()
    M=setup(front)
    A,B,ha,hb,a,b,c,x,d,k,H=M[0]
    for f,e in factors(G):
        assert e==1
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(K)
        g=K.gen();Y=P.gen()
        get=lambda A:read(A,K,P,K(t0),K(u0),g,K(0),4)
        aa,bb,hha,hhb,a0,b0,c0,x0,k0=[get(v)[0] for v in (A,B,ha,hb,a,b,c,x,k)]
        ha0=get(H)
        al,ar,zl,zr=[get(v)[0] for v in rows]
        assert ar!=0 or zr!=0
        theta=-al/ar if ar!=0 else -zl/zr
        assert al+ar*theta==zl+zr*theta==0
        nn=(a0,b0,c0,x0)
        L=P([mod(v,p) for v in L4])
        S=P([mod(v,p) for v in L3])+theta*L
        T=(b0-Y)*S(a0)/hha+(Y-a0)*S(b0)/hhb
        E2=(Y-a0)*(Y-b0)
        assert all(a!=b for a,b in combinations(nn,2)) and all(S(w)!=0 for w in nn)
        R=[]
        for J in (T*T,2*T*E2,E2*E2):
            Z=P(0)
            for i,w in enumerate(nn):
                proj=P(1)
                for j,v in enumerate(nn):
                    if j!=i:proj*=((Y-v)/(w-v))
                Z-=(J(w)*L(w)/S(w))*proj
            Dp=J*L+S*Z
            assert all(Dp(w)==0 for w in nn)
            R.append(Dp)
        Hgap=P([k0*E2(x0)*J.derivative()(c0)-2*E2(c0)*J.derivative()(x0) for J in R])
        assert Hgap.degree()==2
        for z,m in factors(Hgap):
            M,Q,inj,v=extend(K,P,z)
            Bs=[Q([inj(c) for c in a.coeffs()]) for a in R]
            QX=Q.gen();gi=inj(g)
            DD=Bs[0]+v*Bs[1]+v*v*Bs[2]
            S1=Q([inj(c) for c in S.coeffs()])
            T1=Q([inj(c) for c in T.coeffs()])+v*Q([inj(c) for c in E2.coeffs()])
            ai,bi,ci,xi,A1,B1=map(inj,(a0,b0,c0,x0,aa,bb))
            H1=Q([inj(c) for c in ha0.coeffs()])
            Ephys=(QX-ai)*(QX-bi)*(QX-ci)*(QX-xi)
            Kq,rem=divmod(DD,Ephys);assert not rem
            H4,rem=divmod((bi-ai)*poly_eval(S1,gi*QX)-poly_eval(T1,gi*QX)*H1,(QX-A1)*(QX-B1))
            assert not rem
            Kq=poly_eval(Kq,gi*QX)
            W=H4.gcd(Kq)
            assert H4.degree()==3 and Kq.degree()==4 and W==1
            assert v!=0
            out[f.degree(),z.degree()]+=1
    print(front,t0,'lost ranks ledger',out,flush=True)
    return out
