from residue import *
from project import project
from fifth import attempt
from time import monotonic
from collections import Counter

def extend(K,W,P):
    m=P.degree()
    if m==1:return K,W,lambda x:x,-P[0]/P[1]
    n=K.degree()
    B=fmpz_mod_poly_ctx(p).random_element(degree=n*m,monic=True,irreducible=True)
    E=fq_default_ctx(modulus=B,var='k')
    V=fq_default_poly_ctx(E)
    g=V([int(a) for a in K.modulus().coeffs()]).roots(multiplicities=False)
    assert len(g)==n
    x=g[0]
    def enj(a):
        return V([int(b) for b in a.to_list()])(x)
    U=V([enj(a) for a in P.coeffs()])
    rr=U.roots(multiplicities=False)
    assert len(rr)==m
    return E,V,enj,rr[0]

def independent_padded(K,P,Q):
    a=[P[i] for i in range(3,-1,-1)]
    b=[Q[i] for i in range(4,-1,-1)]
    z=K(0)
    A=[[z]*j+a+[z]*(3-j) for j in range(4)]
    A.extend([z]*j+b+[z]*(2-j) for j in range(3))
    out=K(1)
    for i in range(7):
        j=next((q for q in range(i,7) if A[q][i]!=0),None)
        if j is None:return z
        if j!=i:
            A[i],A[j]=A[j],A[i]
            out=-out
        pivot=A[i][i]
        out*=pivot
        for j in range(i+1,7):
            scale=A[j][i]/pivot
            for k in range(i+1,7):A[j][k]-=scale*A[i][k]
    return out

def check(front,slot):
    X=nmod_mpoly_ctx.get(('aG','r','s'),p,ordering='lex')
    md0=lambda A:md(A,p,T0,U0,X)
    R,F,C,guards=model(front,slot)
    Z,Xg=project(front,slot)
    rd,raw=map(md0,(Z,R)); cguards=list(map(md0,[*guards,Xg]))
    Q,S,T=map(md0,(C[3],C[0],C[2]))
    D=md0(C[4])
    cf=list(map(md0,F))
    gauss=nmod_poly([mod(Q0,p) for Q0 in L4],p)
    seen=Counter()
    assert sorted((f.degree(),e) for f,e in factors(gauss))==[(1,1),(1,1),(2,1)]
    for f,e in factors(gauss):
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f.coeffs()]),var='G')
        W=fq_default_poly_ctx(K); g=K.gen(); z=K(0)
        rr=lambda A:read(K,W,A,1,g,z,z)
        facts=rr(rd); original=rr(raw)
        assert facts.degree()==10 and original.degree()==23
        # Independent degree-23 padded projection check at 24 distinct scalar nodes.
        for v in range(24):
            jv,dv=[read(K,W,b,2,g,K(v),z) for b in (Q,D)]
            assert independent_padded(K,jv,dv)==original(v)
        gh=list(map(rr,cguards))
        assert [x.degree() for x in gh[:2]]==[1,2] and gh[0].gcd(gh[1])==1
        assert all(facts.gcd(q)==1 for q in gh)
        for f0,i in factors(facts):
            E,U,inj,r=extend(K,W,f0)
            aG=inj(g)
            rr0=lambda P:read(E,U,P,2,aG,r,E(0))
            J,D0=map(rr0,(Q,D)); ss=J.gcd(D0)
            assert J.degree()==3 and D0.degree()==4
            seen['s',ss.degree()]+=1
            for f1,j in factors(ss):
                L,V,inn,s=extend(E,U,f1)
                wG,wr=inn(aG),inn(r)
                rs=lambda P:read(L,V,P,2,wG,wr,L(0))
                xx=list(map(rs,cf))
                gamma,a,b,ha,hb,H4,x,c,F,k=xx
                t0=[z[0] for z in (gamma,a,b,ha,hb,x,c,F,k)]
                gg,a,b,ha,hb,x,c,ff,kk=t0
                aA=rs(cguards[0])[0]
                out=attempt(L,V,gg,a,b,ha,hb,H4,x,c,ff,wG,wr,s,aA,
                            rs(S),rs(T),T0,front)
                seen['test',out]+=1
                assert out==('degree5',0,3,3)
    count=sum(v for k,v in seen.items() if k[0]=='s')
    assert seen==Counter({('s',1):count,('test',('degree5',0,3,3)):count})
    print(front,slot,'all three complete Gauss fields, full r23 / guarded r10; all',count,
          'r and actual fourth fibers pass the actual fifth triple gcd',flush=True)
    return count

if __name__=='__main__':
    ts=monotonic()
    from flint import fmpz
    assert fmpz(p).is_prime() and (2*T0*T0-1)%p==0 and 4*T0%p!=0
    A=P([2,-1,-4,1])
    assert [(f.degree(),e) for f,e in A.factor()[1]]==[(3,1)]
    A0=nmod_poly([2,-1%p,-4%p,1],p)
    assert A0(U0)==0 and A0.derivative()(U0)!=0
    counts=[check(*mode) for mode in product(('star','arithmetic'),(2,3))]
    assert counts==[8,6,9,6]
    print('All four true silent8 one-early-Gauss fronts/slots excluded;',
          sum(counts),'complete r/actual-fourth fibers;',
          f'elapsed {monotonic()-ts:.3f}s',flush=True)
