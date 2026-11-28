from pure5_model import *
from pure5_project import project
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from itertools import permutations,product
from functools import reduce
from time import monotonic

def factors(P):
    u,ff=P.factor()
    o=P**0*u
    for q,e in ff:o*=q**e
    assert o==P
    return ff

def mod(q,p):return int(q.p)*pow(int(q.q),-1,p)%p

def mod2(A,p,T,C):
    v={}
    for (i,*e),q in A.to_dict().items():
        e=tuple(e)
        v[e]=(v.get(e,0)+pow(T,i,p)*mod(q,p))%p
    return C.from_dict(v)

def uni(A,p):
    assert A.degrees()[1:]==(0,0)
    d=A.to_dict()
    return nmod_poly([int(d.get((i,0,0),0)) for i in range(A.degrees()[0]+1)],p)

def read(K,W,P,j,*a):
    out=[K(0)]*(P.degrees()[j]+1)
    for e,c in P.to_dict().items():
        z=K(int(c))
        for i,k in enumerate(e):
            if i!=j:z*=a[i]**k
        out[e[j]]+=z
    return W(out)

def extend(K,W,P):
    m=P.degree()
    if m==1:return K,W,lambda x:x,-P[0]/P[1]
    p,n=K.characteristic(),K.degree()
    B=fmpz_mod_poly_ctx(p).random_element(degree=n*m,monic=True,irreducible=True)
    E=fq_default_ctx(modulus=B,var='u')
    U=fq_default_poly_ctx(E)
    M=U([int(a) for a in K.modulus().coeffs()])
    rr=M.roots(multiplicities=False)
    assert len(rr)==n
    k=rr[0]
    def inject(a):
        return U([int(c) for c in a.to_list()])(k)
    P1=U([inject(c) for c in P.coeffs()])
    ur=P1.roots(multiplicities=False)
    assert len(ur)==m
    return E,U,inject,ur[0]

def monic_cofactor(W,Q0,Q1):
    # This polynomial has B(ell5,P)=Q^2, with B convention in the paper.
    return (-30*Q1**2*W(list(L2)) -140*(2*Q0*Q1+Q1**2)*W(list(L3))
            -(630*(Q0+Q1/2)**2+40*Q1**2)*W(list(L4)))

def hrow(V,h,N):
    # Complete homogeneous polynomials on actual prospective nodes; even
    # coincident residues use the exact polynomial divided-difference value.
    ans=[V(1)]+[V(0)]*N
    for c in h:
        for j in range(1,N+1):ans[j]+=c*ans[j-1]
    return ans

def det(M,zero,one):
    i=len(M)
    return sum(((-1)**sum(P[a]>P[b] for a in range(i) for b in range(a+1,i))*
                reduce(lambda x,y:x*y,(M[j][k] for j,k in enumerate(P)),one)
                for P in permutations(range(i))),zero)

def alternant(K,W,four,v,Q0,Q1):
    X=W.gen(); F=W(list(L5))
    values=[F,X*F,X**2*F,monic_cofactor(W,Q0,Q1),X**3*F]
    rows=[]
    for i in range(4):
        hj=hrow(K,four[:i+1],8-i)
        rows.append([sum((h*f[j+i] for j,h in enumerate(hj)),K(0)) for f in values])
    b=hrow(W,[*map(W,four),v],4)
    last=[sum((h*f[j+4] for j,h in enumerate(b)),W(0)) for f in values]
    out=W(0)
    for j,v in enumerate(last):
        out+=v*((-1)**j*det([row[:j]+row[j+1:] for row in rows],K(0),K(1)))
    return out

def scan(front,rear,slot,p,T):
    V=project(front,rear,slot)
    F,G,Q4,guards,vs=model(front,rear,slot)
    D=nmod_mpoly_ctx.get(('gamma','u','s'),p,ordering='lex')
    md=lambda A:mod2(A,p,T,D)
    rm=uni(md(V),p)
    assert rm.degree()==V.degrees()[1] and rm[0]!=0
    need=list(map(md,(F,G,Q4,*vs,*guards)))
    F,G,Q4,A,B,Q0,Q1,*guards=need
    f0=factors(rm)
    count=Counter(); bad=[]
    for f,e in f0:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K); g=K.gen(); z=K(0)
        ru=lambda x:read(K,W,x,1,g,z,z)
        rs=lambda x:read(K,W,x,2,g,z,z)
        val=lambda x:ru(x)[0]
        f_,g_=map(ru,(F,G)); h=rs(Q4)
        g0=f_.gcd(g_)
        count['u',f_.degree(),g_.degree(),h.degree(),g0.degree()]+=1
        assert [P.degree() for P in (f_,g_,h)]==[4 if rear=='star' else 7,4,3]
        assert g0.degree()>=1
        for u_,j in factors(g0):
            E,U,inj,u=extend(K,W,u_)
            gg=inj(g); aa,ab,qq0,qq1=map(lambda x:inj(val(x)),(A,B,Q0,Q1))
            a,b=gg*aa,gg*ab; x=1-gg; c=x-gg*u
            d=x-gg*(2-u) if rear=='star' else x-2*gg*u
            fixed=[b if slot==2 else a,d,c,x]
            result=alternant(E,U,fixed,gg*U.gen(),qq0,qq1)
            J=U([inj(v) for v in h.coeffs()])
            q=J.gcd(result)
            count['s',f.degree(),u_.degree(),q.degree()]+=1
            assert q==1
    total=sum(v for k,v in count.items() if k[0]=='s')
    print(front,rear,slot,p,'complete gamma factors',[(q.degree(),e) for q,e in f0],
          'all',total,'gap fields have full fourth cubic coprime to five-peg alternant',flush=True)
    return len(f0),total

if __name__=='__main__':
    st=monotonic()
    p,T=1009,285
    assert (2*T*T-1)%p==0 and (4*T)%p!=0
    counts=[scan(*md,p,T) for md in product(('star','arithmetic'),('star','arithmetic'),(2,3))]
    assert counts==[(2,4),(3,3),(7,7),(9,9),(4,7),(5,9),(7,7),(6,6)]
    print('all 8 pure quintic affine-coprime literal orientations:',sum(i for i,j in counts),
          'complete gamma factors and',sum(j for i,j in counts),'complete gap fields;',
          f'elapsed {monotonic()-st:.3f}s',flush=True)
