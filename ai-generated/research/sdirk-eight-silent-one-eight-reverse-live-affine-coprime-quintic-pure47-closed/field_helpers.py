"""Complete finite support and divided five-peg determinant."""
from pure5_model import L2,L3,L4,L5
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import permutations
from functools import reduce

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
