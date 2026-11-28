"""Complete residue census for pure L5 with physical silence 4–7."""
from project_middle import project
from middle_model import middle
from field_helpers import mod2,uni,factors,read,extend,alternant
from flint import nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import product,combinations
from collections import Counter
from time import monotonic

def check(front,rear,p,T):
    Z=project(front,rear)
    F,N,Q4,G,carry,unused=middle(front,rear)
    C=nmod_mpoly_ctx.get(('gamma','u','s'),p,ordering='lex')
    md=lambda A:mod2(A,p,T,C)
    gm=uni(md(Z),p)
    assert gm.degree()==Z.degrees()[1] and gm[0]!=0
    F,N,J,G,a0,b0,q0,q1=map(md,(F,N,Q4,G,*carry))
    tally=Counter()
    ng=len(factors(gm))
    for f,e in factors(gm):
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K); g=K.gen(); z=K(0)
        rdu=lambda P:read(K,W,P,1,g,z,z)
        rds=lambda P:read(K,W,P,2,g,z,z)
        val=lambda P:rds(P)[0]
        F0,N0=map(rdu,(F,N))
        u0=F0.gcd(N0)
        j0=rds(J)
        assert [v.degree() for v in (F0,N0,j0)]==[4 if rear=='star' else 7,8,3]
        for h,m in factors(u0):
            E,U,i,u=extend(K,W,h)
            gg=i(g); zz=E(0)
            a,b,Q0,Q1=[i(val(T)) for T in (a0,b0,q0,q1)]
            a*=gg;b*=gg
            x=1-gg;c=x-gg*u
            d=x-gg*(2-u) if rear=='star' else x-2*gg*u
            J4=U([i(z) for z in j0.coeffs()])
            G4=read(E,U,G,2,gg,u,zz)
            A=J4.gcd(G4)
            B=J4
            for sub in combinations((a,b,d,c,x),4):
                D=alternant(E,U,sub,gg*U.gen(),Q0,Q1)
                B=B.gcd(D)
                if B.degree()==0:break
            assert A==B==1
            tally[(u0.degree(),h.degree())]+=1
    n=sum(tally.values())
    print(front,rear,'full gamma fields',[(q.degree(),e) for q,e in factors(gm)],
          '; all',n,'complete gap fields exclude silent4 and ordinary-fourth 5–7',flush=True)
    return ng,n

if __name__=='__main__':
    t=monotonic()
    p,T=1009,285
    assert (2*T*T-1)%p==0 and (4*T)%p!=0
    counts=[check(*md,p,T) for md in product(('star','arithmetic'),repeat=2)]
    assert counts==[(4,6),(9,9),(4,7),(8,8)]
    print('all four front/rear modes, 25 complete diagonal factors and 30 gap fields;',
          f'physical silence 4–7 excluded ({monotonic()-t:.3f}s)',flush=True)
