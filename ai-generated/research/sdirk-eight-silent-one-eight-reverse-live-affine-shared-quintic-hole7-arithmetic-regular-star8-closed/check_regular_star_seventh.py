"""Regular arithmetic actual hole seven, ordinary star eighth, exact replay."""
from first5_model import model
from first5_projection import project,mod2
from literal_sixth_star import verify_star
from flint import fmpq_poly,fmpz,nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import reduce
from collections import Counter
from time import monotonic

P,T0,XI0=1129,926,580

def factors(Q):
    u,f=Q.factor()
    Z=Q**0*u
    for a,e in f:
        Z*=a**e
    assert Z==Q
    return f

def substitute(Q):
    rg=nmod_poly([1,-XI0%P],P)
    gg=nmod_poly([0,1],P)
    rp=[rg**i for i in range(Q.degrees()[0]+1)]
    gp=[gg**i for i in range(Q.degrees()[1]+1)]
    ans=nmod_poly([],P)
    for (i,j,k,l),a in Q.to_dict().items():
        assert k==l==0
        ans+=int(a)*rp[i]*gp[j]
    return ans

def read(K,W,A,index,*fixed):
    z=[K(0)]*(A.degrees()[index]+1)
    for e,q in A.to_dict().items():
        term=K(int(q))
        for j,k in enumerate(e):
            if j!=index:
                term*=fixed[j]**k
        z[e[index]]+=term
    return W(z)

def coeffsH(K,r,nA,nB):
    L=[1,2*r-1,6*r*r-6*r+1,20*r**3-30*r**2+12*r-1]
    c=[[1,0,0,0],[-1,2,0,0],[1,-6,6,0],[-1,12,-30,20]]
    k=[sum(((2*j+1)*L[j]*c[j][i] for j in range(4)),K(0)) for i in range(4)]+[K(0)]
    return [nA*a+nB*b for a,b in zip([1,-20,90,-140,70],k)]

def inspect():
    assert fmpz(P).is_prime()
    C=fmpq_poly([-6,18,-9,1])
    assert [(q.degree(),e) for q,e in C.factor()[1]]==[(3,1)]
    xx=nmod_poly([-6%P,18,-9%P,1],P)
    tt=nmod_poly([-1%P,0,2],P)
    assert xx(XI0)==0 and xx.derivative()(XI0)!=0
    assert tt(T0)==0 and tt.derivative()(T0)!=0

    ctx=nmod_mpoly_ctx.get(('r','gamma','s','y'),P,ordering='lex')
    md=lambda A:mod2(A,P,T0,ctx)
    q,rows,G=model()
    S,A,N=project()
    Q4=md(q)
    Q5,F5,AA,TT=map(md,rows)
    DL,nA,nB,DS,LR,HR,J,RA,RT=map(md,G)
    Sm,Am,Nm=map(md,(S,A,N))
    assert [p.degrees()[3] for p in (Q5,F5,AA,TT)]==[2,2,2,2]
    assert Q4.degrees()[2]==2 and Am.degrees()[2]==9
    assert Q4.resultant(Am,2)==Nm
    g=ctx.gens()[1]
    assert Q5.resultant(F5,3)==Am*g*g
    assert Nm==Sm*g**19*nA**3*nB**4
    Gm=substitute(Sm)
    assert S.degrees()[1:3]==(30,59) and Gm.degree()==89
    # The exact post-substitution degree is at most 30+59, so full modulo p
    # proves nominal degree and a p-unit leading coefficient over Q(t,xi).
    assert all(Gm.gcd(substitute(f))==1 for f in (g,DL,nA,nB,LR))
    gg=factors(Gm)
    want=[1,1,1,1,1,2,3,5,5,6,6,13,44]
    assert sorted((q.degree(),e) for q,e in gg)==[(j,1) for j in want]
    print('exact first-five S0 bidegree(30,59); full post-star-ingress gamma degree 89;',
          'p=1129 factors',want,flush=True)
    count=Counter()
    for f,e in gg:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K)
        ga=K.gen()
        rr=1-ga*XI0
        z=K(0)
        read_s=lambda A:read(K,W,A,2,rr,ga,z,z)
        q4,a0=map(read_s,(Q4,Am))
        ss=q4.gcd(a0)
        assert [h.degree() for h in (q4,a0,ss)]==[2,9,1]
        s=-ss[0]/ss[1]
        read_y=lambda A:read(K,W,A,3,rr,ga,s,z)
        ys=list(map(read_y,(Q5,F5,AA,TT)))
        assert all(h.degree()==2 for h in ys)
        D=reduce(lambda a,b:a.gcd(b),ys)
        if D.degree()==0:
            assert D==1
            count['no actual fifth']+=1
            continue
        assert D.degree()==1
        y=-D[0]/D[1]
        val=lambda A:read_y(A)(y)
        d,a,b,ds,lr,hr,j,ra,rt=map(val,(DL,nA,nB,DS,LR,HR,J,RA,RT))
        assert all(h!=0 for h in (ga,d,a,b,ds,lr,hr,j))
        t=K(T0)
        A0,B0=2+2*t,3+4*t
        H=coeffsH(K,rr,a,b)
        assert W(H)(rr)==hr
        verify_star(K,W,ga,rr,A0,B0,s,y,t,ds,ra,rt,d,b,[hh*ga**i for i,hh in enumerate(H)])
        count['signed star contradiction',f.degree()]+=1
    assert count==Counter({'no actual fifth':10,('signed star contradiction',5):1,
                            ('signed star contradiction',13):1,('signed star contradiction',44):1})
    print('all 13 full Q4/A and y parents; 10 y gcds one; surviving fifth degrees 5/13/44:',
          'three full affine true sixth and both signed star outputs nonzero.',flush=True)

if __name__=='__main__':
    t=monotonic()
    inspect()
    print(f'Regular arithmetic-front actual seventh hole, ordinary star eighth excluded ({monotonic()-t:.3f}s).')
