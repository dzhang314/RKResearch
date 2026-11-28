from J0_model import *
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import permutations
from collections import Counter

def mod(a,p):
    a=Q(a);return int(a.p)*pow(int(a.q),-1,p)%p

def md(A,p,S,U,C):
    d={}
    for (i,j,k,l),x in A.to_dict().items():
        z=(k,l)
        d[z]=(d.get(z,0)+mod(x,p)*pow(S,i,p)*pow(U,j,p))%p
    return C.from_dict(d)

def factors(P):
    a,f=P.factor();v=P**0*a
    for z,e in f:v*=z**e
    assert v==P
    return f

def uni(A,p):
    assert A.degrees()[0]==0
    d=A.to_dict()
    return nmod_poly([int(d.get((0,k),0)) for k in range(A.degrees()[1]+1)],p)

def read(K,W,A,g):
    arr=[K(0)]*(A.degrees()[0]+1)
    for (i,j),q in A.to_dict().items():arr[i]+=int(q)*g**j
    return W(arr)

def extend(K,W,P):
    if P.degree()==1:return K,W,lambda x:x,-P[0]/P[1]
    m,n,p=P.degree(),K.degree(),K.characteristic()
    V=fmpz_mod_poly_ctx(p).random_element(degree=m*n,monic=True,irreducible=True)
    B=fq_default_ctx(modulus=V,var='r')
    U=fq_default_poly_ctx(B)
    v=U([int(x) for x in K.modulus().coeffs()]).roots(multiplicities=False)
    assert len(v)==n
    a=v[0]
    def emb(q):return U([int(x) for x in q.to_list()])(a)
    d=U([emb(q) for q in P.coeffs()]).roots(multiplicities=False)
    assert len(d)==m
    return B,U,emb,d[0]

def alt(K,W,S,P,nodes):
    X=W.gen()
    fs=(S,X*S,X*X*S,P,X**3*S)
    rows=[]
    for i in range(5):
        h=[K(1)]+[K(0)]*(8-i)
        for x in nodes[:i+1]:
            for j in range(1,len(h)):h[j]+=x*h[j-1]
        rows.append([sum((f[i+k]*v for k,v in enumerate(h)),K(0)) for f in fs])
    Z=K(0)
    for P in permutations(range(5)):
        d=K((-1)**sum(P[i]>P[j] for i in range(5) for j in range(i+1,5)))
        for i in range(5):d*=rows[i][P[i]]
        Z+=d
    return Z

def test(K,W,g,r,a,b,y,t,ha,hb,s0,u0):
    X=W.gen();p=K.characteristic()
    L4W=W([mod(x,p) for x in L4]);L3W=W([mod(x,p) for x in L3])
    A,B,q,y1=g*a,g*b,g*s0,g*y
    x=1-g;c=x-g*u0;k=1+2*u0-u0*u0
    la,lb=L4W(A),L4W(B)
    dl=(B-A)*la*lb
    S0=L4W*((B-X)*lb*(A-r)*ha+(X-A)*la*(B-r)*hb)
    J=dl*L3W-L4W*((B-X)*lb*L3W(A)+(X-A)*la*L3W(B))
    C=2*(x-r)*J(c)-k*(c-r)*J(x)
    E=2*(x-r)*S0(c)-k*(c-r)*S0(x)
    S=C*S0-E*J
    P=(X-r)**2*L4W
    Q1,Q2=alt(K,W,S,P,(A,B,c,x,q)),alt(K,W,S,P,(A,B,c,x,y1))
    return (S.degree(),C==0,E==0,Q1==0,Q2==0)

def check(which,p,S,U0):
    G,M,red,rows,cf,tab,st,gu=model(which)
    Z=project(which)
    C=nmod_mpoly_ctx.get(('r','gamma'),p,ordering='lex')
    m=lambda A:md(A,p,S,U0,C)
    gg=uni(m(Z),p)
    MS=nmod_poly([mod(q,p) for q in M.coeffs()],p)
    assert MS(S)==0 and MS.derivative()(S)!=0
    assert gg.degree()==38 and gg[0]!=0
    L,F4,F5=map(m,rows)
    carry=tuple(map(m,st))
    wanted=[1,2,4,5,6,20] if which==1 else [3,5,6,24]
    ff=factors(gg)
    assert sorted((q.degree(),e) for q,e in ff)==[(j,1) for j in wanted]
    seen=Counter()
    for f,e in ff:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in f.coeffs()]),var='g')
        W=fq_default_poly_ctx(K);g=K.gen()
        ss=list(map(lambda z:read(K,W,z,g),(L,F4,F5)))
        assert [v.degree() for v in ss]==[1,2,2]
        d=ss[0].gcd(ss[1]).gcd(ss[2])
        if d.degree()==0:
            assert d==1
            seen['empty pole']+=1
            continue
        assert d.degree()==1
        r=-d[0]/d[1]
        a,b,y,t,ha,hb,hs=[read(K,W,v,g)[0] for v in carry]
        assert 2*t*t==1
        q=test(K,W,g,r,a,b,y,t,ha,hb,K(S),K(U0))
        assert q==(5,False,False,False,False)
        seen['ordinary primary peg contradiction',f.degree()]+=1
    assert seen==Counter({'empty pole':2,**{('ordinary primary peg contradiction',k):1
                       for k in ([1,2,6,20] if which==1 else [5,24])}})
    print('branch',which,': gamma factors',wanted,
          '; both actual ordinary peg determinants nonzero in all',len(ff)-2,'pole fields',flush=True)

if __name__=='__main__':
    from flint import fmpz
    p=1031
    u0=316
    assert fmpz(p).is_prime()
    U=P([2,-1,-4,1])
    assert [(q.degree(),e) for q,e in U.factor()[1]]==[(3,1)]
    R=nmod_poly([2,-1%p,-4%p,1],p)
    assert R(u0)==0 and R.derivative()(u0)!=0
    ts=monotonic()
    check(1,p,560,u0)
    check(2,p,961,u0)
    print(f'True arithmetic J=0, no early Gauss, normal tail coefficient, actual silent8 excluded ({monotonic()-ts:.3f}s).')
