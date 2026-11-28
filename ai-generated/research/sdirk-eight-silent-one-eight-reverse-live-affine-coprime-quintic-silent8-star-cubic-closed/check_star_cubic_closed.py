"""Degree-253 guarded scalar closure. Supplied low-degree factors are verified exactly."""
from exact_parent import *
from local_scalar import factors,reads
from flint import fmpq_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from pathlib import Path
Y=fmpq_mpoly_ctx.get(('u','g'),ordering='lex')
U0,G0=Y.gens();UM0=U0**3-4*U0**2-U0+2
Z0=Y.constant(0);I=Y.constant(1)
def cub(X):
    assert not X.degrees()[0]
    return Y.from_dict({(j,k):v for (_,j,k),v in X.to_dict().items()})
def mul(A,B):return (A*B)%UM0
def top(A,P):
    return Y.from_dict({(j,k):v for (j,k),v in A.to_dict().items() if k<P})
def rvs(A,n):
    D={(j,n-k):v for (j,k),v in A.to_dict().items()}
    assert all(k>=0 for j,k in D)
    return Y.from_dict(D)
def mm(A,B):
    if A.degrees()[1]<B.degrees()[1]:return None
    n,m=A.degrees()[1],B.degrees()[1]
    R=rvs(B,m)
    assert top(R,1)==1
    k=n-m+1
    x,j=I,1
    while j<k:
        j=min(2*j,k)
        x=top(mul(x,2-top(mul(R,x),j)),j)
    Q=rvs(top(mul(top(rvs(A,n),k),x),k),k-1)
    return Q if mul(Q,B)==A else None
def monic(A):
    D=Y.from_dict({(j,0):v for (j,k),v in A.to_dict().items() if k==A.degrees()[1]})
    abc=fmpq_poly([D.to_dict().get((j,0),0) for j in range(3)])
    b=fmpq_poly([2,-1,-4,1]);d,V,_=abc.xgcd(b);assert d==1
    iv=Y.from_dict({(j,0):v for j,v in enumerate(V.coeffs()) if v})
    return mul(A,iv)
def evmod(A,u,p):
    a=[0]*(A.degrees()[1]+1)
    for (j,k),v in A.to_dict().items():
        a[k]=(a[k]+int(v.numerator)*pow(int(v.denominator),-1,p)*pow(u,j,p))%p
    return nmod_poly(a,p)
def to_cubic(A):
    assert A.degrees()[3:]==(0,0)
    if not A.degrees()[0]:
        return Y.from_dict({(u,i):a for (_,u,i,_,_),a in A.to_dict().items()})
    else:
        assert all(i==1 for (i,j,k,r,s) in A.to_dict())
        return to_cubic(red(2*t*A))
def cub_r(A):
    if A.degrees()[0]:
        assert all(i==1 for (i,j,k,r,s) in A.to_dict())
        A=red(2*t*A)
    return load01(A)[0]
def kr(A,B):
    return cub(res_rect(cub_r(A),cub_r(B)))
def exact_tail(gs):
    R,co,tc,sc,ts=model('star')
    C0,X0,V,D,la,lb,a,b,x,c,k=gs
    B=red((x-a)*(x-b)*(c-a)*(c-b))
    T=quot_any(R,red(g**4*la*lb*B))
    assert T and T.degrees()[2]==19
    return to_cubic(T)
def branches(data,exact_polys):
    cuts,gs,mat,pc,fs=data
    C0,X0,V,Delta,la,lb,a,b,x,c,k=gs
    _,_,tc,sc,_=model('star')
    C1,E,*_=tc
    assert C0==C1
    a3,d1,d2,H1,P=pc
    F,U1,U0=map(spec,cuts)
    vals={n:spec(red(A)) for n,A in [('C',C0),('E',E),('X0',X0),('a3',a3),('P',P),
            ('g',g),('d2',d2),('La',la),('Lb',lb),('ax',a-x),('bx',b-x),('ac',a-c),('bc',b-c),
            ('x',x),('c',c),('a',a),('b',b)]}
    by={}
    for branch in ('tail','C','X','A1','A2'):
        P0=exact_polys[branch]
        U0p=evmod(P0,u0,p)
        assert U0p.degree()==P0.degrees()[1]
        assert U0p.gcd(U0p.derivative())==1
        by[branch]=U0p
    expected={'tail':[2,7,10],'C':[4,4,7,12],'X':[1,1,2],'A1':[1,2,6],'A2':[1,1,4]}
    for s,P0 in by.items():
        for tt,Q0 in by.items():
            if s!=tt: assert P0.gcd(Q0)==1
        ret=[]
        for H,e in factors(P0):
            assert e==1
            K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,H.coeffs()))),var='g')
            W=fq_default_poly_ctx(K);G=K.gen();pi=W.gen()
            df=lambda A:reads(A,K,W,G)
            X,C,ZD,XX,AA,BB=[df(vals[n])[0] for n in ('x','c','d2','g','a','b')]
            assert all(df(vals[n])[0]!=0 for n in ('g','d2','La','Lb','ax','bx','ac','bc'))
            assert X!=C
            F0,F1,F2=[df(q) for q in (F,U1,U0)]
            assert [z.degree() for z in (F0,F1,F2)]==[4,6,8]
            G0=F0.gcd(F1).gcd(F2)
            if s in ('tail','C'):
                Tc,Ec=df(vals['C']),df(vals['E'])
                assert Tc.degree()==1
                root=-Tc[0]/Tc[1]
                assert root not in (AA,BB,X,C)
                assert (Ec(root)!=0)==(s=='C')
                if s=='tail':
                    assert df(vals['X0'])(root)==0
                    D=(pi-root)**2
                else:
                    assert df(vals['a3'])(root)!=0
                    D=pi-root
            elif s=='X':
                D=(pi-X)*(pi-C)
            else:
                Ca,Pa=df(vals['a3']),df(vals['P'])
                assert Ca.degree()==Pa.degree()==2
                D=Ca.gcd(Pa)
                assert D.degree()==int(s[-1])
                if s=='A2':assert D==Ca/Ca.leading_coefficient()
            assert D==G0
            ret.append(H.degree())
        assert sorted(ret)==expected[s]
        print(s,'complete simple gamma factors',sorted(ret),
              '; full (4,6,8) original r degrees; exact excluded r-gcd degree matches local degree',
              {'tail':2,'C':1,'X':2,'A1':1,'A2':2}[s],flush=True)
    return by
def fixture(n):
    path=Path(__file__).resolve().parent/('branch_'+n+'.txt')
    vals={(int(i),int(j)):Q(v) for i,j,v in map(str.split,path.read_text().splitlines())}
    v=Y.from_dict(vals)
    assert v and monic(v)==v
    return v

def mpow(A,n):
    out=I
    for _ in range(n):out=mul(out,A)
    return out

def run():
    ts=monotonic()
    assert fmpz(p).is_prime()
    assert fmpq_poly([-1,0,2]).factor()[1]==[(fmpq_poly([-1,0,2]),1)]
    assert fmpq_poly([2,-1,-4,1]).factor()[1]==[(fmpq_poly([2,-1,-4,1]),1)]
    assert (2*t0*t0-1)%p==(u0**3-4*u0*u0-u0+2)%p==0
    assert (4*t0)%p and (3*u0*u0-8*u0-1)%p
    data=pair_fast()
    cuts,gs,xs,pcs,_=data
    F,U1,U0=cuts
    C0,X0,V,Delta,la,lb,a,b,x,c,k=gs
    a3,d1,d2,H1,P=pcs
    w0,w1=to_cubic(d1),to_cubic(d2)
    assert w0.degrees()[0]==w1.degrees()[0]==0
    rational_g=lambda A:fmpq_poly([A.to_dict().get((0,i),0) for i in range(A.degrees()[1]+1)])
    assert rational_g(w0).gcd(rational_g(w1))==1
    T=monic(exact_tail(gs))
    Zc,Zx,A1,A2=(fixture(n) for n in ('C','X','A1','A2'))
    assert [A.degrees()[1] for A in (T,Zc,Zx,A1,A2)]==[19,27,4,9,6]
    assert mm(kr(F,C0),Zc) is not None
    Sa=mul(A1,A2)
    assert mm(kr(a3,P),Sa) is not None
    L=red(coeff(a3,3,2)*P-coeff(P,3,2)*a3)
    assert L.degrees()[3]==1
    assert all(mm(to_cubic(coeff(L,3,i)),A2) is not None for i in (0,1))
    for z in (x,c):
        for G in cuts:assert mm(to_cubic(at(G,3,z)),Zx) is not None
    print('Exact guard-parent divisions: C degree27; true pole contacts degree4;',
          'leading profile degree9+6; equal/unequal second coefficient minors retained',flush=True)

    early=monic(to_cubic(red(g**18*d2**8*((x-a)*(x-b)*(c-a)*(c-b))**6)))
    G253=mul(mul(early,mpow(T,6)),mul(Zc,mul(mpow(Sa,2),mpow(Zx,2))))
    assert G253.degrees()[1]==253
    Gamma=cub(exact()) # exact source resultant, scalar denominator clearing checked.
    Q145=mm(Gamma,G253)
    assert Q145 is not None and Q145.degrees()[1]==145
    shapes=[]
    for j,f in enumerate(cuts):
        ar,dg=f.degrees()[3],f.degrees()[2]
        assert (ar,dg)==[(4,37),(6,50),(8,62)][j]
        assert all(gn+rn<=dg and xi==0 for _,_,gn,rn,xi in f.to_dict())
        shapes.append((ar,dg))
    a0,c0=map(spec,(F,U0))
    Gamma02p=uni(a0.resultant(c0,0))
    assert Gamma02p.degree()==512 and evmod(Q145,u0,p).degree()==145
    assert evmod(Q145,u0,p).gcd(Gamma02p)==1
    print('Exact degree398 = 253 + 145 product; cofactor has gcd one with full reduced degree512 parent.',flush=True)
    branches(data,{'tail':T,'C':Zc,'X':Zx,'A1':A1,'A2':A2})
    print(f'Actual star/cubic fifth regular mixed affine-coprime genuine quintic silent eighth excluded ({monotonic()-ts:.3f}s).')
if __name__=='__main__':run()
