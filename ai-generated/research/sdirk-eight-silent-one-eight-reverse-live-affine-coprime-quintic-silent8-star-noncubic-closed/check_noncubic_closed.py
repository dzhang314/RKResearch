"""Complete exact closure of true star/noncubic fifth at actual silent eight."""
from terminal_norm import *
from residue_tools import *
from flint import nmod_mpoly_ctx
from collections import Counter,defaultdict
from pathlib import Path
p,t0,u0=1031,752,316
KQ=fmpq_mpoly_ctx.get(('u','g'),ordering='lex')
UQ,GQ=KQ.gens();M0=UQ**3-4*UQ*UQ-UQ+2

def to_cubic(F):
    if F.degrees()[0]:
        assert all(i==1 for i,j,k,l,m in F.to_dict())
        F=red(2*t*F)
    assert F.degrees()[0]==0 and F.degrees()[3:]==(0,0)
    return KQ.from_dict({(j,k):v for (i,j,k,l,m),v in F.to_dict().items()})

def to_mod_phi(F):
    qq=[0]*(F.degrees()[1]+1)
    for (u,g),v in F.to_dict().items():
        qq[g]=(qq[g]+mod(Q(v),p)*pow(u0,u,p))%p
    return nmod_poly(qq,p)

def tail19():
    R,co,tc,sc,gs=model('star')
    A,B,a,b,ha,hb,m,Delta,H4,x,c,k,la,lb=gs
    d=red(g**4*la*lb*(x-a)*(x-b)*(c-a)*(c-b))
    out=quot_any(R,d)
    assert out and out.degrees()[2]==19
    return to_cubic(out)
def leading9():
    s=Path(__file__).resolve().with_name('leading9.txt').read_text()
    return KQ.from_dict({(int(i),int(j)):Q(q) for i,j,q in map(str.split,s.splitlines())})

def mul(A,B):return (A*B)%M0
def mpow(A,n):
    o=KQ.constant(1)
    while n:
        if n&1:o=mul(o,A)
        n>>=1
        if n:A=mul(A,A)
    return o
def top(A,n):
    return KQ.from_dict({(i,j):v for (i,j),v in A.to_dict().items() if j<n})
def rev(A,n):
    v={(i,n-j):a for (i,j),a in A.to_dict().items()}
    assert all(j>=0 for _,j in v)
    return KQ.from_dict(v)
def mm(A,B):
    if not A:return A
    n,m=A.degrees()[1],B.degrees()[1]
    if n<m:return None
    q=rev(B,m)
    assert top(q,1)==1
    k=n-m+1
    h=KQ.constant(1);j=1
    while j<k:
        j=min(2*j,k)
        h=top(mul(h,2-top(mul(q,h),j)),j)
        print('exact reversed quotient order',j,'/',k,flush=True)
    r=rev(top(mul(top(rev(A,n),k),h),k),k-1)
    return r if mul(r,B)==A else None
def monic(A):
    n=A.degrees()[1]
    L=fmpq_poly([A.to_dict().get((i,n),0) for i in range(3)])
    M=fmpq_poly([2,-1,-4,1])
    d,h,_=L.xgcd(M)
    assert d==1
    q=KQ.from_dict({(i,0):v for i,v in enumerate(h.coeffs()) if v})
    return mul(q,A)
def switch(A):
    return KQ.from_dict({k:v for k,v in A.to_dict().items()})

K=nmod_mpoly_ctx.get(('r','s','g'),p)
rr,ss,gg=K.gens()
def to_mod(F,K=K,p=p,t0=t0,u0=u0):
    d=defaultdict(int)
    for (i,j,k,l,m),v in F.to_dict().items():
        d[l,m,k]+=int(v.numerator)*pow(int(v.denominator),-1,p)*pow(t0,i,p)*pow(u0,j,p)
    return K.from_dict({i:v%p for i,v in d.items() if v%p})
def univ(A):
    assert A.degrees()[0:2]==(0,0),A.degrees()
    d=A.to_dict()
    return nmod_poly([int(d.get((0,0,j),0)) for j in range(A.degrees()[2]+1)],p)
def monic_mod(A):
    return A*pow(int(A.leading_coefficient()),-1,p)

def diagonal(R,T19,A9):
    norm,ell,den=exact(R)
    assert norm.degrees()==(2,1401) and ell.degrees()==(2,26)
    assert all(v%p for v in den)
    Qt=monic(switch(ell))
    assert to_mod_phi(Qt).degree()==26
    _,_,gs,_=gates()
    C0,X0,V,Delta,la,lb,a,b,x,c,k,ellL,Ri=gs
    cross=monic(to_cubic(red((x-a)*(x-b)*(c-a)*(c-b))))
    early=mul(GQ**22,mpow(cross,14))
    D=mul(mul(early,mpow(T19,14)),mpow(A9,5))
    assert D.degrees()[1]==389
    Q302=mm(switch(norm),mul(mpow(Qt,28),D))
    assert Q302 is not None and Q302.degrees()[1]==284
    rad=to_mod_phi(Q302)
    assert rad.degree()==284
    print('Exact degree673: gamma^22 * four clock contacts^14 * tail19^14 * leading9^5 * cofactor284',
          flush=True)
    ws=[f.degrees()[2] for f in R]
    ns=[f.degrees()[4] for f in R]
    ds=[f.degrees()[3] for f in R]
    assert ws==[13,17,17,21,29] and ns==[3,5,4,6,0] and ds==[2,2,2,2,3]
    assert all(ng+nr<=w for f,w in zip(R,ws) for _,_,ng,nr,_ in f.to_dict())
    H=list(map(to_mod,R))
    raw=None
    for (i,j),expected in zip(((0,1),(0,2),(0,3),(1,2),(2,3)),(764,673,891,927,1078)):
        Rmax=ds[i]*ns[j]+ds[j]*ns[i]
        Gmax=ws[i]*ns[j]+ws[j]*ns[i]
        aa=H[i].resultant(H[j],1)
        assert aa.degrees()==(Rmax,0,Gmax)
        dd=univ(aa.resultant(H[-1],0))
        assert dd.degree()==ds[-1]*Gmax+(ws[-1]-ds[-1])*Rmax==expected
        if (i,j)==(0,2):
            primary=monic_mod(to_mod_phi(D)*rad)
            assert primary==monic_mod(dd)
        raw=dd if raw is None else raw.gcd(dd)
        Q302_p=rad if (i,j)==(0,1) else Q302_p
        Q302_p=Q302_p.gcd(dd)
    assert raw.degree()==371
    assert raw==to_mod_phi(mul(mul(early,mpow(T19,14)),mpow(A9,3)))
    assert Q302_p==1
    print('All 5 full weighted-cap projection degrees 764,673,891,927,1078;',
          'exact cofactor284 has unit joint gcd, full joint degree371 before legal exact division',flush=True)

def exact_bad(R,A9):
    H,J,M4,M5,T=R
    a3=coeff(H,4,3)
    d1,d2=gates()[1][-2:]
    a1,a2=[coeff(H,4,i) for i in (1,2)]
    B=red(d2**2*a1-d1*(d2*a2-a3*d1))
    L=red(coeff(a3,3,2)*B-coeff(B,3,2)*a3)
    assert L.degrees()[3]==1
    l0,l1=[coeff(L,3,i) for i in (0,1)]
    assert to_mod_phi(A9).gcd(to_mod_phi(to_cubic(l1)))==1
    for f in (a3,B,T):
        n=f.degrees()[3]
        G=red(sum(coeff(f,3,i)*(-l0)**i*l1**(n-i) for i in range(n+1)))
        assert mm(to_cubic(G),A9) is not None
    print('Exact leading9 pole: cleared a3, auxiliary P, and terminal T vanish at -L0/L1',
          flush=True)
    return a3,B,l0,l1

def local(R,T19,A9,data):
    H,J,M4,M5,T=R
    a3,P0,l0,l1=data
    _,_,tc,_,gs=model('star')
    C0,E0,*_=tc
    _,_,a,b,_,_,_,_,_,x,c,_,la,lb=gs
    X0=gates()[2][1]
    for name,A,dd in [('tail19',T19,[2,7,10]),('leading9',A9,[1,2,6])]:
        Z=to_mod_phi(A)
        assert Z.degree()==A.degrees()[1]
        ff=factors(Z)
        assert sorted((f.degree(),e) for f,e in ff)==[(d,1) for d in dd]
        ledger=Counter()
        for f,e in ff:
            K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
            W=fq_default_poly_ctx(K);G=K.gen();z=W.gen()
            pre=lambda A:read(A,K,W,K(t0),K(u0),G,K(0),3)
            aa,bb,xx,cc,lA,lB=[pre(M)[0] for M in (a,b,x,c,la,lb)]
            assert G!=0 and len({str(v) for v in (aa,bb,xx,cc)})==4 and lA!=0 and lB!=0
            terminal=pre(T)
            assert terminal.degree()==3
            if name=='tail19':
                K0=pre(C0);E=pre(E0)
                assert K0.degree()==1
                root=-K0[0]/K0[1]
                assert all(root!=v for v in (aa,bb,xx,cc))
                assert E(root)==0 and pre(X0)(root)==0
                bad=(z-root)**2
            else:
                lead=pre(l1)[0]
                assert lead!=0
                root=-pre(l0)[0]/lead
                assert pre(a3)(root)==pre(P0)(root)==terminal(root)==0
                bad=z-root
            qq,rm=divmod(terminal,bad)
            assert not rm and qq.degree()==3-bad.degree() and qq.gcd(bad)==1
            for rp,re in factors(qq):
                assert re==1
                KK,WW,inj,rr=extend(K,W,rp)
                pats=[read(f0,KK,WW,KK(t0),KK(u0),inj(G),rr,4) for f0 in (H,J,M4,M5)]
                assert tuple(f0.degree() for f0 in pats)==(3,5,4,6)
                gd=pats[0]
                for ff0 in pats[1:]:gd=gd.gcd(ff0)
                assert gd==1
                ledger[f.degree(),rp.degree()]+=1
        wanted=Counter({(2,1):1,(7,1):1,(10,1):1}) if name=='tail19' else Counter({(1,2):1,(2,1):2,(6,2):1})
        assert ledger==wanted
        print(name,'full gamma factors',dd,'; all remaining exact terminal pole residue slots',dict(ledger),
              '; full literal/ordinary s-gcd one',flush=True)

if __name__=='__main__':
    start=monotonic()
    assert fmpz(p).is_prime() and (2*t0*t0-1)%p==0 and 4*t0%p!=0
    assert (u0**3-4*u0*u0-u0+2)%p==0 and (3*u0*u0-8*u0-1)%p!=0
    assert P([-1,0,2]).factor()[1]==[(P([-1,0,2]),1)]
    assert P([2,-1,-4,1]).factor()[1]==[(P([2,-1,-4,1]),1)]
    R,*_=regular()
    T19,A9=monic(tail19()),monic(leading9())
    assert T19.degrees()[1]==19 and A9.degrees()[1]==9
    diagonal(R,T19,A9)
    local(R,T19,A9,exact_bad(R,A9))
    print(f'True regular-tail no-early-Gauss affine-coprime noncubic star fifth at actual silent8 excluded ({monotonic()-start:.3f}s).')
