"""Guarded asymmetric first scalar ingress in the double-center topology."""
from fractions import Fraction
from itertools import combinations
import sympy as S
from sympy.polys.rings import ring

x=S.symbols('r')
irr=143*x**4-126*x**2+15
one_root=S.CRootOf(irr,2)
K=S.QQ.algebraic_field(one_root)
R,U=ring("U",K)
Z,O=K.zero,K.one
Q=lambda a,b=1:K.from_sympy(S.Rational(a,b))
I=lambda p:sum((v/(i+1) for (i,),v in p.items()if not i%2),Z)
J=lambda p:R.from_dict({(i+1,):v/(i+1)for (i,),v in p.items()})
r=K.unit
a=Q(3,7)
Y=U**2

def sign(q):
    """Exact rational interval Horner, not the CAS numerical ordering."""
    lo,hi=Fraction(3766960432,10**10),Fraction(3766960434,10**10)
    a=b=Fraction(0)
    for x in q.to_list():
        vals=[a*lo,a*hi,b*lo,b*hi]
        m=Fraction(str(x))
        a,b=min(vals)+m,max(vals)+m
    assert a>0 or b<0, (a,b)
    return 1 if a>0 else -1

def eliminate(M):
    a=[list(row)for row in M]
    n=len(a[0])
    p=[]
    for j in range(n):
        i=len(p)
        v=next((v for v in range(i,len(a))if a[v][j]),None)
        if v is None:continue
        a[i],a[v]=a[v],a[i]
        l=a[i][j]
        a[i]=[q/l for q in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                l=a[k][j]
                a[k]=[u-l*v for u,v in zip(a[k],a[i])]
        p.append(j)
    return a,p

def replay():
    pr=S.Poly(irr,x,domain=S.QQ)
    assert pr.is_irreducible and pr.count_roots(S.Rational(3766960432,10**10),S.Rational(3766960434,10**10))==1
    assert pr.count_roots(-S.oo,S.Rational(3766960432,10**10))==2
    m=-I(Y*(Y-1)*(Y-a))
    assert m==Z
    J0=-(Y-1)**2*(2*Y+1-3*a)/12
    J1=-Y**3/7+(1+a)*Y**2/5-a*Y/3
    z0=(1-Y)*U*(Y-a)
    z1=U*z0
    assert J0.diff(0)==z0 and (m+U*J1).diff(0)==z1
    W=U*(Y-1)*(Y-a)
    factors=[(U-r)*W*U**k for k in range(3)]+[U*(m-U*J1+r*J0)]
    A=[[I(f*U**i)for i in range(5)]for f in factors]
    M,p=eliminate(A)
    assert len(p)==4
    j=next(i for i in range(5)if i not in p)
    s=[Z]*5;s[j]=O
    for i,k in enumerate(p):s[k]=-M[i][j]
    B=R.from_dict({(i,):v for i,v in enumerate(s)})
    assert B and all(not I(f*B)for f in factors)
    q0=(U+r)*(Y**2+(r*r-Q(15,13))*Y+(30-39*r*r)/143)
    assert all(not I(f*q0)for f in factors)
    cand=q0+B/500000
    P=(U-r)*cand
    assert B.gcd(cand)==R.one
    assert P.degree()==6 and any(v for (i,),v in P.items()if i%2)
    for lo,hi in [(-90,-88),(-48,-45),(-39,-37),(45,48),(88,90)]:
        assert sign(cand(Q(lo,100)))!=sign(cand(Q(hi,100)))
    assert P.gcd(W*(Y-Q(3,5))*(Y-Q(1,25))*(Y-Q(9,25)))==R.one
    H=W*P
    assert H.degree()==11 and H.gcd(H.diff(0))==R.one
    assert all(not I(H*U**j)for j in range(3))
    def ff(p,w):
        return sum((a*sum((I(w*U**k)*U**(j-k-1)for k in range(j)),R.zero)
                    for (j,),a in p.items()if j),R.zero)
    wh=ff(H,R.one)
    assert H.gcd(wh)==R.one

    # At this one scalar fixture, compute the actual necessary
    # h-support projection without representing individual arms.
    _,_,g=(U*wh).gcdex(P)
    assert g==R.one
    Sx,Sy,g=(U*wh).gcdex(P)
    assert Sx*(U*wh)+Sy*P==g==R.one
    Jz=[J0,m+U*J1]
    rows=[]
    for f in Jz:
        tau=f(1)
        aq=ff(P,U*(tau-f))
        k=I(P*(tau-f))/P(0)
        for t in range(2):
            rows.append([((aq*Sx*U**(t+j))%P).get((5,),Z)for j in range(2)]+[k/8 if not t else Z])
    ra=len(eliminate([x[:2] for x in rows])[1])
    rb=len(eliminate(rows)[1])
    print("Real asymmetric sextic: six simple proper arms, live scalar cardinals.")
    print("Exact scalar degree thirteen and the actual fourth-contact linear system are paid.")
    print("Rank-four affine scalar system gives one free coefficient alongside moving a,r.")
    print("Every remaining signed arm can replace the free quotient coefficient with a live pivot.")
    print("At this fixture only, the two-column / augmented support ranks are",ra,rb)
    return H,P,rows

if __name__=="__main__":replay()
