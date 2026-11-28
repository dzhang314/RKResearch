"""Actual centered cubic fourth/fifth: exact monic centered-pair projection."""
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_mat,fmpq_poly,nmod_poly,fmpz
from functools import lru_cache
from itertools import combinations
from time import monotonic

C=fmpq_mpoly_ctx.get(('u','g','p','z','X'),ordering='lex')
u,g,w,z,X=C.gens();one=C.constant(1);zero=C.constant(0)
U=u**3-4*u*u-u+2
G=g**3-Q(3,7)*g*g+Q(1,14)*g-Q(1,210)
G0=[-1,15,-90,210];U0=[2,-1,-4,1]
L3=(-Q(1,20),Q(3,5),-Q(3,2),1)
L4=(Q(1,70),-Q(2,7),Q(9,7),-2,1)

def red(A):return (A%U)%G if not isinstance(A,(int,Q)) else C.constant(A)
def coeff(A,i,j):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in A.to_dict().items() if e[i]==j})
def at(A,i,b):
    p=zero
    for j in range(A.degrees()[i],-1,-1):p=red(p*b+coeff(A,i,j))
    return p
def ev(A,b):
    p=zero
    for y in reversed(A):p=red(p*b+y)
    return p
def xdiv(F,H):
    deg=H.degrees()[4]
    assert coeff(H,4,deg)==1
    Y=zero
    while F and F.degrees()[4]>=deg:
        j=F.degrees()[4]
        Q0=coeff(F,4,j)*X**(j-deg)
        Y+=Q0;F=red(F-Q0*H)
    return Y,F

def ix(A):
    assert A.degrees()[2:]==(0,0,0)
    idx=[(i,j,0,0,0) for i in range(3) for j in range(3)]
    Z=[red(A*C.from_dict({i:1})).to_dict() for i in idx]
    sol=fmpq_mat([[c.get(i,0) for c in Z] for i in idx]).solve(fmpq_mat([[int(i==0)] for i in range(len(idx))]))
    B=C.from_dict({i:sol[j,0] for j,i in enumerate(idx) if sol[j,0]})
    assert red(A*B)==1
    return B

def wdiv(F,H):
    d=H.degrees()[2];v=ix(coeff(H,2,d));A=zero
    while F and F.degrees()[2]>=d:
        i=F.degrees()[2];q=red(coeff(F,2,i)*v)*w**(i-d)
        A+=q;F=red(F-q*H)
    return A,F

def defl(F,hs):
    es=[]
    for h in hs:
        e=0
        while F.degrees()[2]>=h.degrees()[2]:
            N,R=wdiv(F,h)
            if R:break
            assert N and red(N*h)==F
            F=N;e+=1
        es.append(e)
    return F,tuple(es)

def true_cubic_diagonal():
    # No quotient by the candidate gamma parent in this identity.
    d2=6*g**4-3*g**3+Q(9,14)*g*g-g/14+Q(1,280)
    d1=-24*g**4+15*g**3-Q(27,7)*g*g+g/2-Q(1,35)
    d0=9*g**4-6*g**3+Q(27,14)*g*g-Q(3,7)*g+Q(11,280)
    l0=-24*g**4+16*g**3-Q(36,7)*g*g+Q(8,7)*g-Q(3,35)
    l1=40*g**4-24*g**3+Q(36,7)*g*g-Q(4,7)*g+Q(1,35)
    H=(-X**3+9*X*X-18*X+6)/8
    E=X*X-4*X+2
    assert sum((co*(g*X)**i for i,co in enumerate(L4)),zero) == (l0+l1*X)*H+E*(d2*X*X+d1*X+d0)
    assert (d1+4*d2)*70 == sum((c*g**i for i,c in enumerate(G0)),zero)
    return tuple(map(red,(d0,d1,d2)))

def data():
    B=X*X-4*g*X+2*g*g;Qh=red((X-2*g)**2-w)
    H=-X**3+9*g*X*X-18*g*g*X+6*g**3
    L3X,L4X=ev(L3,X),ev(L4,X)
    x=1-g;c=red(x-u*g);k=red(1+2*u-u*u)
    BX,BC=at(B,4,x),at(B,4,c)
    QX,QC=at(Qh,4,x),at(Qh,4,c)
    # With centered s+y=4, D(s) = d2*(theta/g²-4)+d0.
    d0,d1,d2=true_cubic_diagonal()
    assert d1+4*d2==0
    D0=red(d2*w+g*g*(d0-4*d2))
    Y0=xdiv(red(H*H),Qh)[1];Y1=xdiv(red(X*H*H),Qh)[1]
    v00,v10=coeff(Y0,4,0),coeff(Y0,4,1);v01,v11=coeff(Y1,4,0),coeff(Y1,4,1)
    HV=red(v00*v11-v01*v10)
    rows=[[],[],[],[],[]]
    for S in (red(X*L4X),-L4X,L3X):
        Sx,Sc=at(S,4,x),at(S,4,c)
        A=xdiv(red(2*(X-3*g)*S),B)[1]
        Ax=at(A,4,x)
        F=red(BX*A+B*(z*Sx-Ax))
        rows[0].append(red(k*at(F,4,c)-2*BX*z*Sc))
        V,E=xdiv(red(H*F-8*g**4*BX*S),B);assert not E
        R=xdiv(V,Qh)[1]
        for i in range(2):rows[i+1].append(coeff(R,4,i))
        R0=xdiv(red(-4*(X-3*g)**2*S*L4X),B)[1]
        V,E=xdiv(red(H**2*R0+64*g**8*S*L4X),B);assert not E
        RR=-xdiv(V,Qh)[1]
        a,b=coeff(RR,4,0),coeff(RR,4,1)
        n0=red(a*v11-b*v01);n1=red(v00*b-v10*a)
        RH=red(HV*R0+B*(n0+n1*X))
        rows[3].append(red(at(RH,4,x)+HV*z*z*Sx*at(L4X,4,x)))
        rows[4].append(red(k*k*at(RH,4,c)+4*HV*z*z*Sc*at(L4X,4,c)))
    return rows,(w,w-2*g*g,D0,HV,QX,QC),(x,c,k,Qh,B,H),D0

def minor(rows,I):
    A,B,C=[rows[i] for i in I]
    return red(sum((C[k]*(A[i]*B[j]-A[j]*B[i]) for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),zero))
PIV=((0,1,2),(1,2,3),(1,2,4),(0,1,3),(0,1,4))
def reduceall():
    m,guards,*deps=data()
    F={}
    for I in combinations(range(len(m)),3):
        Y=minor(m,I)
        assert Y
        V,ex=defl(Y,guards)
        print('minor',I,Y.degrees()[2:4],V.degrees()[2:4],ex,flush=True)
        F[I]=V
    d=[]
    for I in PIV[1:]:
        Y=red(F[PIV[0]].resultant(F[I],3))
        assert Y
        V,e=defl(Y,guards)
        print('projection',I,Y.degrees()[2],V.degrees()[2],e,flush=True)
        d.append((Y,V))
    return F,d,guards,deps

def mod(a,p):return (int(a.numerator)*pow(int(a.denominator),-1,p))%p
def nmp(F,u0,g0,p,pc=2):
    Y=[0]*(F.degrees()[pc]+1)
    for (a,b,c,d,e),v in F.to_dict().items():
        i=(a,b,c,d,e);assert all(i[n]==0 for n in (2,3,4) if n!=pc)
        Y[i[pc]]=(Y[i[pc]]+mod(v,p)*pow(u0,a,p)*pow(g0,b,p))%p
    return nmod_poly(Y,p)
def lean_vectors(p,u0,pairs):
    def dat(F):return '['+', '.join(map(str,map(int,F.coeffs())))+']'
    print('BEGIN LEAN FINITE VECTORS')
    for g0,A,B in sorted(pairs):
        d,C,D=A.xgcd(B)
        assert d==1 and C*A+D*B==1
        print('  ⟨'+', '.join([str(g0),*map(dat,(A,B,C,D))])+'⟩,')
    print('END LEAN FINITE VECTORS')

def main(ps):
    now=monotonic()
    F,L,guards,deps=reduceall()
    q3=fmpq_poly(U0)
    assert q3.factor()[1]==[(q3,1)]
    for p in ps:
        assert fmpz(p).is_prime()
        gs=[int(r) for r,e in nmod_poly(G0,p).roots() if e==1]
        us=[int(r) for r,e in nmod_poly(U0,p).roots() if e==1]
        if len(gs)!=3 or not us:continue
        for u0 in us:
            complete=True; firsttwo=[]
            for g0 in gs:
                poles=[(nmp(A,u0,g0,p),nmp(B,u0,g0,p)) for A,B in L]
                ds=[(a.degree(),b.degree()) for a,b in poles]
                exact=[(a.degrees()[2],b.degrees()[2]) for a,b in L]
                U1=nmod_poly([],p);prof=[]
                for (a,b) in poles:U1=U1.gcd(b);prof.append(U1.degree())
                print('place',p,u0,g0,'raw,deflated',ds,'gcd degrees',prof,flush=True)
                if ds!=exact or U1!=1:complete=False
                firsttwo.append((g0,poles[0][1],poles[1][1]))
            if complete:
                assert p==241 and u0==167
                lean_vectors(p,u0,firsttwo)
                print('complete centered symmetric profile exclusion',p,u0,'all 3 gamma roots; elapsed',monotonic()-now,flush=True)
                return
    assert False,'no full place'
if __name__=='__main__':
    import sys
    main(tuple(map(int,sys.argv[1:])) or (241,))
