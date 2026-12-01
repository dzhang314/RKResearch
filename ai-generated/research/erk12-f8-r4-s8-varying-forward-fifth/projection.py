"""Exact quotient and modular integrity of real variable-origin projections."""
from flint import fmpq_poly, nmod_mpoly_ctx
from hashlib import sha256
import imports
from crt import clear, reconstruct
import sympy as s
from varying import scalar

ZERO=fmpq_poly([])
ONE=fmpq_poly([1])
def pd(A,B):
    a,x=A; b,y=B
    return a*b+3*x*y,a*y+x*b
def pp(A,n):
    Q=(ONE,ZERO)
    while n:
        if n&1:Q=pd(Q,A)
        A=pd(A,A); n//=2
    return Q
def pq(A,B):
    a,x=A; b,y=B
    N=b*b-3*y*y
    z0,z1=a*b-3*x*y,x*b-a*y
    assert N and not z0%N and not z1%N
    return z0//N,z1//N
def deg(A):
    return max(a.degree()for a in A)
def monic(A):
    n=deg(A)
    return pq(A,tuple(fmpq_poly([a[n]])for a in A))
def mp(A,p,k):
    C=nmod_mpoly_ctx.get(('ell','h'),p)
    u,v=A
    def cv(a):
        assert int(a.denominator)%p
        return int(a.numerator)*pow(int(a.denominator),-1,p)%p
    return C.from_dict({(j,0):(cv(u[j])+k*cv(v[j]))%p for j in range(deg(A)+1)})
def proj():
    R,l,h,k,y,F,D,N,J1,B1,J2,B2,J=scalar()
    K=R.domain
    # The scalar leading coefficient has only the stated original l collisions.
    HL={ (i,0):a for (i,j),a in F.items() if j==16 }
    from nodal import det
    hp=det([[K(1)/K(i+j+2) for j in range(4)]for i in range(4)])
    lh=(2*k/3)**4*l**12*(l+1)**8*hp
    assert R.from_dict(HL)==lh
    print('actual h-leading coefficient: nonzero rational × ell^12(ell+1)^8')
    from aux_vary import extra
    exact_aux=extra(l,h,k,lambda q:R(K.from_sympy(s.Rational(q))))
    assert exact_aux.degrees()==(53,37)
    F,J,D=map(clear,[F,J,D])
    G,KD=[tuple(map(fmpq_poly,ab))for ab in reconstruct([F,J,D])]
    assert deg(G)==708 and deg(KD)==276
    X=(fmpq_poly([0,1]),ZERO); XP=(fmpq_poly([1,1]),ZERO)
    C1=(fmpq_poly([1,1]),fmpq_poly([-2,0])/3)
    C2=(fmpq_poly([1,2]),ZERO)
    print('exact projection degrees',deg(G),deg(KD))
    singular=monic(pq(KD,pd(pp(X,108),pp(XP,48))))
    allguards=pd(pd(pp(X,248),pp(XP,144)),pd(pp(C1,16),pp(C2,16)))
    U=monic(pq(pq(G,allguards),singular))
    assert deg(U)==164 and deg(singular)==120
    print('verified exact guard divisions and monic degrees: singular/regular',deg(singular),deg(U))
    from ordinary import mp_data, check_regular, mod_poly
    from aux_vary import mod_extra
    p=1000000007
    for k0 in (82062379,917937628):
        C,(f,j,d,Sl,Bl,*Ns)=mp_data(p,k0)
        assert f.degrees()[1]==16 and j.degrees()[1]==27 and d.degrees()[1]==12
        q=mod_extra(p,k0)
        assert q==mod_poly(exact_aux,p,k0,C) and q.degrees()[1]==37
        h=q.resultant(f,1)
        sing,reg=mp(singular,p,k0),mp(U,p,k0)
        assert sing.degrees()[0]==120 and reg.degrees()[0]==164
        assert sing.gcd(h).degrees()[0]==0
        assert all(e==2 for f,e in sing.factor()[1])
        assert all(e==1 for f,e in reg.factor()[1])
        print('split root',k0,'singular projection coprime to alternate Jacobi resultant',
              'regular factor degrees',sorted(f.degrees()[0]for f,e in reg.factor()[1]),flush=True)
        check_regular(p,k0,reg,f,j,d,Sl,Bl,Ns)
    data=';'.join(','.join(str(z) for z in f.coeffs())for A in (singular,U)for f in A)
    print('exact monic projection pair hash',sha256(data.encode()).hexdigest(),flush=True)
    return singular,U
if __name__=='__main__':
    proj()
