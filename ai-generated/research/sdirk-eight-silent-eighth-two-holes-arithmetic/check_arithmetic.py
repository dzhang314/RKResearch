"""All characteristic-zero arithmetic-front ordinary double-hole placements.
Uses the neighboring exact paid fifth-graph module (no cached polynomials).
"""
import argparse
import sys
from hashlib import sha256
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--graph',type=Path,
    default=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed')
parser.add_argument('--vectors',action='store_true')
args=parser.parse_args()
sys.path.insert(0,str(args.graph))
from fifth_graph import geometry, rd, Az, cz, Q, gg, ss, yy, rr, uu  # noqa: E402
from flint import nmod_mpoly_ctx, nmod_poly, fmpz, fmpq_poly  # noqa: E402


def formal_div(f,d):
    q=f//d
    assert rd(q*d)==f
    return q


def degree(f):
    d=f.degrees()
    return d[2],d[4],d[5]


def build():
    (ea,et,pa,pt,q5,j,cross),(a,b,m,ha,hb,h4,d,ra,rt,ellY,a1,b1) = geometry('arithmetic')
    x=1-gg; c=x-gg*uu; k=rd(1+2*uu-uu*uu)
    E=lambda z:rd((z-gg*a)*(z-gg*b)*(z-gg*ss))
    H=lambda z:rd(sum(cz(h4,4,i)*gg**(3-i)*z**i for i in range(4)))
    # If sigma is the true cubic correction, bar H and A*gamma^2*Htrue
    # agree; A itself need not be nonzero.
    A=rd(2*E(c)-k*E(x)); B=rd(2*H(c)-k*H(x))
    Hbar=formal_div(rd(A*H(rr)-B*E(rr)),gg)
    mo=[rd(sum(cz(Hbar,3,i)/Q(1+i+h) for i in range(4))) for h in range(5)]
    z=mo
    K=rd(z[0]*(z[2]*z[4]-z[3]**2)-z[1]*(z[1]*z[4]-z[2]*z[3])+z[2]*(z[1]*z[3]-z[2]**2))
    assert degree(K)==(15,3,0)

    # Case 1: physical fifth is not a hole. All three polynomials must vanish.
    W=rd(k*E(c)*(c-gg*yy)+2*E(x)*(x-gg*yy))
    n,v=cz(W,5,0),-cz(W,5,1)
    assert rd(n-v*yy)==W
    def homogeneous(F):
        d=F.degrees()[5]
        return rd(sum(rd(cz(F,5,i)*rd(n**i)*rd(v**(d-i))) for i in range(d+1)))
    P=homogeneous(q5)
    R=homogeneous(rd(j*B-cross*A))
    assert degree(P)==(12,4,0) and degree(R)==(7,4,0)
    base=rd(P.resultant(R,4))
    assert degree(base)==(76,0,0)
    AF=formal_div(base,gg**12)
    assert degree(AF)==(64,0,0) and any(e[2]==0 for e in AF.to_dict())

    # Case 2: physical fifth is a root of T, not a value of the quotient H.
    h5=Az(h4,4,yy)
    e3=rd((yy-a)*(yy-b)*(yy-ss))
    C5=rd(-j*h5+cross*e3)
    F5=rd(ea*h5-e3*pa)
    n0,n1,n2=[rd(mo[i+1]-gg*yy*mo[i]) for i in range(3)]
    V=rd(n0*n2-n1*n1)
    assert [degree(z) for z in (C5,F5,V)]==[(0,3,4),(4,3,4),(12,2,2)]
    H1=rd(C5.resultant(F5,5))
    H2=rd(C5.resultant(V,5))
    assert degree(H1)==(16,20,0) and degree(H2)==(48,14,0)
    print('nonhole (g,s) parents (12,4),(7,4),(15,3); exact first resultant degree 76, diagonal valuation 12')
    print('hole exact y-resultants (g,s)=(16,20),(48,14); terminal Hankel (15,3)')
    return AF,P,R,K,H1,H2


def modpoly(f,p,t,u):
    C=nmod_mpoly_ctx.get(('g','s'),p); co={}
    for (i,j,g,r,s,y),a in f.to_dict().items():
        assert r==y==0 and int(a.q)%p
        key=(g,s)
        co[key]=(co.get(key,0)+int(a.p)*pow(int(a.q),-1,p)*pow(t,i,p)*pow(u,j,p))%p
    return C.from_dict(co)


def unip(f,p):
    assert f.degrees()[1]==0
    return nmod_poly([f.to_dict().get((i,0),0) for i in range(f.degrees()[0]+1)],p)


def coef(f):
    return [int(i) for i in f.coeffs()]


def read(place,system):
    p,t,u=place
    f2=fmpq_poly([-1,0,2]);f3=fmpq_poly([2,-1,-4,1])
    assert f2.factor()[1]==[(f2,1)] and f3.factor()[1]==[(f3,1)]
    assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (2*t*t-1)%p==0
    assert (3*u*u-8*u-1)%p and 4*t%p
    AF,P,R,K,H1,H2=[modpoly(f,p,t,u) for f in system]
    assert [f.degrees() for f in (P,R,K,H1,H2)]==[(12,4),(7,4),(15,3),(16,20),(48,14)]
    f=unip(AF,p); g=unip(P.resultant(K,1),p); X=nmod_poly([0,1],p)
    assert f*X**12==unip(P.resultant(R,1),p)
    h=unip(H1.resultant(K,1),p); l=unip(H1.resultant(H2,1),p)
    assert [z.degree() for z in (f,g,h,l)]==[64,96,348,1184]
    out=[]
    for label,(d,n) in zip(('nonhole fifth','actual fifth hole'),((f,g),(h,l))):
        b,q,r=d.xgcd(n)
        assert b==1 and q*d+r*n==1
        a=list(map(coef,(d,n,q,r)));out.append(a)
        digest=sha256((';'.join(','.join(map(str,v)) for v in a)).encode()).hexdigest()
        print(f'{place}, {label}: degrees {d.degree()},{n.degree()}, leading {d.leading_coefficient()},{n.leading_coefficient()}, gcd 1, digest {digest}')
    return out


def lean_vectors(modes):
    # Exact integer convolution quotient digit list, not merely modular evaluation.
    for mode,(f,q,a,b) in enumerate(modes,1):
        n=max(len(f)+len(a),len(q)+len(b))-1
        d=[0]*n
        for x,y in ((f,a),(q,b)):
            for i,j in enumerate(x):
                for t,c in enumerate(y):d[i+t]+=j*c
        d[0]-=1
        assert all(c>=0 and c%193==0 and c+1<2**32 for c in d)
        for k,v in zip(('f','q','a','b','quot'),(f,q,a,b,[c//193 for c in d])):
            print(f'def {k}{mode} : List Nat := '+str(v))


if __name__=='__main__':
    system=build()
    for place in ((193,167,88),(193,26,88),(1031,279,316),(1031,752,316),(1201,168,566)):
        m=read(place,system)
        if args.vectors and place==(193,167,88):lean_vectors(m)
