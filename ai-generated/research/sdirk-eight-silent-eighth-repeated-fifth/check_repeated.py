"""One ordinary hole at the arithmetic fifth, double reverse zero there.
Exact center-ideal checks, nominal-degree projections and finite Bezout pair.
"""
import argparse,sys
from pathlib import Path
from hashlib import sha256
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--graph',type=Path,default=Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed')
ap.add_argument('--vectors',action='store_true')
args=ap.parse_args();sys.dont_write_bytecode=True;sys.path.insert(0,str(args.graph))
from fifth_graph import geometry,rd,Az,cz,Q,gg,ss,yy,rr,tt,uu,divs,gcds
from flint import nmod_mpoly_ctx,nmod_poly,fmpz,fmpq_poly


def det(a,b,c):
    return rd(a[0]*rd(b[1]*c[2]-b[2]*c[1])+a[1]*rd(b[2]*c[0]-b[0]*c[2])+a[2]*rd(b[0]*c[1]-b[1]*c[0]))


def build():
    (ea,et,pa,pt,q5,j,cross),(a,b,m,ha,hb,h4,d,ra,rt,ellY,a1,b1)=geometry('arithmetic')
    x=1-gg;c=x-gg*uu;k=rd(1+2*uu-uu**2);z=gg*yy
    P=rd((rr-gg*a)*(rr-gg*b)*(rr-gg*ss))
    H0=rd(sum(cz(h4,4,i)*gg**(3-i)*rr**i for i in range(4)))
    e3=rd((yy-a)*(yy-b)*(yy-ss));hy=Az(h4,4,yy)
    C5=rd(-j*hy+cross*e3);F5=rd(ea*hy-e3*pa)
    def integ(F,j):
        return rd(sum(cz(F,3,i)/Q(1+j+i) for i in range(1+F.degrees()[3])))
    basis=[rd((rr-z)*H0),P,rd(rr*P)]
    rows=[[integ(rd((rr-z)*w),j) for w in basis] for j in range(3)]
    rows.append([rd(2*(x-z)*Az(w,3,c)-k*(c-z)*Az(w,3,x)) for w in basis])
    minors=[]
    for idx in ((0,1,2),(0,1,3)):
        raw=det(*(rows[i] for i in idx));m=raw//gg**2
        assert rd(m*gg**2)==raw and min(e[2] for e in m.to_dict())==0
        minors.append(m)
    dg=lambda f:tuple(f.degrees()[i] for i in (2,4,5))
    assert [dg(f) for f in minors]==[(9,2,4),(11,2,4)]
    inner=[rd(C5.resultant(f,5)) for f in (F5,*minors)]
    assert [dg(f) for f in inner]==[(16,20,0),(36,20,0),(44,20,0)]
    h=rd(ss**2-(6+4*tt)*ss+(57+100*tt)/17)
    assert gcds(h,h.derivative(4))==1 and cz(cz(inner[0],2,0),4,20)
    for f,k in zip(inner,(4,3,3)):
        for j in range(k):
            p=rd(h**(k-j));a=cz(f,2,j)
            co,rem=divs(a,p)
            assert not rem and rd(p*co)==a
            if j==0:assert gcds(h,co)==1
    print('exact source y-resultant (g,s) degrees (16,20),(36,20),(44,20); both minors formally divided by g^2')
    print('exact simple quadratic center, first s-leading coefficient unit at g=0, full (4,3,3) ideal memberships and unit cofactors')
    return inner


def reduction(F,p,t,u):
    C=nmod_mpoly_ctx.get(('g','s'),p);co={}
    for (i,j,g,r,s,y),a in F.to_dict().items():
        assert r==y==0 and int(a.q)%p
        key=(g,s)
        co[key]=(co.get(key,0)+int(a.p)*pow(int(a.q),-1,p)*pow(t,i,p)*pow(u,j,p))%p
    return C.from_dict(co)
def uni(f,p):
    assert f.degrees()[1]==0
    return nmod_poly([f.to_dict().get((i,0),0) for i in range(f.degrees()[0]+1)],p)


def finite(inner,place):
    p,t,u=place
    assert fmpz(p).is_prime() and (2*t*t-1)%p==(u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p and 4*t%p
    A,B,C=[reduction(f,p,t,u) for f in inner]
    assert [a.degrees() for a in (A,B,C)]==[(16,20),(36,20),(44,20)]
    X=nmod_poly([0,1],p)
    f,g=[uni(A.resultant(a,1),p) for a in (B,C)]
    assert (f.degree(),g.degree())==(1040,1200)
    F,R=divmod(f,X**24);G,S=divmod(g,X**24)
    assert not R and not S and F[0] and G[0]
    h,a,b=F.xgcd(G);assert h==1 and F*a+G*b==1
    seq=[[int(c) for c in v.coeffs()] for v in (F,G,a,b)]
    digest=sha256((';'.join(','.join(map(str,v)) for v in seq)).encode()).hexdigest()
    print(f'{place} exact-degree/full-tail projections (1016,1176); leading {(seq[0][-1],seq[1][-1])}; gcd 1; digest {digest}')
    return seq


def vectors(seq):
    f,q,a,b=seq
    z=[0]*(max(len(f)+len(a),len(q)+len(b))-1)
    for u,v in ((f,a),(q,b)):
        for i,x in enumerate(u):
            for j,y in enumerate(v):z[i+j]+=x*y
    z[0]-=1
    assert all(0<=x<2**32-1 and x%193==0 for x in z)
    for name,v in zip(('f','q','a','b','quot'),(*seq,[x//193 for x in z])):
        print('def '+name+' : List Nat := '+str(v))


if __name__=='__main__':
    for z in (fmpq_poly([-1,0,2]),fmpq_poly([2,-1,-4,1])):
        assert z.factor()[1]==[(z,1)]
    f=build()
    for place in ((193,167,88),(1031,279,316),(1201,168,566)):
        m=finite(f,place)
        if args.vectors and place==(193,167,88):vectors(m)
