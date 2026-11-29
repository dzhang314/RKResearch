"""Exact calibrated shared-root shape, signed monic quadratic, formal contact and finite closure."""
import argparse,sys
from hashlib import sha256
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--graph',type=Path,default=Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed')
ap.add_argument('--vectors',action='store_true')
args=ap.parse_args();sys.dont_write_bytecode=True;sys.path.insert(0,str(args.graph))
from fifth_graph import geometry,rd,Az,cz,Q,gg,ss,yy,rr,tt,uu,divs,gcds,qmon,invc,ley,L3,L4,zY,iY
from flint import nmod_mpoly_ctx,nmod_poly,fmpz,fmpq_poly


def formal(f,d):
    q=f//d
    assert rd(q*d)==f
    return q

def deg(f):return tuple(f.degrees()[i] for i in (2,4,5))

def In(f):return rd(sum(cz(f,3,i)/Q(i+1) for i in range(1+f.degrees()[3])))

def det(a,b,c):
    return rd(a[0]*rd(b[1]*c[2]-b[2]*c[1])+a[1]*rd(b[2]*c[0]-b[0]*c[2])+a[2]*rd(b[0]*c[1]-b[1]*c[0]))


def syl_truncated(f,q):
    """Leibniz-by-subsets in K[g,s]/g^6; do not reduce an unknown physical g."""
    tr=lambda h:rd(h%(gg**6)) if h else zY
    n,m=f.degrees()[5],q.degrees()[5]
    F=[tr(cz(f,5,i)) for i in reversed(range(n+1))]
    G=[tr(cz(q,5,i)) for i in reversed(range(m+1))]
    mat=[[zY]*i+F+[zY]*(m-1-i) for i in range(m)]+[[zY]*i+G+[zY]*(n-1-i) for i in range(n)]
    d={0:iY}
    for row in mat:
        dn={}
        for mask,v in d.items():
            for j,h in enumerate(row):
                if not h or mask&(1<<j):continue
                k=mask|(1<<j);sg=(-1)**((mask>>(j+1)).bit_count())
                dn[k]=dn.get(k,zY)+sg*tr(v*h)
        d=dn
    return tr(d[(1<<(n+m))-1])


def build():
    (ea,et,pa,pt,q5,j,cross),(a,b,m,ha,hb,h4,d,ra,rt,ellY,a1,b1)=geometry('arithmetic')
    x=1-gg;c=x-gg*uu;k=rd(1+2*uu-uu**2);z=gg*yy;q=gg*ss
    A,B=gg*a,gg*b;E2=rd((ss-a)*(ss-b))
    P4=ley(L4,rr);P3=ley(L3,rr)
    phi=qmon(rd(Az(P4,3,z)*P3-Az(P3,3,z)*P4),rr-z,3)
    ib,ij=invc(ha),invc(hb)
    def K(V):return rd((B-rr)*ib*Az(V,3,A)+(rr-A)*ij*Az(V,3,B))
    def shape(V):
        f=formal(rd((B-A)*Az(V,3,q)-Az(h4,4,ss)*Az(K(V),3,q)),gg)
        coef,rem=divs(f,E2)
        assert not rem and rd(E2*coef)==f
        return coef
    s0,s1=shape(P4),shape(phi)
    assert rd(s0-(b-a)*d)==0
    U=rd(s0*phi-s1*P4);V=K(U)
    assert rd(In(U)+s0/Q(2800))==0
    T=formal(rd(2*Az(U,3,c)*Az(V,3,x)-k*Az(U,3,x)*Az(V,3,c)),gg)
    e3=rd((yy-a)*(yy-b)*(yy-ss));hy=Az(h4,4,yy)
    C5=rd(-j*hy+cross*e3);F5=rd(ea*hy-e3*pa)
    Araw=rd(C5.resultant(F5,5))
    A0,rem=divs(Araw,h4);assert not rem and rd(A0*h4)==Araw
    assert [deg(p) for p in (C5,F5,Araw,A0,T)]==[(0,3,4),(4,3,4),(16,20,0),(16,17,0),(20,4,6)]

    P5=rd((rr-A)*(rr-B)*(rr-q)*(rr-c)*(rr-x));U0=In(U);Ur=Az(U,3,z)
    def moments(P):
        return [rd(Ur*In(P*rr**i)-U0*Az(P,3,z)*z**i) for i in (2,1,0)]
    rows=[moments(P5)+[zY]]
    for h,e in ((ha,A),(hb,B),(Az(h4,4,ss),q)):
        pe=qmon(P5,rr-e,3)
        rows.append([rd(h*v) for v in moments(pe)]+[-Az(V,3,e)])
    cof=[rd(rows[0][j]*det(*[[row[i] for i in range(4) if i!=j] for row in rows[1:]])) for j in (0,1,2)]
    Zraw=rd(cof[0]-cof[1]+cof[2])
    Z,rem=divs(formal(Zraw,gg**6),E2)
    assert not rem and rd(gg**6*E2*Z)==Zraw
    assert (deg(Zraw),deg(Z))==((51,12,24),(45,10,24))
    print('exact source shape slope=(B0-A0)D(s); true retained terminal and signed Gram degree (20,4,6), (45,10,24)')
    print('exact first y-projection at (g,s) (16,20) divided by the genuine nonzero H4(s), yielding (16,17)')

    # Only six g-coefficients of B0 enter the symbolic zero-diagonal proof.
    U6=syl_truncated(C5,T)
    h=rd(ss**2-(6+4*tt)*ss+(57+100*tt)/17)
    assert gcds(h,h.derivative(4))==1 and cz(cz(A0,2,0),4,17)
    for v,n in ((A0,4),(U6,6)):
        for j in range(n):
            m=cz(v,2,j);hp=rd(h**(n-j));co,rem=divs(m,hp)
            assert not rem and rd(co*hp)==m
            if j==0:assert gcds(h,co)==1
    print('formal center over Q(t,u): original H4-divided parent in (g,h)^4 and 10x10 terminal Sylvester in (g,h)^6; exact cofactor units')
    return C5,F5,A0,T,Z,h4,U6


def modp(F,p,t,u):
    ctx=nmod_mpoly_ctx.get(('g','s','y'),p);co={}
    for (i,j,g,r,s,y),a in F.to_dict().items():
        assert not r and int(a.q)%p
        ii=(g,s,y);co[ii]=(co.get(ii,0)+int(a.p)*pow(int(a.q),-1,p)*pow(t,i,p)*pow(u,j,p))%p
    return ctx.from_dict(co)


def uni(f,p):
    assert f.degrees()[1:]==(0,0)
    return nmod_poly([f.to_dict().get((i,0,0),0) for i in range(f.degrees()[0]+1)],p)


def finite(system,place):
    p,t,u=place
    assert fmpz(p).is_prime() and (2*t*t-1)%p==(u**3-4*u*u-u+2)%p==0 and 4*t%p and (3*u*u-8*u-1)%p
    C,F,A,T,Z,H,L=[modp(f,p,t,u) for f in system]
    assert C.resultant(F,2)==A*H and A.degrees()==(16,17,0)
    assert [v.degrees() for v in (C,T,Z)]==[(0,3,4),(20,4,6),(45,10,24)]
    B=C.resultant(T,2);N=C.resultant(Z,2)
    assert (B.degrees(),N.degrees())==((80,34,0),(180,112,0))
    assert B%B.context().gen(0)**6==L
    a,b=uni(A.resultant(B,1),p),uni(A.resultant(N,1),p)
    assert (a.degree(),b.degree())==(1904,4852)
    X=nmod_poly([0,1],p)
    f,r=divmod(a,X**48);assert not r and f[0]
    h,u,v=f.xgcd(b);assert h==1 and f*u+b*v==1
    seq=[[int(c) for c in a.coeffs()] for a in (f,b,u,v)]
    digest=sha256((';'.join(','.join(map(str,v)) for v in seq)).encode()).hexdigest()
    print(f'{place}: full degree caps (1904,4852), physical gamma pair (1856,4852) leading {seq[0][-1]},{seq[1][-1]}; gcd=1, digest {digest}')
    return seq


def emit(seq):
    f,q,a,b=seq
    z=[0]*(max(len(f)+len(a),len(q)+len(b))-1)
    for x,y in ((f,a),(q,b)):
        for i,v in enumerate(x):
            for j,w in enumerate(y):z[i+j]+=v*w
    z[0]-=1
    assert all(0<=v<2**32-1 and v%193==0 for v in z)
    for name,v in zip(('f','q','a','b','quot'),(*seq,[i//193 for i in z])):
        print('def '+name+' : List Nat := '+str(v))


if __name__=='__main__':
    for v in (fmpq_poly([-1,0,2]),fmpq_poly([2,-1,-4,1])):assert v.factor()[1]==[(v,1)]
    system=build()
    for place in ((193,167,88),(1201,168,566)):
        seq=finite(system,place)
        if args.vectors and place==(193,167,88):emit(seq)
