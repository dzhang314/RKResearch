"""A certified isolated common root of three actual scalar/coprofile constraints."""
from pathlib import Path
from itertools import combinations
from functools import reduce
from flint import arb,arb_mat,fmpq,ctx
import sys
P=Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-second-radius'
sys.path.insert(0,str(P))
from general_cofactor import kernel,PolyOps

ctx.prec=320
q=fmpq

class Jet:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=arb(v)
        self.g=(arb(0),)*3 if g is None else tuple(map(arb,g))
    def __neg__(self):return Jet(-self.v,[-u for u in self.g])
    def __add__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v+w.v,[a+b for a,b in zip(self.g,w.g)])
    __radd__=__add__
    def __sub__(self,w):return self+(-w)
    def __rsub__(self,w):return (-self)+w
    def __mul__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v*w.v,[u*w.v+self.v*v for u,v in zip(self.g,w.g)])
    __rmul__=__mul__
    def __truediv__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        assert w.v>0 or w.v<0
        t=self.v/w.v
        return Jet(t,[(u-t*v)/w.v for u,v in zip(self.g,w.g)])
    def __rtruediv__(self,w):return Jet(w)/self
    def __eq__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return self.v==w.v and self.g==w.g
    def sqrt(self):
        assert self.v>0
        v=self.v.sqrt()
        return Jet(v,[u/(2*v)for u in self.g])

Z,O=Jet(0),Jet(1)
nz=lambda x:x.v>0 or x.v<0
op=PolyOps(Z,O,nz)
im=lambda p:sum((a/(2*j+1)for j,a in enumerate(p)),Z)

def expression(args,guards=False):
    a,b,c=[Jet(x,[int(i==j)for j in range(3)])for i,x in enumerate(args)]
    T=op.pro([[Z,O],[-O,O],[-a,O],[-b,O],[-c,O]])
    d=im([Z]+T)/im(T)
    V=op.pro([[-b,O],[-c,O],[-d,O]])
    J=op.scale(op.pro([[-O,O],[-O,O],[O-3*a,2*O]]),-O/12)
    m=2*(3*O-7*a)/105
    u=-im(V)*m/im(op.mul(V,J))
    _,p,k,qq,qs,ps,F=kernel(a,b,c,d,u,Z,O,nz)
    L=[F([Z]*i+[O])for i in range(4)]
    det=lambda x,y:x[0]*y[1]-x[1]*y[0]
    C=[det(L[1],L[2]),-det(L[0],L[2]),det(L[0],L[1])]
    shift=[sum((C[i]*L[i+1][j]for i in range(3)),Z)for j in range(2)]
    E=u*(O-3*d)+2*d*d
    Y=O+(2*u-3*O)*d
    third=E*C[1]+Y*(C[0]+d*C[2])
    if guards:
        scalar=(Z,O,a,b,c,d)
        assert all(t.v>0 and t.v<1 for t in scalar[2:])
        validate=lambda u,m: u.v>m or u.v<(-m)
        ss=(*scalar,Jet(q(1,25)),Jet(q(9,25)),Jet(q(3,5)))
        assert all(validate(x-y,q(1,40))for x,y in combinations(ss,2))
        assert u.v>0 and u.v<1
        assert all(validate(u*u-x,q(1,40))for x in (*ss,Jet(q(1,4))))
        weights=[]
        for i,x in enumerate(scalar):
            w=op.pro([[-y,O]for j,y in enumerate(scalar)if j!=i])
            den=reduce(lambda a,b:a*b,(x-y for j,y in enumerate(scalar)if j!=i),O)
            weights.append(im(w)/den)
        assert all(validate(x,q(1,50))for x in weights)
        r=d.sqrt()
        assert max(k for k,z in enumerate(C)if validate(z,q(1,1000)))>=0
        assert validate(op.val(C,u),q(1,1000))
        assert validate(op.val(C,-r),q(1,1000))
        xx=(O+u)/2;yy=(O-r)/2;zz=(O+r)/2
        assert validate(xx-yy,q(1,20)) and validate(yy/3-zz,q(1,20))
        print("All scalar/cardinal, raw proper-gap, P2 rank, and actual contact cofactor guards are strict.",flush=True)
    return shift+[third],(a,b,c,d,u,C)

def jac(xs,guards=False):
    rr,meta=expression(xs,guards)
    return arb_mat([[u.v]for u in rr]),arb_mat([list(u.g)for u in rr]),meta

def mid(x):
    return x.mid().fmpq()

def prepare():
    C=[q(x,10**17) for x in (29139534997685096,12919142800104957,38736615617130804)]
    for _ in range(5):
        F,J,_=jac(list(map(arb,C)))
        s=J.inv()*F
        C=[u-mid(s[i,0])for i,u in enumerate(C)]
    return C

def certify():
    C=prepare()
    r=q(1,10**30)
    V0,J0,_=jac(list(map(arb,C)))
    H=J0.inv()
    Y=arb_mat([[arb(mid(H[i,j]))for j in range(3)]for i in range(3)])
    assert Y.det()>0 or Y.det()<0
    qq=[arb(x)+arb(0,r)for x in C]
    _,Jb,m=jac(qq,True)
    M=arb_mat([[int(i==j)for j in range(3)]for i in range(3)])-Y*Jb
    ys=Y*V0
    assert all(ys[i,0].abs_upper()<arb(r/4)for i in range(3))
    assert all(sum((M[i,j].abs_upper()for j in range(3)),arb(0))<arb(q(1,4))for i in range(3))
    print("Rational-centred radius 10^-30 cube: witnessed self-map and sup-norm Banach contraction < 1/4.",flush=True)
    print("Squared radii displays",*[arb(x).str(18,radius=False)for x in C],flush=True)
    print("Derived last square and paired U displays",*[x.v.str(18,radius=False)for x in m[3:5]],flush=True)
    return C,r,qq,m

if __name__=="__main__":
    certify()
