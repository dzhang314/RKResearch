"""Full-degree good-place elimination for the remaining physical four-group geometry."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from os import environ
import sys
import sympy as S
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

D=Path(__file__).resolve().parent
P=Path(environ.get("F11_FORWARD_DIR",
          D.parent/"erk12-f11-real-dense-six-three-contacts"))
assert sha256((P/"model.py").read_bytes()).hexdigest()==\
    "deaaa444a303d313f5f0e9a6c0a309e04cedf116f11ca0b89312dd6e38a12e16"
sys.path.insert(0,str(P))
from model import f,v,sigma,A,B,HA,HB,Q,F,T,X,l0

raw=S.Poly(f,T)
assert raw.degree()==56 and raw.is_irreducible
rat=S.Rational

def radau(k):
    G=S.Matrix(k,k,lambda i,j:rat(1,i+j+2))
    r=-S.Matrix(k,1,lambda i,_:rat(1,i+k+2))
    coeff=list(G.inv()*r)+[S.S.One]
    assert all(sum(a*rat(1,i+j+2) for j,a in enumerate(coeff))==0 for i in range(k))
    return coeff

R5,R6=radau(5),radau(6)
P4=list(permutations(range(4)))

def place(p,k):
    assert S.isprime(p)
    fp=fmpz_mod_poly_ctx(p)
    f0=fp(list(map(int,reversed(raw.all_coeffs()))))
    assert f0.degree()==56 and f0(k)==0 and f0.derivative()(k)!=0
    def pol(q):
        z=0
        for j in range(max(-1,q.degree()),-1,-1):
            a=q.get((j,),0)
            z=(z*k+int(a.numerator)*pow(int(a.denominator)%p,-1,p))%p
        return z
    def fval(u):return pol(u.numer)*pow(pol(u.denom),-1,p)%p
    def coeff(P,n):return [fval(P.get((i,),F.zero)) for i in range(n)]
    def ev(co,x):
        z=0
        for a in reversed(co):z=z*x+a
        return z
    x,ss=fval(Q),fval(sigma)
    assert all(u%p for u in (k,k-2,fval(v),fval(v)-2,fval(l0),ss,ss-1,x,x-1,x-ss))
    aa,bb=coeff(A,5),coeff((X-1)**2*B,5)
    assert ev(aa,x)%p==ev(bb,x)%p==0
    ha,hb=ev(coeff(HA,6),x)%p,ev(coeff(HB,6),x)%p
    assert ha
    w=[(hb*a-ha*b)%p for a,b in zip(aa,bb,strict=True)]
    c2=w[4];c1=(w[3]+2*x*c2)%p;c0=(w[2]+2*x*c1-x*x*c2)%p
    assert c2 and (w[1]+2*x*c0-x*x*c1)%p==(w[0]-x*x*c0)%p==0
    iy=pow(c2,-1,p)
    poly=fp([c0*iy%p,c1*iy%p,1])
    assert poly.is_irreducible()
    ext=fq_default_ctx(modulus=poly,var="y")
    y=ext.gen()
    sctx=fq_default_poly_ctx(ext); ssym=sctx([0,1])
    assert all(y-z!=0 for z in (0,1,ss,x))
    def evS(coeff,f):
        z=sctx([0])
        for q in reversed(coeff):
            z=z*f+ext(int(q.p))/ext(int(q.q))
        return z
    Dhi=evS(R6,ssym*x)*evS(R5,ssym*y)-evS(R6,ssym*y)*evS(R5,ssym*x)
    assert Dhi.degree()==11
    Dh=[]
    for a in (ext(1),ext(ss)):
        # The three prescribed interior factors, before the free cubic.
        coeff0=[-ssym**3*(a*x*y),ssym**2*(a*x+a*y+x*y),-ssym*(a+x+y),sctx([1])]
        gram=[]
        for i in range(4):
            row=[]
            for j in range(4):
                g=sctx([0])
                for l,c in enumerate(coeff0):
                    n=i+j+l+2
                    g+=c/(n*(n+1))
                row.append(g)
            gram.append(row)
        det=sctx([0])
        for perm in P4:
            z=sctx([1])
            for i,j in enumerate(perm):z*=gram[i][j]
            if sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2:det-=z
            else:det+=z
        assert det.degree()==12
        g=det.gcd(Dhi)
        Dh.append(g.degree())
    return poly,Dh

if __name__=="__main__":
    q,g=place(127,50)
    assert [int(q[i]) for i in range(3)]==[52,52,1]
    assert g==[0,0]
    print("Good simple degree-56 place: p=127, Theta=50, irreducible y^2+52*y+52")
    print("Full degrees 12 and 11; resultant unit for both restored-contact choices")
