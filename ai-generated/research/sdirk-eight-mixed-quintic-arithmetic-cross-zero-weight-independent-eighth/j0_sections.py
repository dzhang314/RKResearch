"""Independent original-weight finite-place gates, with no derivative-row construction or evaluation."""
from pathlib import Path
import sys
from functools import reduce,lru_cache
from hashlib import sha256
from j0_height import *

from collections import defaultdict
from residue_tools import factors,mod
sys.path.append(str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth'))
from common import box as pbox, assemble,TR
from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz,fmpq_poly

def sp(F,C,p,t0,u0,s0):
    a=defaultdict(int)
    for (i,j,k,l,m),v in F.to_dict().items():
        a[l,k]=(a[l,k]+mod(v,p)*pow(t0,i,p)*pow(u0,j,p)*pow(s0,m,p))%p
    return C.from_dict(a)
def monval(K,G,v,u,s,slopes):
 A=K(2+2*v);B=K(3+4*v);y=K(6+4*v-s);s=K(s);m=K(1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;den=-K(4)/3+2*(A+B)-2*A*B;hh=(A*B-(A+B+A*B)*s+(1+(A+B)/2)*s*s-s**3/3)/den
 assert not ha.is_zero() and not hb.is_zero()
 Y=(A,B,s,y);es=[G*i for i in Y];x=1-G;c=x-G*u
 L=lambda x:x**4-2*x**3+K(9)/7*x*x-K(2)/7*x+K(1)/70
 C=lambda x:x**3-K(3)/2*x*x+K(3)/5*x-K(1)/20
 kernel=lambda a,b:1+12*(a-K(1)/2)*(b-K(1)/2)+180*(a*a-a+K(1)/6)*(b*b-b+K(1)/6)+2800*C(a)*C(b)
 cols=[[e*L(e),-L(e),C(e)] for e in es];rows=[]
 for E,M in slopes:
  ww=[hh*hh*M*M/ha**2,hh*hh*M*M/hb**2,M*M,hh*hh*E*E];ds=[K((-1)**(3-i))*reduce(lambda a,b:a*b,[Y[j]-Y[k] for k,j in combinations(range(4),2) if i not in (k,j)],K(1))*ww[i]*(L(x)*kernel(c,e)-L(c)*kernel(x,e)) for i,e in enumerate(es)]
  rows.append([sum((a*b[j] for a,b in zip(ds,cols)),K(0)) for j in range(3)])
 return rows
def ggsl():
 (EA,ET,PA,PT,_,_,_),(A,B,_,_,_,H,*_)=geometry('arithmetic');y0=6+4*tt-ss;lhs=Az(H,4,y0);s3=(y0-A)*(y0-B)*(y0-ss)
 return [(shrink(Az(h,5,y0)),shrink(rd(Az(h,5,y0)*lhs-s3*Az(a,5,y0)))) for h,a in ((EA,PA),(ET,PT))]
def roots(p,t):
    J,*_=arithmetic_extra()
    D=[0]*4
    for (i,j,k,l,m),v in J.to_dict().items():
        assert not(j or k or l)
        D[m]=(D[m]+mod(v,p)*pow(t,i,p))%p
    return [int(s) for s,e in nmod_poly(D,p).roots() if e==1]
def uni(F,p):
    assert F.degrees()[0]==0
    return nmod_poly([int(F.to_dict().get((0,k),0)) for k in range(F.degrees()[1]+1)],p)

def local(p,t0,u0,s0,ctrl=None):
    J,M,D,geo=parents()
    A,B,y,a,b,q,qq,c,x,hs=geo
    N=nmod_mpoly_ctx.get(('z','g'),p)
    spec=lambda F:sp(F,N,p,t0,u0,s0)
    ds=[spec(a) for a in D]
    assert [a.degrees() for a in ds]==[(3,20),(2,19),(2,19)]
    Ex=ds[0].resultant(ds[1],0)
    F,U,(d1,d2,dg)=exact()
    assert all(d%p for d in (d1,d2,dg))
    X,Z=uni(spec(F),p),uni(spec(U),p)
    assert X==uni(Ex,p)*((d1*d1*d2**3)%p)
    assert X.degree()==85 and Z.degree()==72
    assert Z.gcd(uni(ds[0].resultant(ds[2],0),p)).degree()==Z.degree()
    cols=[[spec(a) for a in r0] for r0 in M];slopes=[(spec(a),spec(b)) for a,b in ggsl()]
    def det(A,B,C):
        return sum(((A[j]*B[k]-A[k]*B[j])*C[i] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))), A[0]*0)
    Gds=factors(Z)
    out=[]
    for f,e in Gds:
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))),var='g')
        P=fq_default_poly_ctx(K);G=K.gen();assert sum((K(int(a))*G**j for j,a in enumerate(f.coeffs())),K(0)).is_zero()
        def read(F):
            a=[K(0)]*(F.degrees()[0]+1)
            for (i,j),v in F.to_dict().items():a[i]+=K(int(v))*G**j
            return P(a)
        X=[[read(v) for v in row] for row in cols]
        gg=[(read(a)[0],read(b)[0]) for a,b in slopes];rows=monval(K,G,t0,u0,s0,gg)
        if ctrl is not None:
            ow,axes,RX=ctrl(K,G,t0,u0,s0);assert rows==ow and gg==axes and RX==X;rows=ow;X=RX
        X+= [[P(a) for a in v] for v in rows];hs=[read(spec(v)) for v in D]
        pd=[z.degree() for z in hs]
        raw=[det(*[X[i] for i in ids]) for ids in combinations(range(len(X)),3)];vgs,uunit=pbox(K,P,hs+raw,[3,2,2]);assert vgs.degree()==0 and pd==[3,2,2]
        initial=hs[0]
        for z in hs[1:]+[det(*[X[i] for i in ids]) for ids in combinations(range(7),3)]:initial=initial.gcd(z)
        gv=[read(spec(v))[0] for v in (g,x-a,x-b,c-a,c-b,x-q,c-q,geo[-1])];assert all(not w.is_zero() for w in gv);note=uunit
        for q0 in gv:note*=q0
        assert not note.is_zero();out.append((f,e,pd,initial.degree(),int(note.norm())%p))
    R=nmod_poly([1],p)
    for f,e,_,_,_ in out:R*=f
    assert all(int(v)%p for f,e,pd,i,v in out);lc=int(Z.leading_coefficient());answer=[(f,v*lc%p) for f,e,pd,j,v in out]
    print('original arithmetic cross-zero projection field and derivative-free ratio audit',p,t0,u0,s0,'gamma degree',Z.degree(),'factor count',len(out),'genuine ordinal-only residuals',[(f.degree(),j) for f,e,w,j,v in out if j],'new residuals 0',flush=True)
    assemble(p,R,answer,'field'+str(p)+'Fourth'+str(s0),'j0MonicArithmetic')
    return out
