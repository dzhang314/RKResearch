"""Dimension and factor guards of the two universal equations, including ordered real boxes."""
from original import *
from pathlib import Path
from flint import fmpz_poly
import os,json,hashlib
ROOT=Path(__file__).resolve().parent;NAME='SDIRK8CleanFrontUniversalFifthClock'
def emit(p,t):
 if os.environ.get('RK8_EMIT')=='1':p.write_text(t)
 else:assert p.read_text()==t
def digest(z):return hashlib.sha256(repr(z).encode()).hexdigest()
def vec(A,B):
 u,c,d=A.xgcd(B);assert u==1 and c*A+d*B==1;p=A.modulus();vs=[[int(e) for e in z.coeffs()] for z in (A,B,c,d)];a,b,c,d=map(fmpz_poly,vs);corr=a*c+b*d-1;assert all(i>=0 and i%p==0 for i in corr.coeffs());return vs+[[int(e//p) for e in corr.coeffs()]]
def compact(z):return [[*map(int,e),int(c.p),int(c.q)] for e,c in sorted(z.to_dict().items())]
def negative(a,b,pos):
 # a+b/sqrt(2), or its conjugate, exactly
 if not pos:b=-b
 if b==0:return a<0
 if a==0:return b<0
 if a<0:return b<0 or b*b<2*a*a
 return b<0 and 2*a*a<b*b
def boxes(P):
 c=coefficients(P,0);di=can(c[1]*c[1]-4*c[0]*c[2]);assert di.degrees()[1:3]==(8,4)
 for n,pos,lo,hi,x,z in [('literal-plus',True,Q(1,4),Q(1,3),Q(0),Q(1,2)),('literal-minus',False,Q(1,4),Q(1,3),Q(4),Q(8))]:
  # map [lo,hi] and [x,z] by (lo+hi*g)/(1+g), (x+z*s)/(1+s)
  u=can(sum((q*(lo+hi*g)**j*(1+g)**(8-j)*(x+z*s)**k*(1+s)**(4-k)*v**t for (i,j,k,t),q in di.to_dict().items()),Z));dd=u.to_dict()
  margin=[(dd.get((0,j,k,0),0),dd.get((0,j,k,1),0)) for j in range(9) for k in range(5)]
  assert all(negative(a,b,pos) for a,b in margin)
  print('original real discriminant box, all 45 Bernstein signs negative',n,lo,hi,x,z,digest(compact(u)))
def select(xs,gr,p,rr):
 z=[spec(a,p,rr) for a in xs];assert [q.degree() for q in z]==gr
 assert z[0].gcd(z[1]).gcd(z[-1])==1
 for k in range(12):
  b=z[1]+k*z[2]
  if b.degree()==gr[1] and z[0].gcd(b)==1:return k,vec(z[0],b)
 assert False
def run():
 r={};data={};F=1680*g**4-840*g**3+180*g*g-20*g+1;E=6720*g**4-4200*g**3+1080*g*g-140*g+8
 assert F==1680*(g-Q(1,8))**4+Q(45,2)*(g-Q(11,72))**2+Q(149,2304)
 for st in (True,False):
  head='Star' if st else 'Arith';P,d,aa,bb=source(st); cs=coefficients(P,0); data[head]=compact(P)
  print('original pivot-free fifth determinant, reduced tridegree',head,tuple(map(int,P.degrees()[:3])),'terms',len(P.to_dict()),'front residual grades',list(map(lambda z:int(z.degrees()[2]),d)))
  if st:assert P==can(-v*(2*y-3*s+1)*(F*(y+s)-E))
  else:
   deg=[int(c.degrees()[2]) for c in cs];diag=[res(cs[i],cs[j],2,deg[i],deg[j]) for i,j in combinations(range(3),2)];assert [q.degrees()[1] for q in diag]==[16,12,12];boxes(P)
  ds=coefficients(d[0],2);assert len(ds)==3
  for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
   for w in vs:
    assert (2*w*w-1)%p==0
    tag='V'+str(w)+'At'+str(p)
    n,z=select(ds,[4]*3,p,w);r['pivot'+head+tag]=[p,z];print('fourth affine-law vertical-fiber guard',head,p,w,n,4)
    if st:
     f,e=spec(F,p,w),spec(E,p,w);assert f.degree()==e.degree()==4 and f.gcd(e)==1;r['starFactor'+tag]=[p,vec(f,e)]
    else:
     n,z=select(diag,[16,12,12],p,w);r['arithProjection'+tag]=[p,z];print('whole arithmetic fifth fiber nonzero, original projection grades',p,w,n,16,12,12)
 assert len(r)==16
 emit(ROOT/'polynomials.json',json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
 emit(ROOT/'receipts.json',json.dumps(r,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Small Bézout certificates for the support-free, pivot-free actual fifth clock. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8CleanFrontUniversalFifthClock
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 40*(p-1)^2 < base) && bounded 20 p f && bounded 20 p h &&
  bounded 20 p u && bounded 20 p v && bounded 40 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for name,(p,rows) in sorted(r.items()):
  ns=[]
  for j,row in enumerate(rows):
   assert len(row)<=(40 if j==4 else 20) and all((0<=e<2**40) for e in row)
   ns.append(hex(sum(e<<(40*i) for i,e in enumerate(row))))
  T+='theorem '+name+' : gate '+str(p)+' '+' '.join(ns)+' = true := by decide\n';print('packed source-checked Bezout certificate',name,digest(rows))
 emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),T+'end RKCert.Portable.'+NAME+'\nend\n')
if __name__=='__main__':run()
