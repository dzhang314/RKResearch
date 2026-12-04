"""Eliminate the literal raw at physical 13 over the fixed characteristic-zero field."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import K,roots,monic,J,ev,orbits,sp,rem,ctx,T,M,ZERO,ONE,lead,prod,combinations,lru_cache
from polynomial import P0
from flint import fmpq_poly
from itertools import permutations
from functools import reduce
import sys
def det(a):
 if len(a)==1: return a[0][0]
 return sum(((-1)**i*rem(q*det([r[:i]+r[i+1:] for r in a[1:]])) for i,q in enumerate(a[0]) if q),ZERO)
def DT(cfs): # coefficient vector in first variable T
 a=[{} for _ in range(cfs.degrees()[0]+1)]
 for (i,j,k),w in cfs.terms():a[i][0,j,k]=w
 return [ctx.from_dict(z) for z in a]
def tout(h): # K[M] conversion
 co=[{} for _ in range(h.degrees()[1]+1)]
 for (i,j,k),v in h.terms():assert not i;co[j][k]=v
 return P0([K(fmpq_poly([r.get(k,0) for k in range(max(r)+1)])) if r else K(0) for r in co])
def norm(d,p0):
 # d monic in T; build the four multiplication columns in K[M][T]/d
 v=rem(p0%d);mat=[]
 for k in range(4):
  cc=DT(v) if v else [];mat.append(cc+[ZERO]*(4-len(cc)));v=rem((T*v)%d)
 return tout(det(mat))
def specialize(h,rho):
 a=[{} for _ in range(h.degrees()[0]+1)]
 for (i,j,k),v in h.terms():a[i][k]=a[i].get(k,0)+v*(rho.w[0]**j)
 return P0([K(fmpq_poly([r.get(k,0) for k in range(max(r)+1)])) if r else K(0) for r in a])
def build(pi):
 oo=[roots[i] for i in pi];ss=[1-i for i in oo];nd=[K(0),*roots,K(1)];f=monic(nd[:-1]);G=[J(f,i) for i in oo]
 def card(i):
  f=monic(k for k in nd if i!=k);return [w/ev(f,i) for w in f]
 ls=[card(i) for i in oo];bt=[J(l,K(1)) for l in ls]
 a,b=oo[:2];y,x=ss[-2:];t,u=M,T
 f6=[[bt[j]*(J(l,i)-G[j]*J(l,a)/G[0])/bt[k] for k,l in enumerate(ls)] for j,i in enumerate(oo)]
 f7=[[bt[j]*(J(l,i)-G[j]*(J(l,a)*(i-b)/(G[0]*(a-b))+J(l,b)*(i-a)/(G[1]*(b-a))))/bt[k] for k,l in enumerate(ls)] for j,i in enumerate(oo)]
 def bary(ii):return [1/prod((ss[k]-ss[j] for j in ii if k!=j),start=K(1)) if k in ii else K(0) for k in range(5)]
 d=bary(range(1,5));e=bary((0,2,3,4));zz=[t*sp(sj)-u for sj in ss]
 hmat=[[sp(f6[j][i]*d[i])-(zz[j]*sp(d[j]) if i==j else ZERO) for i in range(1,5)] for j in range(1,5)]
 D=det(hmat);D=rem(D*sp(1/lead(D)[1]));assert DT(D)[-1]==ONE
 hdn=y*y*(y/x-K(3)/2);hen=-x*x/2
 def data(row):
  g=[None]+[(-1)**i*det([rr[:i]+rr[i+1:] for k,rr in enumerate(hmat) if k!=row]) for i in range(4)]
  # affine polynomial L reconstructed from its known last two values in homogeneous form
  hh=[rem(g[3]*sp(hdn*(s-x)/(y-x))*zz[3]-g[4]*sp(hen*(s-y)/(y-x))*zz[4]) for s in ss]
  # second grade-six selector; two moments eliminate its missing scale g1
  aa=[None]+[sp(f6[j][0]*e[0]) for j in range(1,5)]
  bb=[None]+[sum((rem(sp(f6[j][i]*e[i])*g[i]) for i in range(1,5)),ZERO) for j in range(1,5)]
  qo=ZERO
  for j,k in combinations(range(1,5),2):
   ww=[i for i in range(1,5) if i not in (j,k)]
   qo+=rem(sp(ss[k]-ss[j])*rem(g[ww[0]]*g[ww[1]])*rem(aa[j]*bb[k]-aa[k]*bb[j]))
  cm=[None]+[rem(prod((g[k] for k in range(1,5) if k!=j),start=ONE)) for j in range(1,5)]
  ca=sum((rem(cm[j]*aa[j]) for j in range(1,5)),ZERO);cb=sum((rem(cm[j]*bb[j]) for j in range(1,5)),ZERO)
  # zero-raw grade-seven selector and its grade-eight folded relay
  outs=[None,None]+[sum((rem(sp(f7[j][i]*d[i])*zz[i]*g[i]) for i in range(1,5)),ZERO) for j in range(2,5)]
  po=rem(hh[2]*outs[2]+rem(g[2]*zz[2])*rem(sp(hdn)*outs[3]+sp(hen)*outs[4]))
  def extra(i,j):
   pp=oo[i];other=oo[j];d0=monic([K(0),K(0),pp,pp]);pc=monic(oo[k] for k in range(5) if k not in (i,j));cf1=sp(J(d0,pp)*ev(pc,pp)*bt[i]);cf2=sp(J(d0,other)*ev(pc,other)*bt[j])
   # each Ω_i/β_i = A_i/B_i, with index 0 temporarily using ca*g_0+cb=0 without dividing by ca
   def frac(k):
    if k==3:return (sp(hdn),ONE)
    if k==4:return (sp(hen),ONE)
    if k==0:return (rem(hh[0]*ca),-rem(zz[0]*cb))
    return hh[k],rem(zz[k]*g[k])
   h1,p1=frac(i);h2,p2=frac(j);return rem(cf1*rem(h1*p2)+cf2*rem(h2*p1))
  return qo,po,extra
 return D,data
def run(pi,debug=False):
 D,data=build(pi);assert specialize(D,K(0))(K(0));ds=[data(i) for i in (0,3)]
 fs=[norm(D,F) for qq,pp,ex in ds for F in (qq,pp)]
 h=reduce(lambda a,b:a.gcd(b),fs);pred=P0([-1,5])*P0([-1,2])**2
 print('PROJECT',''.join(map(str,pi)),[n.degree() for n in fs],h.degree(),h==pred/pred.c[-1],flush=True)
 assert h==pred/pred.c[-1]
 for rr in [K(1)/5,K(1)/2]:
  common=specialize(D,rr)
  for qq,pp,ex in ds:common=common.gcd(specialize(qq,rr)).gcd(specialize(pp,rr))
  assert common==P0([0,1])
  ct=0
  for i,j in permutations(range(5),2):
   if {i,j}=={3,4}:continue
   sg=common
   for _,_,ex in ds:sg=sg.gcd(specialize(ex(i,j),rr))
   if sg.degree()!=0:print('FAIL',pi,rr,i,j,sg.degree(),flush=True)
   assert sg.degree()==0;ct+=1
  print('FIBRE',''.join(map(str,pi)),'1/'+str(5 if rr==K(1)/5 else 2),'raw-reflection=0',ct,flush=True)
if __name__=='__main__':
 for pi in orbits():run(pi)
