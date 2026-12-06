"""Exact interval certificate for all four stability scores of real min17 ERK11."""
from interval_profile import *
from math import comb
from importlib import util
def check(S,base):
 spec=util.spec_from_file_location('base_stability',Path(base)/'stability.py');M=util.module_from_spec(spec);spec.loader.exec_module(M)
 neg=M.prove_negative;ev=M.peval;add=M.padd;scale=M.pscale
 ctx.prec=448;R=[ball(x)for x in S['R']];n=len(R)-1
 def bisect(p,l,h,inc=True):
  lo,hi=map(Q,(l,h));assert (ev(p,cv(lo))<0 and ev(p,cv(hi))>0)if inc else (ev(p,cv(lo))>0 and ev(p,cv(hi))<0)
  for _ in range(250):
   m=(lo+hi)/2;v=ev(p,cv(m))
   if v.contains(0):break
   if (v>0)==inc:hi=m
   else:lo=m
  assert hi-lo<Q(1,10**60)
  return lo,hi
 # Negative real axis. R(-x) decreases from one through minus one.
 P=[v*(-1)**j for j,v in enumerate(R)];P[0]+=1
 rlo,rhi=bisect(P,'4.032','4.033',False)
 real=neg([v*j for j,v in enumerate(P)if j],Q(0),rhi)
 # Imaginary axis. The first five even coefficients vanish by ordinary
 # order eleven. Factor v^6 from |R(i sqrt(v))|²-1, v=y².
 C=[]
 for k in range(6,n+1):
  C.append(sum((R[j]*R[2*k-j]*(-1)**(k+2*k-j)for j in range(max(0,2*k-n),min(n,2*k)+1)),arb(0)))
 assert C[0]<0
 vlo,vhi=bisect(C,'2.11','2.12',True)
 imag=neg([-j*a for j,a in enumerate(C)if j],Q(0),vhi)
 H=ball((vlo,vhi)).sqrt();r=ball((rlo/2,rhi/2))
 # For any circle parameterization, express the squared modulus as a
 # polynomial in x=cos(theta). F coefficients q_k correspond w^k.
 T=[[arb(1)],[arb(0),arb(1)]]
 for k in range(2,n+1):T.append(add([arb(0)]+scale(T[-1],2),scale(T[-2],-1)))
 def trig(q):
  V=[sum((x*x for x in q),arb(0))-1]
  for k in range(1,n+1):
   v=2*sum((q[j]*q[j+k]for j in range(n+1-k)),arb(0));V=add(V,scale(T[k],v))
  return V
 # Half-disk boundary at the imaginary reach. The semicircle polynomial
 # vanishes at x=0, and dividing by x gives strictly positive on [-1,0].
 V=trig([v*H**j for j,v in enumerate(R)]);assert V[0].contains(0)
 half=neg([-u for u in V[1:]],Q(-1),Q(0))
 # The straight imaginary diameter is already certified by Q(v)<0.
 # Tangent disk at half the real reach: factor 1-x² at boundary endpoints.
 q=[sum((R[j]*comb(j,k)*r**j*(-1)**(j-k)for j in range(k,n+1)),arb(0))for k in range(n+1)]
 V=trig(q);G=[arb(0)]*(len(V)-2)
 for j in range(len(V)-1,1,-1):
  v=-V[j];G[j-2]=v;V[j-2]-=v;V[j]=arb(0)
 assert V[0].contains(0) and V[1].contains(0)
 tan=neg(G,Q(-1),Q(1))
 out={'negativeRealReach':[str(rlo),str(rhi)],'negativeRealReachFloat':float((rlo+rhi)/2),
  'imaginaryReach':interval(H),'imaginaryReachFloat':float(H.mid()),
  'halfDiskRadius':interval(H),'halfDiskRadiusFloat':float(H.mid()),
  'tangentDiskRadius':[str(rlo/2),str(rhi/2)],'tangentDiskRadiusFloat':float((rlo+rhi)/4),
  'firstImaginaryCoefficient':str(C[0]),'realDerivativeNegative':real,'imaginaryFactoredDerivativePositive':imag,'halfDiskArcQuotientPositive':half,'tangentDiskBoundaryQuotientNegative':tan,
  'geometryImplementationSourceSha256':sha(Path(base)/'stability.py'),
  'scope':'Exact endpoint root isolation; Bernstein polynomial sign proofs on whole segments. Half disk radius equals imaginary reach; tangent disk radius equals half negative real reach by maximum modulus and sharp endpoint obstructions.'}
 return out
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--geometry-base',required=True,type=Path);a=a.parse_args();S=gzread('scores.json.gz')['RKResearchERK11-min17'];Z=check(S,a.geometry_base)
 dump('stability.json',Z);print({k:v for k,v in Z.items()if 'Float'in k});print({k:v['segments']for k,v in Z.items()if isinstance(v,dict)})
