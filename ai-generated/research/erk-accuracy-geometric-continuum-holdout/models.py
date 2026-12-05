"""Five new geometric/optimization/continuum mechanisms, exact arithmetic DAGs."""
from core import *
from dataclasses import dataclass
from functools import reduce

def matmul(A,B):
 return [[sum(a*b for a,b in zip(r,col))for col in zip(*B)]for r in A]
def trans(A):return [list(z)for z in zip(*A)]
def eye(n):return [[Q(i==j)for j in range(n)]for i in range(n)]
def diag(v):return [[x if i==j else Q(0)for j,x in enumerate(v)]for i in range(len(v))]
def madd(A,B,s=1):return [[x+s*y for x,y in zip(a,b)]for a,b in zip(A,B)]
def flat(A):return [x for row in A for x in row]
def mscale(A,s):return [[x*s for x in a]for a in A]
def inv(A):
 n=len(A);B=[list(map(Q,r))+v for r,v in zip(A,eye(n))]
 for i in range(n):
  k=next(k for k in range(i,n)if B[k][i]);B[k],B[i]=B[i],B[k];u=B[i][i];B[i]=[x/u for x in B[i]]
  for j in range(n):
   if i!=j:
    u=B[j][i];B[j]=[a-u*b for a,b in zip(B[j],B[i])]
 return [r[n:]for r in B]
def givens(n,i,j,r):
 r=Q(r);c=(1-r*r)/(1+r*r);s=2*r/(1+r*r);G=eye(n);G[i][i]=G[j][j]=c;G[i][j]=-s;G[j][i]=s
 return G
def qstr(z):return [str(Q(v))for v in z]
def mstr(A):return [qstr(r)for r in A]
def mats(z):return [list(map(Q,r))for r in z]
class Node:
 __slots__=('P','i')
 def __init__(self,P,i):self.P=P;self.i=i
 def __add__(self,x):return self.P.op('add',self,x)
 __radd__=__add__
 def __sub__(self,x):return self.P.op('sub',self,x)
 def __rsub__(self,x):return self.P.op('sub',x,self)
 def __neg__(self):return self.P.op('mul',-1,self)
 def __mul__(self,x):return self.P.op('mul',self,x)
 __rmul__=__mul__
 def __truediv__(self,x):return self.P.op('div',self,x)
 def __rtruediv__(self,x):return self.P.op('div',x,self)
class Builder:
 def __init__(self,d):
  self.d=d;self.ops=[('input',i)for i in range(d)];self.idx={};self.constants={}
 def emit(self,k):
  if k not in self.idx:self.idx[k]=len(self.ops);self.ops.append(k)
  return Node(self,self.idx[k])
 def node(self,v):
  if isinstance(v,Node):assert v.P is self;return v
  q=Q(v);z=self.emit(('const',str(q)));self.constants[z.i]=q;return z
 def op(self,k,a,b):
  a,b=self.node(a),self.node(b);A=self.constants.get(a.i);B=self.constants.get(b.i)
  if A is not None and B is not None:
   return self.node(A+B if k=='add'else A-B if k=='sub'else A*B if k=='mul'else A/B)
  if k=='add'and A==0:return b
  if k in ('add','sub')and B==0:return a
  if k=='mul':
   if A==0 or B==0:return self.node(0)
   if A==1:return b
   if B==1:return a
  if k=='div'and B==1:return a
  return self.emit((k,a.i,b.i))
 def finish(self,f):
  r=[self.node(x).i for x in f([Node(self,i)for i in range(self.d)])]
  return {'ops':self.ops,'outputs':r}
class Program:
 def __init__(self,m):
  self.d=m['dimension'];self.m=m;self.ops=m['program']['ops'];self.out=m['program']['outputs']
  self.const={i:Q(a[0])for i,(k,*a)in enumerate(self.ops)if k=='const'}
 def evaluator(self,C=None):
  d=self.d;ops=self.ops;out=self.out;const={i:(C(x)if C else x)for i,x in self.const.items()}
  def f(y):
   z=list(y)
   for i,(k,*a)in enumerate(ops[d:],d):
    if k=='const':z.append(const[i]);continue
    x,v=z[a[0]],z[a[1]]
    v=x+v if k=='add'else x-v if k=='sub'else x*v if k=='mul'else x/v
    z.append(v)
   return tuple(z[i]for i in out)
  return f
 def polynomial(self):
  def clean(r):return {k:v for k,v in r.items()if v}
  z=[{(i,):Q(1)}for i in range(self.d)]
  for i,(k,*a)in enumerate(self.ops[self.d:],self.d):
   if k=='const':r={():self.const[i]} if self.const[i]else {}
   else:
    x,y=z[a[0]],z[a[1]]
    if k in ('add','sub'):
     r=x.copy()
     for m,v in y.items():r[m]=r.get(m,0)+(v if k=='add'else -v)
    elif k=='mul':
     r={}
     for m,v in x.items():
      for n,w in y.items():
       M=tuple(sorted(m+n));r[M]=r.get(M,0)+v*w
    else:
     if set(y)!={()}:return None
     r={m:v/y[()]for m,v in x.items()}
   z.append(clean(r))
  return [z[i]for i in self.out]

AQR=mats([[0,1,'-1/4',0],[0,0,'3/4','1/2'],[0,0,0,-1],[0,0,0,0]])
def qr_rhs(y):
 X=[list(y[2*i:2*i+2])for i in range(4)];AX=matmul(AQR,X);S=matmul(trans(X),AX)
 R=[[S[0][0],S[0][1]+S[1][0]],[0,S[1][1]]]
 return flat(madd(AX,matmul(X,R),-1))
def qr_states():
 H=mscale(mats([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]),Q(1,2))
 Z=[]
 for k,r in enumerate(map(Q,['0','1/7','-1/5','2/7','-2/5','3/8'])):
  G=givens(4,k%4,(k+1)%4,r);X=matmul(G,[[row[0],row[1]]for row in H])
  assert matmul(trans(X),X)==eye(2)
  Z.append({'y':qstr(flat(X))})
 return Z

def spd_rhs(y):
 a,b,c,u,v,w=y;det=a*c-b*b
 P=[[c/det,-b/det],[-b/det,a/det]];V=[[u,v],[v,w]];R=matmul(matmul(V,P),V)
 return [u,v,w,R[0][0],R[0][1],R[1][1]]
def sympack(P):return [P[0][0],P[0][1],P[1][1]]
def spd_states():
 LAM=[Q(3,4),Q(-1,2)];Z=[]
 for k,r in enumerate(map(Q,['1/7','-1/4','2/7','1/3','-2/5','3/8'])):
  L=[[1+Q(k%3,8),Q(0)],[Q((-1)**k*(k+2),16),Q(3,4)+Q(k,16)]]
  O=givens(2,0,1,r);W=matmul(L,O);P=matmul(W,trans(W));V=matmul(matmul(W,diag(LAM)),trans(W))
  assert P[0][0]>0 and P[0][0]*P[1][1]-P[0][1]**2>0
  assert matmul(P,V)!=matmul(V,P)
  Z.append({'y':qstr(sympack(P)+sympack(V)),'factor':mstr(W),'eigenvalues':qstr(LAM)})
 return Z

COST=(2,3,6)
def central_rhs(y):
 x=y[:3];lam,mu=y[3:];s=[c-lam for c in COST];is0=[1/a for a in s]
 ld=mu*sum(is0)/sum(a*b for a,b in zip(x,is0))
 return [(a*ld-mu)*b for a,b in zip(x,is0)]+[ld,-mu]
def central_states():
 Z=[]
 for l in map(Q,['-1','0','1/4','1/2','1','5/4']):
  s=[Q(c)-l for c in COST];mu=1/sum(1/a for a in s);x=[mu/a for a in s]
  assert sum(x)==1 and all(a*b==mu for a,b in zip(x,s))
  Z.append({'y':qstr(x+[l,mu])})
 return Z

NS=8
def shallow_rhs(y):
 H=y[:NS];u=y[NS:];a=[x*v for x,v in zip(H,u)];b=[h+v*v/2 for h,v in zip(H,u)]
 D=lambda X:[-(X[(i+1)%NS]-X[(i-1)%NS])/2 for i in range(NS)]
 return D(a)+D(b)
def shallow_states():
 waves=[list(map(Q,[0,2,3,2,0,-2,-3,-2])),list(map(Q,[2,1,0,-1,-2,-1,0,1]))];Z=[]
 for k in range(6):
  H=[1+Q(k,32)+waves[0][(i+k)%NS]/(8 if k%2 else 12)+waves[1][i]/16 for i in range(NS)]
  u=[waves[1][(i+2*k)%NS]/(4 if k%2 else 6)+waves[0][i]/16+Q(k-2,32)for i in range(NS)]
  assert min(H)>0;Z.append({'y':qstr(H+u)})
 return Z

NX,NV=6,5;VEL=tuple(Q(i-2,2)for i in range(NV));DV=Q(1,2)
def gravity_matrix():
 M=[[Q(-2 if i==j else 1 if (i-j)%NX in (1,NX-1)else 0)+Q(1,NX)for j in range(NX)]for i in range(NX)]
 B=inv(M);P=[[Q(i==j)-Q(1,NX)for j in range(NX)]for i in range(NX)]
 C=matmul(B,P);E=[[-(C[(i+1)%NX][j]-C[(i-1)%NX][j])/8 for j in range(NX)]for i in range(NX)]
 assert all(sum(r)==0 for r in E) and all(sum(r)==0 for r in trans(E))
 return E
EF=gravity_matrix()
def vlasov_rhs(y):
 f=[list(y[i*NV:(i+1)*NV])for i in range(NX)];rho=[sum(r)*DV for r in f]
 E=[sum(a*b for a,b in zip(r,rho))for r in EF]
 F=[]
 for i in range(NX):
  g=[0]+[(f[i][j]+f[i][j+1])*E[i]/2 for j in range(NV-1)]+[0]
  F.extend([-v*(f[(i+1)%NX][j]-f[(i-1)%NX][j])/2-(g[j+1]-g[j])/DV for j,v in enumerate(VEL)])
 return F
def vlasov_states():
 Z=[];wave=(0,1,2,0,-1,-2);base=tuple(map(Q,['1/8','3/8','1/2','3/8','1/8']))
 for k in range(6):
  X=[base[j]*(1+Q(wave[(i+k)%NX],6 if k%2 else 10))+Q((j-2)*wave[(2*i+k)%NX],64)+Q(k,128)for i in range(NX)for j in range(NV)]
  assert min(X)>0;Z.append({'y':qstr(X)})
 return Z

def make():
 specs=[
 ('continuous-qr-nonnormal','matrix numerical linear algebra','continuous ordered QR factorization on a Stiefel manifold',qr_rhs,qr_states,'1/16',
  ['https://doi.org/10.1137/06067818X','https://doi.org/10.1137/S0036142993247311'],
  'Q'+' prime = A Q - Q U(Q^T A Q), U upper triangular, diagonal unchanged and upper entry H_ij+H_ji. Constant nonnormal nilpotent 4x4 A, thin Q 4x2. Exact independent finite exponential plus positive-diagonal QR.',
  {'matrix':mstr(AQR),'rows':4,'columns':2}),
 ('spd-affine-geodesic','geometric numerical mathematics','affine-invariant SPD geodesic, conjugate momentum',spd_rhs,spd_states,'1/8',
  ['https://doi.org/10.1007/s41884-024-00146-z'],
  'P prime=V, V prime=V P^-1 V, symmetric 2x2 P,V. Noncommuting exact initial matrices, positive P. Independent reference via congruence of diagonal exponentials.',
  {'packedSymmetricCoordinates':['P00','P01','P11','V00','V01','V11']}),
 ('lp-logarithmic-central-path','optimization and continuation','logarithmic-barrier central path differentiating primal dual complementarity',central_rhs,central_states,'1/16',
  ['https://doi.org/10.1137/0801018','https://doi.org/10.3934/jimo.2018107'],
  'Simplex LP min c^T x, sum x=1, x>0, slack c_i-lambda. x_i s_i=mu, mu prime=-mu. Differentiate the constraints and solve for lambda prime; independent scalar monotone central-path root.',
  {'cost':list(COST),'coordinates':['x0','x1','x2','lambda','mu']}),
 ('smooth-shallow-water-primitive','continuum fluid dynamics','two characteristic wave families, conserved height and primitive velocity',shallow_rhs,shallow_states,'1/8',
  ['https://www.sciencedirect.com/science/article/pii/S0021999120305581','https://journals.ametsoc.org/view/journals/atsc/64/2/jas3837.1.xml'],
  'Smooth periodic 1D shallow water H prime=-D(H*u), u prime=-D(H+u^2/2). Eight sites, unit spacing/gravity; centered spatial difference. Illustrative smooth semidiscretization, no shock accuracy claim.',
  {'sites':NS,'spacing':'1','gravity':'1'}),
 ('stellar-vlasov-poisson-phase-grid','collisionless stellar dynamics','self-consistent nonlocal mean field and phase-space advection',vlasov_rhs,vlasov_states,'1/8',
  ['https://users.math.msu.edu/users/ycheng/papers/jeans.pdf','https://doi.org/10.1093/mnras/stu2308'],
  'Illustrative periodic spatial ring, bounded discrete velocities, zero velocity-face boundary flux, gravity field E=-D phi, Delta phi=(rho-mean rho)/4. Fixed centered conservative smooth transport, no continuum or long-time claim.',
  {'nx':NX,'nv':NV,'dx':'1','dv':str(DV),'velocities':qstr(VEL),'fieldMatrix':mstr(EF)})]
 out=[]
 for i,(id,dom,sub,f,states,h,src,formula,params)in enumerate(specs):
  Z=states();d=len(Z[0]['y']);P=Builder(d).finish(f)
  m={'id':id,'index':i,'domain':dom,'subtype':sub,'sources':src,'formulation':formula,'parameters':params,'dimension':d,'states':Z,'steps':qstr([Q(h),Q(h)/4,Q(h)/16]),'program':P}
  E=Program(m);q=[Q(j+2,d+2)for j in range(d)]
  # Independent literal matrix/flux implementation vs interned arithmetic program.
  assert tuple(f(q))==E.evaluator()(q),(id,'physical/DAG disagreement')
  rows=E.polynomial();m['polynomialDegree']=max(len(k)for row in rows for k in row)if rows is not None else None
  # Explicit mechanism invariants at exact initial states.
  for s in Z:
   y=list(map(Q,s['y']));v=E.evaluator()(y);assert tuple(f(y))==v
   if id.startswith('continuous-qr'):
    X=[y[2*j:2*j+2]for j in range(4)];G=[v[2*j:2*j+2]for j in range(4)]
    assert not any(flat(madd(matmul(trans(G),X),matmul(trans(X),G))))
   if id.startswith('lp-'):
    assert sum(v[:3])==0 and all((c-y[3])*a-x*v[3]==v[-1]for c,a,x in zip(COST,v[:3],y[:3]))
   if id.startswith('smooth-shallow'):
    assert sum(v[:NS])==sum(v[NS:])==0
   if id.startswith('stellar-'):assert sum(v)==0
  out.append(m)
 return out
def models():return json.loads((BASE/'models.json').read_text())
if __name__=='__main__':
 m=make();dump(BASE/'models.json',m);print([(z['id'],z['dimension'],len(z['program']['ops']),z['polynomialDegree'])for z in m])
