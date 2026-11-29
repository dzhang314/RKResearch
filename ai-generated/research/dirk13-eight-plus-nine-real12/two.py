"""Two-dimensional real algebraic definition, certified by rigorous interval Newton."""
from flint import arb as B,arb_mat as Mat,ctx
from math import prod
ctx.dps=130
class D:
 __slots__=('q','u','v')
 def __init__(self,q=0,u=0,v=0):self.q=ball(q);self.u=ball(u);self.v=ball(v)
 def __add__(a,b):
  b=d(b);return D(a.q+b.q,a.u+b.u,a.v+b.v)
 __radd__=__add__
 def __neg__(a):return D(-a.q,-a.u,-a.v)
 def __sub__(a,b):return a+-d(b)
 def __rsub__(a,b):return d(b)+-a
 def __mul__(a,b):
  b=d(b);return D(a.q*b.q,a.q*b.u+a.u*b.q,a.q*b.v+a.v*b.q)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=d(b);assert 0 not in b.q,b.q;q=a.q/b.q;return D(q,(a.u-q*b.u)/b.q,(a.v-q*b.v)/b.q)
 def __rtruediv__(a,b):return d(b)/a
 def __pow__(a,n):
  if n==0:return D(1)
  x=a.q**(n-1);return D(x*a.q,n*x*a.u,n*x*a.v)
 def sqrt(a):
  assert a.q>0;q=a.q.sqrt();return D(q,a.u/(2*q),a.v/(2*q))
def ball(x):return x if isinstance(x,B)else B(x)
def d(x):return x if isinstance(x,D)else D(x)
def solve(A,b):
 A=[[d(q)for q in row]for row in A];b=[d(q)for q in b];n=len(A)
 M=Mat([[q.q for q in row]for row in A]);Y=M.solve(Mat([[v.q]for v in b]))
 V=M.solve(Mat([[getattr(b[i],j)-sum(getattr(A[i][k],j)*Y[k,0]for k in range(n))for j in ('u','v')]for i in range(n)]))
 return [D(Y[i,0],V[i,0],V[i,1])for i in range(n)]
def polfrom(roots):
 a=[D(1)]
 for t in roots:a=[(a[k-1]if k>0 else 0)-(t*a[k]if k<len(a)else 0)for k in range(len(a)+1)]
 return a
def geom(r,t):
 U=[D(1),r*r,t*t];mm=polfrom(U)
 h=[sum(val/(2*(k+l)+1)for k,val in enumerate(mm))for l in range(4)]
 p,a=solve([[h[0],h[1]],[h[1],h[2]]],[-h[2],-h[3]])
 delta=(a*a-4*p).sqrt();u=((-a-delta)/2).sqrt();v=((-a+delta)/2).sqrt()
 nodes=[*U,u*u,v*v];ww=[]
 for i,xi in enumerate(nodes):
  L=polfrom(nodes[:i]+nodes[i+1:]);ww.append(sum(q/(2*k+1)for k,q in enumerate(L))/(2*prod(xi-nodes[j]for j in range(5)if i!=j)))
 return [(1-r)/2,(1-v)/2,(1-u)/2,(1-t)/2,(1+t)/2,(1+u)/2,(1+v)/2,(1+r)/2,D(1)],[ww[i]for i in(1,4,3,2,2,3,4,1,0)]
jcols=[12,10,14,0,11,5,9,4,13,3,8,2,7];irows=[8,3,11,0,10,13,4,2,6,7,9,1,12]
def times(A,v):return [sum(a*b for a,b in zip(row,v))for row in A]
def dual(M,v):return times(zip(*M),v)
def evalf(s,t,r=D('1/2'),keep=False):
 x,w=geom(r,t);y=[1-v for v in x];a=s;b=3*s/2;B0=[v*(v-a)*(v-b)for v in x];S=[2*h*(3*v*v-2*(a+b)*v+a*b)for v,h in zip(x,B0)];F=[v*v for v in B0]
 DD=[prod(x[i]-x[j]for j in range(8)if j!=i)for i in range(8)]
 G=[w[7]*y[7]**3*DD[7]*B0[7]/(6*h*b)for h,b in zip(DD,B0[:8])]+[D(0)];g=[a/b for a,b in zip(G,w)]
 W=[[wi*v**k for wi,v in zip(w,y)]for k in range(7)];U=[[b*xi**k for b,xi in zip(B0,x)]for k in (0,1,3,4)]
 N=[[D(0)for _ in range(9)]for _ in range(9)];h=y[7]
 for j in range(7):
  yy=y[j];cc=(g[j]-yy**3/6)/(h*(h-yy));dd=yy/2-h*cc/yy
  N[j][j]=dd;N[7][j]=w[j]*cc/w[7];N[8][j]=w[j]*(yy-cc-dd)/w[8]
 N[7][7]=h/2;N[8][7]=w[7]/w[8]*h/2
 for i,row in enumerate(N):row[0]+=(F[i]-sum(v*ss for v,ss in zip(row,S)))/S[0]
 # Five adjoints on 4-point last stages: the unique 'unpaid' scalar as a second divided difference.
 J=[q-z/4 for q,z in zip(dual(N,W[3]),W[4])];H=dual(N,G);L4=list(range(5,9));h2=sum(g[i]/prod(y[i]-y[j]for j in L4 if i!=j)for i in L4)
 e=[(H[i]-h2*J[i])/G[i]for i in (5,6,7)];e2=(e[0]-e[1])*(y[6]-y[7])-(e[1]-e[2])*(y[5]-y[6])
 e5=[q-z/5 for q,z in zip(dual(N,W[4]),W[5])];yg=[z*t for z,t in zip(y,G)];hy=dual(N,yg)
 res=times(U,J)+times(U,H)+times(U[:3],e5)+times(U[:3],hy);M=[];V=[]
 for j in range(1,6):
  v=[q[j]-q[0]*S[j]/S[0]for q in U]
  for l in range(j+3,9):
   L=[j,j+1,j+2,l];b=[1/prod(y[i]-y[k]for k in L if k!=i)for i in L]
   h0=sum(q*g[i]for i,q in zip(L,b));h1=sum(y[i]for i in L);h2i=sum(q*y[i]*g[i]for i,q in zip(L,b))
   M.append(v+[z*h0 for z in v]+[z*h1 for z in v[:3]]+[z*h2i for z in v[:3]])
   V.append((j,L,b))
 CC=[list(row)for row in zip(*M)]
 aa=solve([[CC[i][j]for j in jcols]for i in irows],[-res[i]for i in irows])
 ff=res[5]+sum(a*CC[5][j]for a,j in zip(aa,jcols))
 if not keep:return ff,e2
 for val,jj in zip(aa,jcols):
  j,L,b=V[jj];ra=S[j]/S[0]
  for i,z in zip(L,b):
   q=val*z/w[i];N[i][j]+=q;N[i][0]-=ra*q
 J=[q-z/4 for q,z in zip(dual(N,W[3]),W[4])]
 # J/G affine: second reverse slope fixed. b2 on first six kills B P4. At index5 solve explicitly for its multiplier.
 ell=J[6]/G[6]+(y[5]-y[6])*(J[6]/G[6]-J[7]/G[7])/(y[6]-y[7])
 b2=[1/(B0[i]*prod(x[i]-x[j]for j in range(6)if j!=i))for i in range(6)]+[D(0)]*3
 a2=[D(0)]*5+[1/(w[i]*prod(y[i]-y[j]for j in range(5,9)if j!=i))for i in range(5,9)]
 la=(G[5]*ell-J[5])/b2[5]
 for i in range(5,9):
  for j in range(6):N[i][j]+=la*a2[i]*b2[j]
 return ff,e2,N,G,W,U,x,w
def jf(s,t):return evalf(D(s,1,0),D(t,0,1))
def pack(sol):
 A=Mat([[q.u,q.v]for q in sol]);b=Mat([[q.q]for q in sol]);return A,b
def center(s):
 a,rad,e=s.mid_rad_10exp(64);return B(str(a)+'e'+str(e)),str(a)+'e'+str(e)
def cert(s,t,radius='1e-40',verbose=True):
 s,t=ball(s),ball(t)
 for _ in range(5):
  A,b=pack(jf(s,t));d=A.solve(b);s=(s-d[0,0]).mid();t=(t-d[1,0]).mid()
 s,sm=center(s);t,tm=center(t);rad=B(radius)
 J,f=pack(jf(s,t));B0=J.inv();B0=Mat([[B0[i,j].mid()for j in range(2)]for i in range(2)])
 Sr=s+B(0,rad.upper());Tr=t+B(0,rad.upper());JB,fb=pack(jf(Sr,Tr))
 E=Mat([[1,0],[0,1]])-B0*JB;c=B0*f;norm=max(sum(abs(E[i,j]).upper()for j in range(2))for i in range(2));shift=max(abs(v).upper()for v in c)
 assert norm<B('1/2') and shift<rad/2
 if verbose:print('certified centers',sm,tm,'box radius',radius,'norm',norm.str(6),'central correction',shift.str(6),'jac determinant',J.det().str(8),flush=True)
 return Sr,Tr
if __name__=='__main__':
 for s,t in [('0.3972518756858377','.5627747478357098'),('.6180126413605682','.48345294461252725')]:
  Sr,Tr=cert(s,t)
  out=evalf(D(Sr),D(Tr),keep=True)
  print('causal lower-triangular nine-new block; interval covers genuine simultaneous zero for both remaining scalar compatibilities.',flush=True)
