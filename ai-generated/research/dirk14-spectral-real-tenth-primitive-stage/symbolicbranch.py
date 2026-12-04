# Symbolically verify the spectral branch with the ninth node at -alpha/beta.
from basis import sc
import norm as ar
from norm import Q,P,M,R,E,X,be,s,JP,Ps,B,Qs,K
Kmat=[p+ar.al*X**i+be*X**(i+1)for i,p in enumerate(ar.ks)]
def interp(xs,ys):
 z=P([])
 for k,x in enumerate(xs):
  e=P([1])
  for j,w in enumerate(xs):
   if k!=j:e=e*(X-w)/(x-w)
  z+=e*ys[k]
 return z
def cof(v):
 H=M([[Kmat[k][j]-(v if k==j else 0)-(be if k+1==j else 0)for j in range(6)]for k in range(5)])
 return [(-1)**i*M([[H[k,j]for j in range(6)if j!=i]for k in range(5)]).det()for i in range(6)]
xs=[Q(i)for i in range(6)];vals=[cof(t)for t in xs];pm=[interp(xs,[v[j]for v in vals])for j in range(6)]
m=[R(v,pm[0])for v in pm]
def rr(z):return R(z)
def nu(g):return sum((m[i]*z for i,z in enumerate(g.coeffs())),R())
alpha=R(X);c9=(-alpha)/be
def det(H):
 return sum((H[0][i]*(H[1][j]*H[2][k]-H[1][k]*H[2][j])for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]),R())
H=[[nu(p*X**j)for j in range(4)]for p in ar.wpol]+[[R(1),c9,c9**2,c9**3]]
ma=[v[:3]for v in H];de=det(ma);jj=[]
for i in range(3):jj.append(det([v[:i]+[-z[3]]+v[i+1:]for v,z in zip(ma,H)])/de)
j0,j1,j2=jj;ar.c1=(j2+c9)/s;ar.c0=(j1+j2*c9+c9**2)/(s*s);a=E(0,1);b=-ar.c1-a
mj=sum((v*m[i]for i,v in enumerate(jj+[R(1)])),R())
ks=[nu(ar.K2*X**i)for i in range(3)]
def mk(t):
 v=t*s;return (v*mj)/(1800*(ks[2]+(j2+v)*ks[1]+(j1+j2*v+v**2)*ks[0]))
fa,fb=mk(a),mk(b);fc=mk(c9/s)
ea,wa=ar.v(Ps,Qs,a,fa),ar.v(JP,B,a,fa);sigma=wa[0]/ea[0]
eta=[(sigma*e-w)/(fa*ar.ev(K,a))for e,w in zip(ea,wa)]
eb,wb=ar.v(Ps,Qs,b,fb),[w+fb*ar.ev(K,b)*o for w,o in zip(ar.v(JP,B,b,fb),eta)]
D=sum((ea[i]*(eb[j]*wb[k]-eb[k]*wb[j])for i,j,k in[(0,1,2),(1,2,0),(2,0,1)]),E())
assert not D.a.n and not D.b.n
