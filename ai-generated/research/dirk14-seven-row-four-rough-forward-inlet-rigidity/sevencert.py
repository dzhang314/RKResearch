from sevenexact import *
import sevenexact as core
from sevengatesfinal import get_formulas
from fractions import Fraction
from itertools import combinations
def nn(s):
 t=Fraction(s);return A(t.numerator)/t.denominator
forms=[([ (i,j,nn(t))for i,j,t in a],[ (i,j,nn(t))for i,j,t in b]) for a,b in get_formulas()]
def sv(q,ret=False):
 x,e,s,n,m,k=q
 def val(a):return sum((x**i*e**j*v for i,j,v in a),D(Z))
 y,z,fx,fy,cq=[val(a)/val(b)for a,b in forms];c=[v/e for v in[D(Z),D(O),x,y,z,e]];v=lin([[a**j for a in c]for j in range(6)],[D(O)/(j+1)for j in range(6)]);F=-(v[1]+v[2]*fx+v[3]*fy)/v[4]
 rr=[s*w for w in c[1:5]];f=[D(O),fx,fy,F];pc=hull(rr)
 from math import prod
 for j,a in enumerate(rr):
  zz=[w for i,w in enumerate(rr)if i!=j];p=hull(zz);d=prod((a-w for w in zz),start=D(O))
  for i,u in enumerate(p):pc[i]=pc[i]+k*f[j]*u/d
 qr=mul(hull([D(Z),D(O),s,n,m]),pc);out=[cq]+[sum((v/(j+i+1)for i,v in enumerate(qr)),D(Z))for j in range(5)]
 if ret:return c,f,v,pc,out
 return out
def cv(seed):
 n=6;core.WIDTH=n;u=list(map(A,seed))
 def vj(u):
  fd=sv([D(a,[O if j==i else Z for j in range(n)])for i,a in enumerate(u)]);return M([[q.v]for q in fd]),M([q.d for q in fd])
 for k in range(8):
  f,j=vj(u);u=[(v-d).mid()for v,d in zip(u,j.solve(f).entries())]
 f,J=vj(u);I=M([[b.mid()for b in row]for row in J.tolist()]).inv();rad=A('1e-130');B=[b+A(0,rad)for b in u];f2,J2=vj(B);lip=max(sum(abs(y).upper()for y in row)for row in (M([[int(i==j)for j in range(n)]for i in range(n)])-I*J2).tolist());off=max(abs(y).upper()for y in (I*f).entries());assert rad*lip+off<rad
 return B,(off,lip,J2.det())
def verify(seed,vr):
 q,cert=cv(seed);x,e,s,n,m,k=q;c,f,w,pz,_=sv(list(map(D,q)),True);pc=P([a.v for a in pz]);v=[isolated(pc,z)for z in vr];sites=[Z,s,n,m,O,*v]
 for j,a in enumerate(sites):
  for b in sites[:j]:nz(a-b)
 ww=M([[t**j for t in sites]for j in range(9)]).solve(M([[O/(j+1)]for j in range(9)])).entries()
 for z in ww:nz(z)
 for j in range(14):assert 0 in sum((t*a**j for t,a in zip(ww,sites)),Z)-O/(j+1)
 r=O*2/3;t=[r/e]+[a.v for a in c[1:5]];cs,ff,rs,wt,ka,lo=roweval(list(map(D,t)));aa=[z.v for z in ff];sc=k/(s**4*nz(aa[2]));old=t+[s,n,m,sc]
 for wv,fv in zip(aa[2:6],f):assert 0 in wv/aa[2]-fv.v
 for cc,fa in zip(t[1:],aa[2:6]):
  assert 0 in pc(s*cc)-sc*s**4*fa
  for z in sites:nz(s*cc-z)
 for ll in lo:assert 0 in ll.v
 assert 0 in rs[-1][-1].v
 print('x,e,s,n,m,physical P(first rough)',*[a.str(12)for a in q]);print('radius=1e-130 center residual, Lipschitz bound, determinant',*[a.str(9)for a in cert]);print('four virtual roots',*[a.str(11)for a in v]);print('quadrature through powers 0..13, minimum weight modulus',min(abs(a).lower()for a in ww).str(9));print('signed quadrature output weights',sum(wwi<0 for wwi in ww),'negative');print('original prefix tree counts',origprefix(old)[0])
 return q,pc,sites,ww,t,rs,aa
if __name__=='__main__':
 verify(['.3621774742','1.51480129','1.72820193','.07634531','.24218913','-.030278'],['1.56615947','.9001326969','.7028087793','.4657695093'])
