"""Physical determinant pencil, paid exact minors and finite affine elimination."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,nmod_mpoly_ctx as MM,fmpz_poly as Z,nmod_poly as F
from hashlib import sha256
D=Path(__file__).resolve().parent;R=D.parent
S=SourceFileLoader('rankOneOriginalMinors',str(R/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')).load_module()
K=ZZ.get(('g','u','v'));g,u,v=K.gens();A=S.A
def pos(t):return t//(t.content()if t.leading_coefficient()>0 else -t.content())
def div(t,h):
 q,r=divmod(t,h);assert r.is_zero();return q
def swap(t):return K.from_dict({(i,k,j):x for(i,j,k),x in t.to_dict().items()})
def digest(z):return sha256(repr(sorted((tuple(map(int,k)),int(a))for k,a in z.to_dict().items())).encode()).hexdigest()
def source():
 _,J=S.q.m.core(g,u,v);a,b,c=J
 for i,k in enumerate((0,2,1,3)):
  assert swap(a[i])==a[k] and swap(b[i])==b[k] and swap(c[i])==b[k]-c[k]
 o=S.q.m.o;W=pos(o.integral(o.N(o.N(o.head(g,u),g),g),o.N(o.head(g,v),g)));assert W.degrees()==(7,3,3) and W==swap(W)
 def minor(i,j,k,l):return J[i][k]*J[j][l]-J[i][l]*J[j][k]
 U=u**3*(u-1)**2*(u-2);V=v**3*(v-1)**2*(v-2)
 def un(i,j,k,l,d):return pos(div(minor(i,j,k,l),d))
 x=un(0,1,1,2,g**3*(u-v)*W);z=un(0,1,1,3,g**2*V*W);zr=un(0,1,2,3,g**2*U*W)
 assert x==swap(x) and zr==swap(z)
 y=un(0,2,1,3,g**3*V);h=un(0,1,0,3,g**3);j=un(0,2,1,2,g**3)
 def sym(z):return pos(S.symmetric(z))
 E=[sym(x),sym(z+zr),sym(div(z-zr,u-v)),sym(div(y-swap(y),u-v)),sym(h+swap(h)),sym(j+swap(j))]
 assert [q.degrees()for q in E]==[(9,8,8),(9,9,6),(9,8,5),(16,11,8),(16,12,12),(17,12,12)]
 return E
def drop(q):
 return A.from_dict({(i,j):v for(i,j,k),v in q.to_dict().items()})
def plane(E):
 e,f,h=E[:3];P,Q=[pos(drop(e.resultant(k,2)))for k in(f,h)];c=P.gcd(Q);G,T=A.gens();L=pos(div(c,G**5))
 assert c.degrees()==(41,12)and L.degrees()==(36,12)and(P.degrees(),Q.degrees())==((114,72),(105,64));assert div(P,c).gcd(div(Q,c)).degrees()==(0,0)
 print('original plane degrees',P.degrees(),Q.degrees(),'exact gcd = numeric * gamma^5 * (36,12); L digest',digest(L),flush=True)
 return L
def monic_check(E):
 a=E[0].to_dict();assert all(j==0 for i,j,k in a if k==8);h=Z([a.get((i,0,8),0)for i in range(10)]);fs=[A.from_dict({(i,j):c for(i,j,k),c in z.to_dict().items()if not k})for z in E[:3]]
 assert h.degree()==9
 for f,z in ((fs[0],fs[1]),(fs[0],fs[2]),(fs[1],fs[2])):
  r=f.resultant(z,1);ds=r.to_dict();u=Z([ds.get((i,0),0)for i in range(r.degrees()[0]+1)]);h=h.gcd(u)
 assert h.degree()==0
 print('pi^8 coefficient depends on gamma only; its gcd with all three original sigma-resultants at pi=0 is constant',flush=True)
def read_inputs():
 E=source();monic_check(E);L=plane(E);return E,L
def original_inners(E):
 a=E[2];W=[pos(drop(a.resultant(b,2)))for b in E[3:]]
 assert [f.degrees()for f in W]==[(136,73),(172,96),(177,96)]
 print('original three entire pi-resultants',[(q.degrees(),digest(q))for q in W],flush=True);return W
def red(q,p):
 a=MM.get(('g','s'),p);return a.from_dict({k:int(c)%p for k,c in q.to_dict().items()})
def outer(L,W,p):
 c,r=red(L,p),red(W,p);assert c.degrees()==L.degrees()and r.degrees()==W.degrees()
 v=c.resultant(r,1);a=v.to_dict();return F([int(a.get((i,0),0))for i in range(v.degrees()[0]+1)],p)
