"""Seventh physical support, with silent sixth. Factor each of the four brackets at the original padded head rows."""
import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from fibers import *
def seventh(E,Y,fr,p,v,g,nd,hs,z,alA,alT,t,fu,ft,fy,control=None):
 x=Y.gen();a,b,s,y=nd;ha,hb,h4,h5=hs;o=E(0);one=E(1);m=o if fr=='star' else E(1+6*v)/2;L4=L.leg(g*x)[0];ph=L.ips(x,nd,hs);la=L.ips(x,[a,b],[L4(a)/ha,L4(b)/hb]);laa=L.ips(x,[a,b],[one,(hb+m*ha)/hb]);ltt=L.ips(x,[a,b],[(a**3-a**4/4+2*ha)/ha,(b**3-b**4/4+2*hb+m*a**3)/hb]);zz=L4(z);ls=L4(s);assert not zz.is_zero() and not ls.is_zero() and h4.is_zero() and not h5.is_zero()
 def Ms(x,h):return [*L.ord3(x,h),x**4/4-x**3-2*h+ltt(x)*h+alT*(L4(x)-la(x)*h)]
 def moment(poly,mm):return sum((poly[i]*q for i,q in enumerate(mm)),mm[0]*0)
 def cov(x,h):return h+moment(ph,Ms(x,h))-laa(x)*h-alA*(L4(x)-la(x)*h)
 f=cov(x,o);q=cov(x,one)-f;lam0=-cov(z,o);assert f.degree()<=4 and q.degree()==1 and not lam0.is_zero() and q.gcd(f).degree()==0
 q0guard=f(-q[0]/q[1]);assert not q0guard.is_zero();E4=L.prod(Y.one(),[x-e for e in nd]);Dn=-f-q*ph
 def pay(G):
  assert all(G(e).is_zero() for e in nd);w,r=divmod(G,E4);assert r.is_zero() and w*E4==G;return w
 Dp=pay(Dn);assert Dn.degree()<=4
 def taps(early,clk,h):
  M=L.ord3(clk,h);return [moment(L.prod(Y.one(),[(x-d)/(e-d) for d in early if d!=e]),M[:len(early)]) for e in early]
 rows=[[],[m],taps(nd[:2],s,o),taps(nd[:3],y,h5)];k1=L.ips(x,[a,b,y],[-(nd[i]-s)*L4(nd[i])/hs[i] for i in (0,1,3)]);Bn=q*L4*(x-s)-f*k1;Bp=pay(Bn);assert Bn.degree()<=6
 def lift(A):return q*A(o)-f*(A(one)-A(o))
 def gen(typ):
  def value(c,h):return c*h if typ=='ch' else (L4(c) if typ=='l' else c**4)
  def diag(c,h):return value(c,h)-(c**5/5 if typ=='t' else o)
  f1=value(one,o);ed=[value(e,h) for e,h in zip(nd,hs)];pv=L.ips(x,nd,ed);phys=[diag(e,h)+2*h*f1+sum((w*d for w,d in zip(R,ed)),o) for e,h,R in zip(nd,hs,rows)];alpha=phys[2]/ls;k0=L.ips(x,[a,b,y],[(phys[i]-alpha*L4(nd[i]))/hs[i] for i in (0,1,3)])
  def v6(h):return diag(x,h)+2*h*f1+moment(pv,Ms(x,h))
  V70=diag(z,o)+moment(pv,Ms(z,o));An=lift(lambda h:v6(h)-alpha*L4-h*k0);Cn=Dn*(V70-alpha*zz)+lam0*(lift(lambda h:value(x,h))-q*pv);assert An.degree()<=6 and Cn.degree()<=5
  Ap,Cp=pay(An),pay(Cn);w=zz*(z-s)*Dp*Ap-Bp*Cp;assert w*E4**2==zz*(z-s)*Dn*An-Bn*Cn and w.degree()<=3;return w
 P=[gen(typ) for typ in ('ch','l','t')];assert P[0].degree()==3 and P[0].gcd(P[1]).gcd(P[2]).degree()==0
 def resultant(f,g):
  n=3;return L.det(E,[[f[j-i] if 0<=j-i<=n else o for j in range(2*n)] for i in range(n)]+[[g[j-i] if 0<=j-i<=n else o for j in range(2*n)] for i in range(n)])
 for j in range(5):
  rr=resultant(P[0],P[1]+j*P[2]);
  if not rr.is_zero():break
 assert not rr.is_zero();result=rr*P[0][3]*q[1]*q0guard*lam0*ls*zz*(z-s)*ha*hb*h5
 if control is not None:control(E,Y,fr,p,v,g,nd,hs,z,alA,alT,P,q,f)
 return result
if __name__=='__main__':
 for p,vs in [(20353,(2922,17431)),(25873,(11447,14426))]:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   for s,e in monic4fr(p,v,fr).roots():fibers(fr,re,p,v,int(s),hook=seventh)
