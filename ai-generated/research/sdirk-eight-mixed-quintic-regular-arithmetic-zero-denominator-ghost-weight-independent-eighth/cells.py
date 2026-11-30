"""Fixed places, all suffix components, and both head signs at the degree-180 diagonal."""
from ghost import *
from flint import nmod_poly as P
PL=((977,574,106),(1129,934,926))
def combine(fs,p):
 q=fs[0];
 for m in range(1,40):
  h=sum((pow(m,i,p)*a for i,a in enumerate(fs[1:])),P([],p));
  if q.gcd(h)==1:return q,h,m
 raise AssertionError('no separating unit')
def cells(planes,vec):
 q,js,divy,ins,rho,h=ordered();from receipts import keep
 for p,g,v in PL:
  hh=P([int(a)%p for a in h.coeffs()],p);assert hh.degree()==180 and hh.gcd(hh.derivative())==1 and not int(hh(g));Z=P([0,1],p);vs=[int(a) for a,e in (2*Z**2-1).roots()];us=sorted(int(a) for a,e in (Z**3-4*Z*Z-Z+2).roots());assert set(vs)=={v,p-v} and len(us)==3;assert int(fv(rho,p,v,0,g)[0])==0 and int(fv(rho,p,p-v,0,g)[0])!=0
  t=fv(js,p,v,0,g);j=fv(ins,p,v,0,g);G=t.gcd(j);assert (t.degree(),j.degree(),G.degree())==(3,6,1);s=root(G,p);Y0=fv(q,p,v,0,g,s);V=fv(divy,p,v,0,g,s);Ystar=Y0.gcd(V);assert (Y0.degree(),V.degree(),Ystar.degree())==(2,2,1);y0=root(Ystar,p);ys=sorted((int(a),e) for a,e in Y0.roots());assert len(ys)==2 and all(e==1 for a,e in ys);La=lambda c:sum(int(Q(a).p)*pow(int(Q(a).q),-1,p)*pow(c,k,p) for k,a in enumerate(f.L4))%p;assert La(g*(2+2*v)) and La(g*(3+4*v));print('complete original diagonal fiber',p,g,v,s,y0,'two true fifth roots',ys,'full s,y grades 3,6; 2,2',flush=True)
  for idx,u in enumerate(us):
   for i,vi in enumerate((p-v,v)):
    a,b=planes(p,vi,u,g);assert (a.degree(),b.degree())==(41,68);gg=a.gcd(b);assert gg==(Z-s if i else 1)
    if i:
     a,rr=divmod(a,Z-s);b,qq=divmod(b,Z-s);assert rr.is_zero() and qq.is_zero() and a.gcd(b)==1
    n='p'+str(p)+'clock'+str(idx)+str(i);keep(n,p,a,b)
   for i,(y,ee) in enumerate(ys):
    W=vec(p,v,u,g,s,y);fs=[det(*ws) for ws in combinations(W,3)]
    if y==y0:
     ff=[]
     for z in fs:
      z,r0=divmod(z,Z);assert r0.is_zero();ff.append(z)
     fs=ff
    assert fs[0].degree()==(2 if y==y0 else 3);a,b,mm=combine(fs,p);n='p'+str(p)+'ratio'+str(idx)+str(i);keep(n,p,a,b);print('physical sixth and seventh shared-status independent ratio',p,u,y,'exact zero-ratio compensation',int(y==y0),'first grade',a.degree(),'mixed row',mm,flush=True)
def smallcells(planes):
 from receipts import keep
 H=early();GG={977:(457,228,970),1129:(514,579,603)}
 for p,_,v in PL:
  x=NP([0,1],p);us=sorted(int(a) for a,e in (x**3-4*x*x-x+2).roots());assert len(us)==3
  for j,(h,g) in enumerate(zip(H,GG[p])):
   f=NP([int(z)%p for z in h.coeffs()],p);assert f.degree()==h.degree() and f.gcd(f.derivative())==1 and int(f(g))==0
   for i,vi in enumerate((v,p-v)):
    for l,u in enumerate(us):
     a,b=planes(p,vi,u,g);assert (a.degree(),b.degree())==(41,68) and a.gcd(b)==1;keep('p'+str(p)+'small'+str(j)+str(i)+str(l),p,a,b)
   print('all six original coefficient embeddings on small diagonal',p,g,h.degree(),'full 41,68 clock grades',flush=True)
