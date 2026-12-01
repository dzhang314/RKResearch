"""Original exceptional-axis lifts, physical W saturation, and the two complete large-field obstructions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import fmpz_poly as Z,fmpz_mpoly_ctx as ZZ,fmpq_poly as QQ,nmod_poly as F,fq_default_ctx as Kfield,fmpz_mod_poly_ctx as Mod
import json,sys,os
R=Path(__file__).resolve().parent;load=lambda n,p:SourceFileLoader(n,str(R.parent/p)).load_module();prev=load('coverR','sdirk-eight-depth-nine-source-rank-loss-candidate-diagonals/certify.py');ordinary=load('sourceR','sdirk-eight-depth-nine-source-only-finite-diagonals/certify.py');s=prev.source
def factors():return [Z(w['f'])for w in json.loads((prev.R/'controls.json').read_text())['factors']]
def coeffs(z):
 d=z.to_dict();return [Z([d.get((i,j),0)for i in range(z.degrees()[0]+1)])for j in range(13)]
def vals(Q,x):
 res=[]
 for q in Q:
  aa,bb=map(coeffs,q);a=Z([]);b=Z([])
  for v,w in reversed(list(zip(aa,bb))):
   if x=='u':a,b=b,a+2*b
   else:a,b=x*a,x*b
   a+=v;b+=w
  res.append((a,b))
 return res
def lift(f,vs,x):
 # The rational polynomial U(g) is the genuine root on the special component, not a modular guess.
 r=QQ(f);aa,bb=next((QQ(a)%r,QQ(b)%r)for a,b in vs if not (QQ(b)%r).is_zero());h,inv,_=bb.xgcd(r);assert h==1;u=(-aa*inv)%r
 assert ((u*u-2*u-1)%r).is_zero()and all(((QQ(a)+u*QQ(b))%r).is_zero()for a,b in vs)
 return u
def matrices(p,g,u,v):
 _,J=s.core(g,u,v);return [[int(z)%p for z in r]for r in J]
def clock(p,g,u,v):
 m=matrices(p,g,u,v);w=[(F([a,b],p),F([c,d],p))for a,b,c,d in m];ff=[a*d-b*c for i,(a,b)in enumerate(w)for c,d in w[i+1:]];G=reduce(lambda a,b:a.gcd(b),ff);assert max(f.degree()for f in ff)==2 and G.degree()==2
 out=[]
 for f,mm in sorted(G.factor()[1],key=lambda t:tuple(map(int,t[0]))):
  assert mm==1
  if f.degree()==1:K=Kfield(p,1);a=K(-int(f[0])*pow(int(f[1]),-1,p)%p)
  else:K=Kfield(modulus=Mod(p)(list(map(int,f))),var='a');a=K.gen()
  at=lambda t:sum((int(e)*a**j for j,e in enumerate(t)),K(0));A,D=next((x,y)for x,y in w if not at(y).is_zero());d=-at(A)/at(D);assert all((at(x)+at(y)*d).is_zero()for x,y in w)
  t=ordinary.physical(K,K(g),K(u),K(v),a,d);t.update(factor=list(map(int,f)),d=list(map(int,d.to_list())));out.append(t)
 return out
def main():
 QQs=prev.polys();C=ZZ.get(('g','v','u'));gg,vv,uu=C.gens();co,_=s.core(gg,uu,vv);core=co[0]//(gg**4*uu**3*(uu-1)**2*(uu-2)*vv**3*(vv-1)**2*(vv-2));W=s.o.integral(s.o.N(s.o.N(s.o.head(gg,uu),gg),gg),s.o.N(s.o.head(gg,vv),gg));quot,rest=divmod(core,W);assert rest.is_zero() and quot.degrees()==(16,9,9)
 L=[];allf=factors();masks=[2,'u','W','S',1,0];places=[[(1009,86),(1033,55)],[(1009,688),(1033,999)],[(1009,940),(1033,1026)],[(1009,727),(1033,970)],[(1009,400),(1033,777)],[(1009,861),(1153,1117)]]
 for k,(f,x,ps)in enumerate(zip(allf,masks,places)):
  if x not in ('W','S'):
   root=lift(f,vals(QQs,x),x);orig=dict(num=list(map(int,root.numer())),den=int(root.denom()))
  else:orig=None
  logs=[]
  for p,g in ps:
   fg=F(list(map(int,f)),p);assert fg.degree()==f.degree()and int(fg(g))==0 and int(fg.derivative()(g))!=0
   us=sorted(int(b)for b,e in F([-1,-2,1],p).roots()if e==1);assert len(us)==2;parts=[]
   for u in us:
    v=F([0,1],p);qs,_=s.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);q=[t//h for t in qs];assert all(t*h==s0 for t,s0 in zip(q,qs));degs=[t.degree()for t in q];assert max(degs)==12
    if x=='W':
     w=s.o.integral(s.o.N(s.o.N(s.o.head(g,u),g),g),s.o.N(s.o.head(g,v),g));assert w.degree()==3
     new,r=divmod(q[0],w);assert r.is_zero();q[0]=new
    elif orig:
     z=orig['den'];assert z%p!=0;ggu=int(F(orig['num'],p)(g))*pow(z,-1,p)%p
     if u==ggu:
      z0=u if x=='u'else x;ds=[divmod(w,v-z0)for w in q];assert all(r.is_zero()for _,r in ds);q=[t for t,_ in ds]
    G=reduce(lambda a,b:a.gcd(b),q);assert G.degree()<=1
    site=dict(u=u,deg=degs,gcd=list(map(int,G)))
    if not G.is_one():
     assert x=='S' and G.degree()==1;z0=(-int(G[0]))%p;site.update(v=z0,parts=clock(p,g,u,z0))
    parts.append(site)
   assert sum('v'in r for r in parts)==(x=='S');logs.append(dict(p=p,g=g,parts=parts))
  print('irreducible original diagonal factor',k+1,'degree',f.degree(),'mask',x,'both complete simple places',ps,'fourth factor degrees',[[len(t['factor'])-1 for a in z['parts']for t in a.get('parts',[])]for z in logs])
  L.append(dict(k=k,mask=x,original=orig,places=logs))
 j=json.dumps(L,sort_keys=True,separators=(',',':'))+'\n';path=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':path.write_text(j)
 else:assert path.read_text()==j
if __name__=='__main__':main()
