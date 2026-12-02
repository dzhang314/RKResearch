"""Original characteristic-zero E-line projection including its true z-infinity chart."""
from chart import *
from field import C,z,q,u,N,one,zero,coef,dg
from original import redtext,rootplaces,PL
from flint import nmod_poly as P,nmod_mpoly_ctx as MC,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as XC
from hashlib import sha256
from itertools import combinations
from math import comb
import json
def exact(i,places):
 ff,m=parametrise(C(q),C(u),z,i,C,lambda k:one/k,dg,C.euclidean_divrem)
 a,b,w0,j0,bc,dh=[m[k]for k in ('a','b','w0','j0','bc','dh')]
 assert dg(bc.gcd(dh))==0 and m['history']==(['zc']if i<3 else [])
 assert m['ab']==([1,2,1,1,0,1,3]if i<3 else[2,5,2,4,1,4,3])
 expected=([13,13,12,13,13]if i<3 else [28]*5);assert m['dsp']==[[n+j for j in range(5)]for n in expected]
 print('physical old label',i,'saturated a,b,r,j0,w0,B,delta degrees',m['ab'],'original paid contents',m['history'],m['rs'],m['ms'],flush=True)
 # Exact triangular coordinate substitution proves degree bounds on the resultant at infinity.
 centre=None
 for f in ff[:2]:
  G=[sum((f[k]*comb(k,j)*(-w0)**(k-j)*a**(4-k)for k in range(j,5)),zero)for j in range(5)]
  assert [dg(v)for v in G]==([13+j for j in range(5)]if i<3 else[24+2*j for j in range(5)])
  if i==3:
   n=-coef(G[3])[-1]/(4*coef(G[4])[-1]);assert centre is None or n==centre;centre=n
   J=[sum((G[k]*comb(k,j)*C(n)**(k-j)*z**(2*(4-k)) for k in range(j,5)),zero) for j in range(5)];assert [dg(v)for v in J]==[28+j for j in range(5)]
 cap=104 if i<3 else 176
 sha=sha256()
 def redact(v):
  out=[[],[]]
  for c in coef(v):
   t=repr(c);sha.update((t+'\n').encode());rr=redtext(t,places)
   for os,n in zip(out,rr):os.append(n)
  return out
 r=[[redact(s)for s in f]for f in ff];par=[redact(t)for t in (a,b,j0,w0,bc)]
 print('source coefficient digest for five original pencils and global E parameters',i,sha.hexdigest(),flush=True)
 return [dict(cap=cap,raw=[[s[j] for s in f]for f in r],param=[s[j]for s in par])for j in range(2)]
def single(p,q,i,c):
 ca=MC.get(('z','k'),p);ff=[ca.from_dict({(n,j):m for j,s in enumerate(row)for n,m in enumerate(s)if m})for row in c['raw']]
 assert all(x.degrees()[1]==4 for x in ff);gg=None;deg=[]
 for a,b in combinations(ff,2):
  s=a.resultant(b,'k');d=s.to_dict();v=P([int(d.get((n,0),0))for n in range(s.degrees()[0]+1)],p);deg.append(v.degree());gg=v if gg is None else gg.gcd(v)
 assert deg[0]==c['cap'] and gg.degree()==(60 if i<3 else 110)and gg.gcd(gg.derivative()).is_one();ls=[]
 for f,e0 in gg.factor()[1]:
  K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');pol=XC(K);fe=lambda s:K(list(map(int,P(s,p)%f)));m=[pol([fe(s)for s in row])for row in c['raw']];h=m[0]
  for mi in m[1:]:h=h.gcd(mi)
  assert e0==1 and h.degree()==1 and max(t.degree()for t in m)==4;k=-h[0]/h[1];assert all(t(k)==0 for t in m);a,b,j0,w0,B=map(fe,c['param']);z=fe([0,1]);old=[fe([min(int(x)for x,_ in P([-1,-2,1],p).roots())]),None,K(2*q),z];old[1]=K(2)-old[0];j=j0+b*k;w=w0+a*k;hs=old[i];sig=hs+j;pi=hs*j+B*w
  ls.append(dict(f=list(map(int,f)),k=list(map(int,k.polynomial())),s=list(map(int,sig.polynomial())),v=list(map(int,pi.polynomial()))))
 ls.sort(key=lambda t:(len(t['f']),t['f']));print('complete original z-resultant and k,E fibres',p,i,deg,'degrees',[len(t['f'])-1 for t in ls],flush=True)
 return dict(parts=ls,degs=deg,cap=c['cap'],raw=c['raw'],param=c['param'])
def run(emit):
 places=rootplaces();out={str(p):dict(q=q,cases={})for p,q in PL}
 for i in range(4):
  g=exact(i,places)
  for (p,qv),c in zip(PL,g):out[str(p)]['cases'][str(i)]=single(p,qv,i,c)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';print('complete original projection payload digest',sha256(st.encode()).hexdigest());f=Path(__file__).resolve().with_name('projection.json')
 if emit:f.write_text(st)
 else:assert f.read_text()==st
if __name__=='__main__':run('--emit'in sys.argv)
