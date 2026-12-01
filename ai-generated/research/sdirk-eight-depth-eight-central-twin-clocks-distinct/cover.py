"""Exact original projected cover. A single resultant vanishes at every putative point."""
from equations import *
from flint import fmpz_poly as ZP,nmod_poly as NP,fmpz_mod_mpoly_ctx as MC
from functools import reduce
import json,sys,hashlib
fields=[[-1,12,-36,24],[-1,18,-90,120],[-1,21,-126,210],[-1,24,-168,336]]
def sha(h):return hashlib.sha256(repr(sorted((ij,int(a))for ij,a in h.to_dict().items())).encode()).hexdigest()
def reducep(f,p):
 T=MC.get(('g','s'),p);return T.from_dict({j:int(a)%p for j,a in f.to_dict().items()})
def uni(f,p):
 d=f.to_dict();assert all(j==0 for i,j in d)
 return NP([int(d.get((i,0),0))for i in range(f.degrees()[0]+1)],p)
def run():
 gg,s=A.gens();X=ZP([0,1]);h=physical();F=symmetric(h);diagp=[diag(h[j])for j in [0,1,3]];G=reduce(lambda z,w:z.gcd(w),[diagp[0].resultant(d,1)for d in diagp[1:]])
 fd=[sum(a*gg**i for i,a in enumerate(z))for z in fields];assert prim(G)==gg**48*fd[0]*fd[1]**2*fd[3]**3
 print('equal end ratios, no division: diagonal gcd g^48 f24 f120^2 f336^3')
 data={'raw':[sha(q)for q in h],'sym':[sha(q)for q in F]};assert all(ZP(z).factor()[1]==[(ZP(z),1)]for z in fields)
 src=[elim.inner(F[0],z)for z in F[1:]];v=[two0(q)for q in src];assert v==[18,18,18,22];RR=[q//gg**j for q,j in zip(src,v)];assert [q.degrees()for q in RR]==[(72,27),(65,24),(72,27),(92,33)]
 cc=[];masks=[
 (38,[0,1,2,1]),(40,[0,2,3,0]),(32,[0,1,0,0])]
 outerDegs=[[319,286,294,397],[319,284,290,395],[329,298,298,411]]
 for c,(pos,ef)in enumerate(masks):
  C,n=section(c,F);cc.append(C);rr=[elim.inner(n[0],t)for t in n[1:]];w=[elim.outer(C,t)for t in rr]
  assert [a.degree()for a in w]==outerDegs[c]
  z=reduce(lambda a,b:a.gcd(b),w);assert z==X**pos*prod(ZP(t)**k for t,k in zip(fields,ef))
  print('section',c,'outer degrees',outerDegs[c],'true gcd: g degree',pos,'ordered cubic multiplicities',ef)
 f=RR[2].factor()[1];main,=[q for q,e in f if q.degrees()==(42,9)and e==1];index=[]
 for c,w in enumerate(cc):
  m,=[j for q,j in f if q==w];index.append(m)
 assert sorted(index)==[1,2,3]and RR[2]in(prod(C**m for C,m in zip(cc,index))*main,-prod(C**m for C,m in zip(cc,index))*main)
 print('whole (0,2)-mark projection after g^18 is component (42,9) and three (5,3) section factors with exponents',index)
 outer=[elim.outer(main,RR[i])for i in [0,1,3]];first=outer[0];mid0=first.gcd(outer[1]);assert [(j.degree(),order0(j))for j in outer]==[(1718,16),(1529,16),(2134,14)] and (mid0.degree(),order0(mid0))==(70,16) and mid0.gcd(outer[2])==X**14
 print('large component original Z[g] method: paired gcd degree 70, valuation 16; complete gcd = g^14')
 data['guard']=[sha(q)for q in cc+[main]];data['plane']=[sha(q)for q in RR];con=[]
 for p in (1009,1013):
  mm=reducep(main,p);w=[uni(mm.resultant(reducep(RR[i],p),1),p)for i in [0,1,3]]
  ow=[NP([int(k)%p for k in poly],p)for poly in outer];a=ow[0];assert all((a0*w0.leading_coefficient()-w0*a0.leading_coefficient()).is_zero()and a0.degree()==poly.degree() for a0,w0,poly in zip(ow,w,outer)) and order0(a)==16
  x=NP([0,1],p)
  assert [q.degree()for q in w]==[1718,1529,2134]and reduce(lambda a,b:a.gcd(b),w)==x**14
  # Only the actual characteristic-zero first projection has been divided.
  z=a//x**16; assert z.degree()==1702 and not z[0]==0 and reduce(lambda a,b:a.gcd(b),[z,w[1],w[2]]).is_one()
  mid=z.gcd(w[1]);assert mid.gcd(w[2]).is_one()
  con.append([p,list(map(int,mid)),list(map(int,w[2]%mid))]if mid.degree()else[p,[1],[0]])
  print('large component proof place',p,'strict first degree 1702; no common finite root (intermediate gcd degree',mid.degree(),')')
 data['controlUnits']=con
 ff=D/'cover.json'
 if '--emit'in sys.argv:ff.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert data==json.loads(ff.read_text())
if __name__=='__main__':run()
