"""Exact derivative-profile minimax envelopes and signed principal contractions."""
from core import *
from polynomial import *
import argparse,time
D=gzread(BASE/'panels.json.gz')
def log(x):
 if not x:return None
 with G.context(precision=128):return float(G.log2(G.mpfr(x)))
def score(v):
 return [log(sum(map(abs,v))),None if not any(v)else log(sum(x*x for x in v))/2,log(max(map(abs,v)))]
def method(n,z):
 p=z['p'];T=load(z);F,W=scaled_weights(T,p+1)
 for j,row in enumerate(W[:p],1):assert all(fac(t)*u==F**j for t,u in zip(trees(j),row))
 n0=p+1;rd=[Q(fac(t)*u-F**n0,F**n0)for t,u in zip(trees(n0),W[-1])]
 raw=[r/fac(t)for r,t in zip(rd,trees(n0))]
 e=[r/sym(t)for r,t in zip(raw,trees(n0))]
 assert any(e)
 return e,{'conventional':score(e),'raw':score(raw),'relative':score(rd),
          'nonzero':sum(bool(x)for x in e),'orderChecks':sum(len(r)for r in W[:p])}
def evaluate(e,F,d):
 v=[Q(0)]*d;tri=component=bound=restricted=Q(0)
 for a,(f,x,y,m)in zip(e,F):
  if not a:continue
  for j,z in enumerate(f[:d]):
   if z:v[j]+=a*z
  a=abs(a);tri+=a*x;component+=a*y;bound+=a*m
  if m:restricted+=a
 p1=sum(map(abs,v));p2=sum(x*x for x in v)
 assert p1<=tri<=component<=bound,(float(p1),float(tri),float(component),float(bound))
 return {'principalL1':log(p1),'principalL2':None if not p2 else log(p2)/2,
   'treeTriangle':log(tri),'absoluteJet':log(component),'derivativeEnvelope':log(bound),
   'visibleConventionalL1':log(restricted),
   'exactZero':not bool(p1)}
def panel(label,Z):
 T=Z['tables'];C={n:method(n,z)for n,z in T.items()}
 scores={n:v[1]for n,v in C.items()};grades=sorted({z['p']+1 for z in T.values()})
 allrows=[];st=time.monotonic()
 for m in Z['models']:
  P=Poly(m);d=m['physicalDimension']
  for i,s in enumerate(m['frozenStates']):
   y=tuple(map(Q,s));M,F=fields(P,y,grades)
   for n,z in T.items():
    e=C[n][0];r=evaluate(e,F[z['p']+1],d);allrows.append({'model':m['id'],'state':i,'method':n,**r})
  print(label,m['id'],'states',len(m['frozenStates']),'grade',grades,'elapsed',round(time.monotonic()-st,2),flush=True)
 gzwrite(BASE/('bounds-'+label+'.json.gz'),{'scores':scores,'rows':allrows,
  'exactEnvelopeChecks':len(allrows),'exactOrderChecks':sum(v['orderChecks']for v in scores.values())})
def main():
 a=argparse.ArgumentParser();a.add_argument('--panel',choices=list(D));q=a.parse_args()
 for k,z in D.items():
  if q.panel and q.panel!=k:continue
  if not (BASE/('bounds-'+k+'.json.gz')).exists():panel(k,z)
if __name__=='__main__':main()
