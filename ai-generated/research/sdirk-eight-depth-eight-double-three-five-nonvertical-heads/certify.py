from flint import fmpz_mpoly_ctx as M,fmpz_poly as Z,fmpq_poly as Q,nmod_poly as NP
from math import factorial
from pathlib import Path
import json,os,hashlib
import words as h
K=M.get(('g','ratio'));g,t=K.gens();z=Z([0,1])
def un(p):
 cc=p.to_dict();assert all(j==0 for i,j in cc);return Z([int(cc.get((i,0),0)) for i in range(p.degrees()[0]+1)])
def primitive(s):
 c,r=s.factor();return Z([c//abs(c)]) if not r else s//s.content()
def fieldtuple(d,pols):
 # Four genuine polynomials in the short ratio, over the original diagonal K.
 red=lambda q:Q(q)%d;o=Q(1);nil=Q(0)
 def inv(q):dd,a,_=q.xgcd(d);assert dd==1;return red(a)
 def trim(a):
  a=[red(h) for h in a]
  while a and a[-1].is_zero():a.pop()
  return a
 def rep(p):
  f=p.to_dict();return trim([Q([int(f.get((i,j),0)) for i in range(p.degrees()[0]+1)]) for j in range(p.degrees()[1]+1)])
 def rem(a,b):
  v=inv(b[-1]);a=trim(a)
  while len(a)>=len(b):
   c=red(a[-1]*v);a=trim([aa-(c*b[i-(len(a)-len(b))] if i>=len(a)-len(b) else 0) for i,aa in enumerate(a)])
  return a
 def gcd(a,b):
  while b:a,b=b,rem(a,b)
  return trim([v*inv(a[-1]) for v in a])
 W,C,D,I=map(rep,pols);F=gcd(W,C);assert len(F)==2 and len(gcd(F,D))==1 and not rem(I,F)
 return -F[0],F
def run(side,val):
 if side=='short':
  W=h.m.q.central('NNN',g,val,t);C=h.raw(5,g,t,val)[1];T=h.m.theta(3,z,val);R=un(W.resultant(C,1));G=T.gcd(R);assert G.degree()=={1:37,2:55}[val] and G//G.content()==z**G.degree()
  print('short height-3 double ratio',val,'raw binary and long a|cd resultant degrees',T.degree(),R.degree(),'complete original gcd g^'+str(G.degree()))
  return {'side':side,'ratio':val,'powers':G.degree(),'controls':[T,R]}
 W=h.m.q.central('NNN',g,t,val);C=h.actual(g,t,val)[3];R=un(W.resultant(C,1));e={1:30,2:45}[val];D0=R//(z**e);assert not D0[0]==0
 dh=primitive(D0);assert dh.degree()=={1:54,2:48}[val] and len(dh.factor()[1])==1 and dh.factor()[1][0][1]==1
 read=lambda j:h.m.q.central(j,g,t,val);den=read('NIN');A=den-read('NNC');B=den-read('NCN');ear=2*g if val==1 else g
 u0,F=fieldtuple(Q(dh),[W,C,den,A-ear*den])
 P=[K.constant(1)]
 for a,b in [(g,1),(g*(1+val),1),(g*(1+2*val),1),(B,den)]:
  P=[(b*j*P[j-1] if j>0 else 0)-(a*P[j] if j<len(P) else 0) for j in range(len(P)+1)]
 V=h.m.q.spin(h.m.q.head(g,t),'N',g);H=sum(a*b*(40320//factorial(i+j+1)) for i,a in enumerate(P) for j,b in enumerate(V));S=un(W.resultant(H,1))
 assert dh.gcd(S).degree()==0
 print('long height-5 double ratio',val,'raw true trilinear resultant g^'+str(e),'times irreducible degree',dh.degree(),'; original short-ratio gcd linear, unit centering slope, repeated physical long third clock; quartic nodal norm degree',S.degree(),'coprime')
 return {'side':side,'ratio':val,'powers':e,'controls':[R,dh,S]}
def certificates(vs,p=1013):
 A=[]
 for r in vs:
  fs=r['controls'];k=r['powers'];v=r['ratio']
  if r['side']=='short':a,b=(f//(z**k) for f in fs)
  else:a,b=fs[1],fs[2]
  X=NP([int(t) for t in primitive(a)],p);Y=NP([int(t) for t in primitive(b)],p);assert X.degree()==a.degree() and Y.degree()==b.degree() and X.gcd(Y).is_one()
  hs=[hashlib.sha256((';'.join(map(str,primitive(f)))+';').encode()).hexdigest() for f in fs];A.append(dict(side=r['side'],ratio=v,p=p,power=k,original=hs,readDegrees=[f.degree() for f in fs],a=list(map(int,X)),b=list(map(int,Y))))
 return A
if __name__=='__main__':
 r=[run(s,v) for s in ['short','long'] for v in [1,2]];o=certificates(r);f=Path(__file__).with_name('controls.json');ss=json.dumps(o,sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(ss)
 else:assert f.read_text()==ss
