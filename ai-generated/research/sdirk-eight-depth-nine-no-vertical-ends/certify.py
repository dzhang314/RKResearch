from flint import nmod_poly as F
from pathlib import Path
from functools import reduce
from itertools import product
import hashlib,json,os
import pencil as m,physical as ph
X=m.X;R=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256((';'.join(map(str,m.pp(f)))+';').encode()).hexdigest()
def co(fs,gate,p=1013):
 fs=[m.pp(f//gate) for f in fs];degrees=[f.degree() for f in fs];S=[F([int(z)%p for z in f],p)for f in fs];assert [f.degree()for f in S]==degrees
 t=0
 while not S[0].gcd(S[1]+t*S[2]).is_one():t+=1;assert t<p
 return dict(a=list(map(int,S[0])),b=list(map(int,S[1]+t*S[2])),mix=t,p=p)
def both(u,v):
 fs,_=m.build(X,u,v);F=m.pp(reduce(lambda a,b:a.gcd(b),fs));pw=u+v;assert F==X**pw and [f.degree()for f in fs]==[12,11,11]
 print('double vertical',u,v,'three exact pencil coefficients of degrees 12,11,11, rational gcd gamma^'+str(pw))
 return dict(kind='both',u=u,v=v,degrees=[f.degree()for f in fs],original=[sha(f)for f in fs],control=co(fs,F),power=pw)
def initial(u):
 g,v,a=m.g,m.v,m.a;f,_=m.build(g,u,v,a);assert all(s.degrees()[2]==1 for s in f)
 pol=[m.rb(f[i].resultant(f[j],2))for i,j in [(0,1),(0,2),(1,2)]];common=reduce(lambda a,b:a.gcd(b),pol);h=m.gg**(2*u+2)*m.bv**3*(m.bv-1)**2*(m.bv-2)
 assert common==h*common.content() or common==-h*common.content();H=[P//common for P in pol];assert [j.degrees()[1]for j in H]==[6,6,6]
 rs=[m.un(H[i].resultant(H[j],1))for i,j in [(0,1),(0,2),(1,2)]];pw={1:24,2:18}[u];n= {1:96,2:84}[u];G=m.pp(reduce(lambda a,b:a.gcd(b),rs));fs=G.factor()[1];assert len(fs)==2 and (X,pw) in fs;d=next(z for z,e in fs if z.degree()==n and e==1);assert G==X**pw*d
 print('single vertical',u,'all three original last-clock resultants, exact content pure units; true g projections degrees',[z.degree()for z in rs],'gcd gamma^'+str(pw),'times one irreducible of degree',n)
 return H,rs,d
def single(u):
 H,rs,d=initial(u);pw=24 if u==1 else 18;parts=[]
 for p,y in {1:[(67,41),(71,68)],2:[(67,2),(71,61)]}[u]:
  D=F([int(t)%p for t in d],p);assert D.degree()==d.degree() and not int(D(y)) and int(D.derivative()(y))
  P=[ph.ev(s,y,p)for s in H];G=reduce(lambda a,b:a.gcd(b),P);assert P[0].degree()==6 and G.degree()==1
  v=int(G.roots()[0][0]);F0,_=m.build(y,u,v,F([0,1],p));F0=[s if isinstance(s,F)else F([s],p)for s in F0];G=reduce(lambda a,b:a.gcd(b),F0);assert G.degree()==1 and F0[0].degree()==1;a=int(G.roots()[0][0]);t=ph.check(p,y,u,v,a)
  t['firstRatioGate']=list(map(int,P[0]));t['lastClockGate']=list(map(int,F0[0]));parts.append(t);print('complete pole-free place',p,y,'other ratio and local third clock',v,a,'physical square residual',t['square'],'seven-site nodal',t['nodal'])
 return dict(kind='single',u=u,degrees=[f.degree()for f in rs],original=list(map(sha,rs)),field=list(map(int,d)),control=co(rs,X**pw*d),power=pw,parts=parts)
def main():
 cert=[both(i,j) for i,j in product([1,2],[1,2])]+[single(i)for i in (1,2)];s=json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n';j=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
 else:assert j.read_text()==s
if __name__=='__main__':main()
