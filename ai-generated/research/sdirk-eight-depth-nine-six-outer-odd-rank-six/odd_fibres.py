from geometry import *
import fibres as fi
from ctypes import CDLL
import tempfile
def enc(z):return list(map(int,z))
def dg(z):return hashlib.sha256(repr(enc(z)).encode()).hexdigest()
def gate(K,G,s,pi):
 H=so.oldf.PairRing(K,s,pi);u=H(K(0),K(1));v=H(s)-u;g=H(G);ts=[g,u-v]
 for a in(u,v):
  b=1+2*a-a*a;ts.extend((a,a-1,a-2,b,4*a-b*(2-a),4*a**3-12*a*a+3*a+2))
 assert all(x.unit()for x in ts);J,_=q.m.core(g,u,v);sg,Qc,_=q.cical(g,u,v);assert J[0].unit()and Qc[0].unit()and Qc[1].unit()and sg.is_zero()
 X=J[1]/(g*J[0]);B=Qc[2]/Qc[1];ff=fixed.ft.coeff(g,u,B);r=sum((f*X**i for i,f in enumerate(ff)),H(0));assert r.unit();return r.nr()
def setup(z,m,R0,p):
 S,G,E,T=map(lambda a:fi.red(a,p),z);mm=[fi.red(a,p)for a in m];w=fi.red(R0,p);gg,ss=w.context().gens()
 assert [e.degrees()for e in(S,G,E,T)]==[a.degrees()for a in z];a,r=divmod(fi.drop(E.resultant(S,2),p),gg**36);assert r.is_zero();ix=next(iter(w.to_dict()));ct=int(a.to_dict()[ix])*pow(int(w.to_dict()[ix]),-1,p)%p;assert ct and a==ct*w
 ws=[w,fi.drop(E.resultant(S+G,2),p),fi.drop(E.resultant(S+T,2),p)];assert [v.degrees()for v in ws]==[(342,108),(378,108),(378,108)];return[S,G,E,T],mm,ws
def outer(m,ws,p,lib):
 gen=next(j for j in range(2,p)if pow(j,(p-1)//2,p)==p-1);de=m.degrees()[1];raw=[F(list(so.norm.norm(lib,fi.sparse(m),fi.sparse(v),p,gen)),p)for v in ws];va=next(i for i,c in enumerate(raw[0])if c);assert(va,raw[0].degree())=={42:(126,23644),48:(174,26571)}[de]
 first=F(enc(raw[0])[va:],p);line=F([-1,6],p);qs=[divmod(f,line)for f in(first,*raw[1:])];assert all(r.is_zero()for h,r in qs);g=reduce(lambda a,b:a.gcd(b),[f for f,r in qs]);assert g.degree()==(0 if de==42 else 3041)and g.gcd(g.derivative()).is_one()and g.gcd(line).is_one();print('complete modular projections',p,de,'three raw degrees',[f.degree()for f in raw],'origin',va,'after true 1/6 removal gcd',g.degree(),flush=True);return raw,g
def method(p,fields,m,ws,d,test):
 tw=[so.oldf.staged(h,False)for h in(m,*ws)];te=[so.oldf.staged(h,True)for h in fields];parts=[]
 for h,ex in sorted(d.factor()[1],key=lambda z:(z[0].degree(),list(map(int,z[0])))):
  assert ex==1;K=so.oldf.openfield(h,p);P=so.oldf.FK(K);G=so.oldf.coord(K,h,p);ev=lambda v:so.oldf.image(K,h,p,v);cs=[P([ev(v.get(j,[0]))for j in range(max(v)+1)])for v in tw];assert [f.degree()for f in cs]==[48,108,108,108];f=reduce(lambda a,b:a.gcd(b),cs);assert f.degree()==1;s=-f[0]/f[1];pp=[]
  for v in te:
   pw=[s**i for i in range(max(a for a,b in v)+1)];pp.append(P([sum((ev(qc)*pw[i]for(i,j),qc in v.items()if j==k),K(0))for k in range(max(b for a,b in v)+1)]))
  assert [f.degree()for f in pp]==[18,14,6,14];q=reduce(lambda x,y:x.gcd(y),pp);assert q.degree()==1;pi=-q[0]/q[1];x=test(K,G,s,pi);assert not x.is_zero();parts.append((h,s,pi,x))
 degrees=[h.degree()for h,*z in parts];assert degrees==({65537:[1,2,24,388,395,512,760,959],786433:[1,1,1,3,3,8,9,53,304,419,2239]}[p])
 def crt(k):
  a=F([],p)
  for t in parts:
   h=t[0];c,r=divmod(d,h);assert r.is_zero();one,iv,_=c.xgcd(h);assert one.is_one();a+=c*((F(list(map(int,t[k].to_list())),p)*iv)%h)
  return a%d
 x,y,w=map(crt,(1,2,3));assert w.gcd(d).is_one();print('full local fields',p,degrees,'four terminal degrees retained, true both-label fourth obstruction coprime',flush=True);return [enc(x),enc(y),enc(w)]
