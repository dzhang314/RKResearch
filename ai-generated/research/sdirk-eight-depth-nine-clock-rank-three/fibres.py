"""All finite residue components, both physical ordered roots and homogeneous true fourth constraints."""
from sources import *
from fourth import test
from ctypes import CDLL
def sparse(z):return {tuple(map(int,k)):int(a)for k,a in z.to_dict().items()}
def drop(z,p):
 K=MM.get(('g','s'),p);return K.from_dict({(i,j):a for(i,j,k),a in z.to_dict().items()})
def red(z,p):
 K=MM.get(('g','s','p')[:len(z.degrees())],p);return K.from_dict({k:int(a)%p for k,a in z.to_dict().items()})
def begin(E,M,W,p,lib):
 y=[red(e,p)for e in E];m=red(M,p);w=red(W,p);assert [t.degrees()for t in y]==[e.degrees()for e in E] and m.degrees()==M.degrees()==(173,42)and w.degrees()==(368,135)
 r0,r1=[drop(t.resultant(y[-1],2),p)for t in y[:2]];assert(r0.degrees(),r1.degrees())==((368,135),(528,180))
 i=next(iter(w.to_dict()));ct=int(r0.to_dict()[i])*pow(int(w.to_dict()[i]),-1,p)%p;assert ct and r0==w*ct
 # r1 is the original raw, without discarding any polynomial content.
 gen=next(i for i in range(2,p)if pow(i,(p-1)//2,p)==p-1);aa,bb=[F(list(norm.norm(lib,sparse(m),sparse(q),p,gen)),p)for q in(w,r1)]
 def ord0(a):return next(i for i,z in enumerate(a)if z)
 assert [aa.degree(),bb.degree(),ord0(aa),ord0(bb)]==[38269,52593,676,1417];a=F(list(aa)[676:],p);assert a.degree()==37593 and a[0];d=a.gcd(bb);assert d.degree()==3050 and d.gcd(d.derivative()).is_one()
 print(p,'full outer degrees 38269,52593; strict first',a.degree(),'leading and constant',int(a.leading_coefficient()),int(a[0]),'undivided companion gcd',d.degree(),'squarefree',flush=True)
 return y,m,[w,r1],d,[aa,bb]
def fieldgate(p,y,m,W,d,fn):
 tw=[oldf.staged(q,False)for q in(m,*W)];te=[oldf.staged(q,True)for q in y];parts=sorted(d.factor()[1],key=lambda z:(z[0].degree(),list(map(int,z[0]))));l=[h.degree()for h,e in parts];assert l==({65537:[3,86,191,443,2327],786433:[1,3,11,14,97,285,840,1799]}[p]);result=[]
 for h,ex in parts:
  assert ex==1;K=oldf.openfield(h,p);P=oldf.FK(K);G=oldf.coord(K,h,p);ev=lambda v:oldf.image(K,h,p,v);cs=[P([ev(v.get(j,[0]))for j in range(max(v)+1)])for v in tw];assert [t.degree()for t in cs]==[42,135,180];f=reduce(lambda x,y:x.gcd(y),cs);assert f.degree()==1;s=-f[0]/f[1];pp=[]
  for v in te:
   powr=[s**i for i in range(max(a for a,b in v)+1)];pp.append(P([sum((ev(q)*powr[i]for(i,j),q in v.items()if j==k),K(0))for k in range(max(b for a,b in v)+1)]))
  assert [t.degree()for t in pp]==[9,12,11,12,14];q=reduce(lambda x,y:x.gcd(y),pp);assert q.degree()==1;pi=-q[0]/q[1];unit=fn(K,G,s,pi);assert not unit.is_zero();result.append((h,s,pi,unit))
 def crt(k):
  a=F([],p)
  for t in result:
   h=t[0];co,r=divmod(d,h);assert r.is_zero();o,ca,cb=co.xgcd(h);assert o.is_one();a+=co*((ca*F(list(map(int,t[k].to_list())),p))%h)
  return a%d
 z=[crt(k)for k in range(1,4)];assert z[-1].gcd(d).is_one()
 print('all factors',p,l,'sigma/pi gcd degrees 1/1, all input degrees intact, both ordered true fourths separated',flush=True)
 return dict(p=p,d=list(map(int,d)),s=list(map(int,z[0])),pi=list(map(int,z[1])),w=list(map(int,z[2])))
