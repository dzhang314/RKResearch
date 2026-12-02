"""A complete independently regenerable scalar table, raw role expressions, and exact field windows."""
from ledger import *
from closure import PAY,D,ZREDS,Proof,ZP,QP
from bank import raw
from itertools import chain
from math import lcm
import gzip,json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent;SELECT=5,20
class All(Ledger):
 def __init__(self,b):
  super().__init__(b);old=Proof().closure(b,*SELECT)
  # These exact 188 symbols are the previous pilot; reuse rather than duplicate them.
  self.ids=old.ids.copy();self.tab=old.tab.copy();self.v=old.v.copy();self.ind=old.ind.copy();self.raws=[];self.zid=self.atom(o);self.oid=self.atom(e)
 def pay(self,nm,ts):
  vv=[(c,self.atom(a),self.atom(b))for c,a,b in ts];self.raws.append((nm,vv))
  super().pay(nm,ts)
def canon_terms(ts,z):
 a=defaultdict(int)
 for c,i,j in ts:
  if i!=z and j!=z:a[tuple(sorted((i,j)))]+=c
 return [(c,i,j)for(i,j),c in a.items()if c]
def arrs(S):
 b=S.b;at=S.atom;vec=lambda a:[at(v)for v in a];mat=lambda a:[vec(v)for v in a]
 roles={'zero':S.zid,'one':S.oid,'gamma':at(b.g),'unit':vec(b.one)+[S.oid],'A':mat(b.A),'w':vec(b.w),'pairs':[[j,at(s.p),at(s.s)]for j,s in zip([0,1,3,5,6,8,10,12],b.bs)if s.dim==2],'low':{i:mat(v)for i,v in b.lo.items()},'high':{i:mat(v)for i,v in b.hi.items()},'low_coordinates':{i:mat(v[1])for i,v in b.lfits.items()},'high_coordinates':{i:mat(v)for i,v in b.fits.items()},'primitive':{i:mat(v)for i,v in b.primitive.items()},'acts':[[i,j,vec(v)]for(i,j),v in S.av.items()],'adj':[[n,j,vec(v)]for(n,j),v in S.adj.items()],'muls':[[type,i,j,[[a,b,at(x)]for(a,b),x in v.items()]]for type,d in [('lo',S.M),('act',S.MA)]for(i,j),v in d.items()]}
 return roles
def gate_bounds(S):
 # All checked outputs have polynomial degree <=14: seven nonmonic divisions suffice.
 polys=[(a[0],*[ZP(list(r))for r in a[1:]])for a in S.tab]
 norms=[tuple(sum(abs(v)for v in a)for a in r[1:])for r in polys];wn=sum(abs(v)for v in D);gates=[];stat=[0,0,0]
 for nm,ts in S.gates:
  N=lcm(*(polys[i][0]*polys[j][0]for _,i,j in ts));out=[];maxb=0;cnt=0
  for k in range(3):
   p=ZP([]);height=0;cost=0
   for c,i,j in ts:
    a,b=polys[i],polys[j];sc=PAY*c*(N//(a[0]*b[0]))
    for v,A in enumerate(a[1:]):
     if not A:continue
     for w,B in enumerate(b[1:]):
      z=ZREDS[v+w][k]
      if z and B:
       t=sc*z;p+=t*A*B;height+=abs(t)*norms[i][v]*norms[j][w];cost+=1
   q,r=divmod(QP(p),QP(D));assert not r and q.denom()==1
   quot=q.numer();B=max(2,int(height+wn*sum(abs(x)for x in quot)).bit_length()+1)
   assert p==D*quot and quot.degree()<=6 and (1<<(B-1))>max((abs(int(t))for t in quot),default=0)
   out.append(B);maxb=max(maxb,B);cnt+=cost
  gates.append([nm,ts,N,out,cnt]);stat=[sum([stat[0],cnt]),max(stat[1],maxb),max(stat[2],cnt)]
 return gates,stat
def run():
 t=monotonic();b=Bank().build();L=All(b).all();roles=arrs(L)
 normed=dict(L.gates);assert len(normed)==len(L.gates)and len(dict(L.raws))==len(L.raws)
 for name,r in L.raws:assert canon_terms(r,L.zid)==normed.get(name,[])
 gs,stat=gate_bounds(L)
 j={'schema':'sdirk9-two-sided-scoped-v1','D8':list(map(int,D)),'C3':[4,3,-6,1],'PAY':PAY,'roles':roles,'atoms':L.tab,'raw':L.raws,'checked':gs}
 s=json.dumps(j,separators=(',',':')).encode();sz=Path(sys.argv[2]) if len(sys.argv)>2 else HERE/'ledger.json.gz'
 if '--emit'in sys.argv:sz.write_bytes(gzip.compress(s,compresslevel=7,mtime=0))
 else:assert gzip.decompress(sz.read_bytes())==s
 print('complete characteristic-zero ledger: symbolic source rows',len(L.raws),'nontrivial normalized field gates',len(gs),'distinct atoms',len(L.tab),'pilot atoms reused',188)
 print('symbolic raw product entries',sum(len(v)for _,v in L.raws),'normalized K products',sum(len(z[1])for z in gs),'all integer-coefficient products',stat[0],'largest radix exponent',stat[1],'largest one scalar product count',stat[2])
 print('uncompressed canonical JSON bytes',len(s),'SHA256',hashlib.sha256(s).hexdigest(),'archive bytes',sz.stat().st_size)
if __name__=='__main__':
 import sys
 if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
 run()
