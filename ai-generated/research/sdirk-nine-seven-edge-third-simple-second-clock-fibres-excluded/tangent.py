"""Directional resultants at a single point of all seven original equations, including infinite T."""
from pathlib import Path
import gzip,json,sys
here=Path(__file__).resolve().parent;parent=here.parent/'sdirk-nine-seven-edge-third-joint-second-clock-cover';sys.path.insert(0,str(parent))
from original import dataset,PL
from poisson import matrix,template,minors,fft,P,M,prod
def evaluate(A,x):return [[[[int(t(x))for t in d]for d in c]for c in r]for r in A]
def dirs(p,F,Q,known):
 N=matrix(p,F,'T0');dn=int(N.det())
 if not dn:return 'Tinf'
 C=-(matrix(p,F,'T1')*N.inv());D=C.charpoly()
 if D.degree()!=60 or not D.gcd(D.derivative()).is_one():return 'mult'
 _,_,dst=template('T0');idx=lambda j,e:next(i for i,k in enumerate(dst)if k[:2]==(tuple(int(s==j)for s in range(4)),e));ix=[idx(2,(4,0,0)),idx(2,(3,1,0)),idx(2,(3,0,1)),idx(3,(4,0,0)),idx(0,(4,0,0)),idx(1,(4,0,0))]
 seed=M(1,60,[(-3)**(j%8)+j*j for j in range(60)],p);v=seed;ys=[[int(v[0,j])]for j in ix]
 for k in range(1,60):
  v=v*C+int(D[60-k])*seed
  for s,j in zip(ys,ix):s.append(int(v[0,j]))
 Y,A,B,L,L0,L1=[P(s[::-1],p)for s in ys]
 if not D.gcd(Y).is_one():return 'anchor'
 T=P([0,1],p);E=(Y,A,B);TE=[T*x%D for x in E];src=[]
 for i in (0,1,2,4,5):
  x=[sum((a*r[0]+b*r[1]for a,b,r in zip(E,TE,c)),P([],p))for c in Q[i]];src.append(x[:3]+[(Y*x[3]+L*x[4])%D,(Y*x[5]+L*x[6])%D])
 G=minors(src,D,p)[0];h,iv,_=G.xgcd(D)
 if not h.is_one():return 'Q=0'
 assert known!=0
 tr=(D.derivative()*iv*pow(1+7*T,4,D)*pow(Y,6,D))%D;op=1+7*T
 return [int(((w*tr)%D)[59])*known%p for w in (Y,op*Y,T*Y,op*A,op*B,op*L,op*L0,op*L1)]
def get(p):return [P(v,p)for v in json.loads(gzip.decompress((parent/('projection-'+str(p)+'.json.gz')).read_bytes()))]
def run(p,q,u,A,Q,emit):
 n=4096;f0=get(p)[2];om=next(g for i in range(2,300)if pow(g:=pow(i,(p-1)//n,p),n//2,p)==p-1);out=[]
 for i in range(n):
  x=pow(om,i,p);out.append(dirs(p,evaluate(A,x),evaluate(Q,x),int(f0(x))))
 bad=[i for i,s in enumerate(out)if isinstance(s,str)];e=prod((P([-pow(om,i,p),1],p)for i in bad),start=P([1],p));er=fft(list(map(int,e))+[0]*(n-len(e)),om,p);assert 2280+len(bad)<n;ds=[]
 for j in range(8):
  vals=[0 if isinstance(s,str)else s[j]*k%p for s,k in zip(out,er)];z=fft(vals,pow(om,-1,p),p);h,r=divmod(P(z,p)*pow(n,-1,p),e);assert r.is_zero()and h.degree()<=2280;ds.append(h)
 for x in (13,47,101,545,657):
  v=dirs(p,evaluate(A,x),evaluate(Q,x),int(f0(x)))
  if not isinstance(v,str):assert v==[int(g(x))for g in ds]
 print('complete directional products of eight homogeneous perturbations',p,'erasures',len(bad),'degrees',[g.degree()for g in ds],flush=True)
 s=json.dumps([list(map(int,x))for x in ds],separators=(',',':')).encode();loc=here/('tangents-'+str(p)+'.json.gz')
 if emit:loc.write_bytes(gzip.compress(s,mtime=0))
 else:assert s==gzip.decompress(loc.read_bytes())
if __name__=='__main__':
 for r,(A,Q)in zip(PL,dataset(False)):run(*r,A,Q,'--emit'in sys.argv)
