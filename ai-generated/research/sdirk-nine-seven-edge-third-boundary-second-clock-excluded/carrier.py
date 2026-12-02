"""Characteristic pencil, literal adjugate, then the whole repeated projective eigenspace."""
from pathlib import Path
import sys,gzip,json
here=Path(__file__).resolve().parent;simple=here.parent/'sdirk-nine-seven-edge-third-simple-second-clock-fibres-excluded';sys.path.insert(0,str(simple))
from tangent import dataset,PL,evaluate,get,P,M,matrix,template,fft
from geometry import physical
from functools import reduce
from math import prod
from itertools import permutations
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
def null(A,K):
 v=[list(r)for r in A];n=len(v[0]);i=0;piv=[]
 for j in range(n):
  p=next((p for p in range(i,len(v))if v[p][j]!=0),None)
  if p is None:continue
  v[p],v[i]=v[i],v[p];w=v[i][j];v[i]=[a/w for a in v[i]]
  for k in range(len(v)):
   if k!=i:
    w=v[k][j];v[k]=[a-w*b for a,b in zip(v[k],v[i])]
  piv.append(j);i+=1
 return [[K(1)if j==k else -v[piv.index(j)][k] if j in piv else K(0)for j in range(n)]for k in range(n)if k not in piv]
def sections(p,A,N=256):
 om=next(g for i in range(2,100)if pow(g:=pow(i,(p-1)//N,p),N//2,p)==p-1)
 _,_,dst=template('T0');jj=lambda x,e:next(i for i,r in enumerate(dst)if r[:2]==(tuple(int(k==x)for k in range(4)),e));ix=[jj(j,e)for j in range(4)for e in [(4,0,0),(3,1,0),(3,0,1)]];full=[[]for i in ix];dcol=[];seed=M(1,60,[(-3)**(j%8)+j*j for j in range(60)],p)
 for c0 in range(1,40):
  fs=[evaluate(A,c0*pow(om,i,p)%p)for i in range(N)]
  if all(matrix(p,f,'T0').det()!=0 for f in fs):break
 else:raise AssertionError('no clean interpolation coset')
 for F in fs:
  N1=matrix(p,F,'T0');dn=int(N1.det());M0=matrix(p,F,'T1');C=-(M0*N1.inv());D=C.charpoly();dcol.append([int(x)*dn%p for x in D]);v=seed;gs=[[int(v[0,k])*dn%p]for k in ix]
  for k in range(1,60):
   v=v*C+int(D[60-k])*seed
   for t,j in zip(gs,ix):t.append(int(v[0,j])*dn%p)
  for i,t in enumerate(gs):full[i].append(t[::-1])
 def pol(v):
  cs=fft(list(v),pow(om,-1,p),p);return P([n*pow(c0,-j,p)%p for j,n in enumerate(cs)],p)*pow(N,-1,p)
 D=[pol(v)for v in zip(*dcol)];ext=[[pol(v)for v in zip(*gs)]for gs in full];assert all(a.degree()<=120-j for j,a in enumerate(D)) and all(a.degree()<=119-j for g in ext for j,a in enumerate(g));return D,ext
def rel(K,C,f,d,p,z):
 m=f.degree();n=d.degree();pc=lambda v:int(v.polynomial()[0])
 for j in range(1,20):
  t=C.gen();ww=d(t-j*z);v=C([K(1)])
  for i in range(m):v*=C([a.frobenius(i)for a in ww])
  cs=[pc(k)for k in v];assert all(k==K(a)for k,a in zip(v,cs));a=P(cs,p)
  if a.degree()==m*n and a.factor()[1]==[(a,1)]:break
 else:raise AssertionError('primitive')
 L=FC(modulus=PC(p)(cs),fq_type='FQ_NMOD');Lz=QC(L);xx=L(list(map(int,P([0,1],p)%a)))
 def evf(v,x):return sum((L(int(t))*x**k for k,t in enumerate(v)),L(0))
 for y,e in Lz(list(map(int,f))).roots():
  tau=xx-j*y
  if sum((evf(a.polynomial(),y)*tau**k for k,a in enumerate(d)),L(0))==0:return L,y,tau,cs
 raise AssertionError('no relative embedding')
def det5(r,L):
 return sum(((-1)**sum(v[j]>v[k]for j in range(4)for k in range(j+1,5))*prod(r[i][v[i]]for i in range(5))for v in permutations(range(5))),L(0))
def run(p,q,u,Fraw,Qraw,emit):
 gg=reduce(lambda a,b:a.gcd(b),get(p));d0,ay=sections(p,Fraw);ans=[];count=0
 code=lambda v:list(map(int,v.polynomial()))
 for f,e in gg.factor()[1]:
  if e!=24:continue
  K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');C=QC(K);at=lambda v:K(list(map(int,v%f)));z=at(P([0,1],p));D=C([at(a)for a in d0]);assert D.degree()==60;facts=D.factor()[1];yy=[C([at(a)for a in row])for row in ay];row=dict(f=list(map(int,f)),D=[code(v)for v in D],simple=[])
  for d,n in facts:
   if n>1:continue
   j=next(i for i in range(4)if not (yy[3*i]%d).is_zero());pv=yy[3*j]%d;iv=pv.inverse_mod(d);c0=[v*iv%d for v in yy];L,zz,t,ab=rel(K,C,f,d,p,z)
   evp=lambda P,a:sum((L(int(k))*a**i for i,k in enumerate(P)),L(0));rd=lambda v:sum((evp(k.polynomial(),zz)*t**i for i,k in enumerate(v)),L(0));es=[L(1),rd(c0[3*j+1]),rd(c0[3*j+2])];ls=[rd(c0[3*i])for i in range(4)]
   def form(rs):return [[sum((e*(evp(a,zz)+t*evp(b,zz))for e,(a,b)in zip(es,c)),L(0))for c in r]for r in rs]
   assert all(sum((a*b for a,b in zip(ls,r)),L(0))==0 for r in form(Fraw));qq=[r[:3]+[ls[2]*r[3]+ls[3]*r[4],ls[2]*r[5]+ls[3]*r[6]]for r in form(Qraw)];dq=det5([qq[i]for i in (0,1,2,4,5)],L);assert dq!=0;count+=f.degree()*d.degree()
   row['simple'].append(dict(taupoly=[code(k)for k in d],absolute=ab,z=code(zz),tau=code(t),pi=code(es[1]),cs=code(es[2]),lam=[code(v)for v in ls],unit=code(dq)))
  dd=[(d,m)for d,m in facts if m>1];assert len(dd)==1 and dd[0][0].degree()==1 and dd[0][1]==4;eta=-dd[0][0][0]/dd[0][0][1];A=[[[(at(a)+eta*at(b))for a,b in col]for col in r]for r in Fraw]
  n,dest,dst=template('T0');mat=[[K(0)]*n for j in range(n)]
  for i,j,e,t,locs in dest:
   a=A[i][j][e]
   for k in locs:mat[k//n][k%n]=a
  ker=null(list(zip(*mat)),K);assert len(ker)==2;hs=(4,0,0);find=lambda j,e:next(i for i,r in enumerate(dst)if r[:2]==(tuple(int(k==j)for k in range(4)),e));es0=[];ls0=[]
  for vec in ker:
   j=next(j for j in range(4)if vec[find(j,hs)]!=0);es=[vec[find(j,h)]/vec[find(j,hs)]for h in [hs,(3,1,0),(3,0,1)]];lv=[vec[find(j,hs)]for j in range(4)];assert all(x==sum((a*t for a,t in zip(lv,t0)),K(0))*es[1]**ee[1]*es[2]**ee[2]for x,(t0,ee,n)in zip(vec,dst));es0.append(es);ls0.append(lv)
  assert es0[0]==es0[1]and all(r[2]==0 and r[3]==0 for r in ls0)and ls0[0][0]*ls0[1][1]-ls0[0][1]*ls0[1][0]!=0
  pi,cs=es0[0][1:];kind,v=physical(K,p,q,u,z,K(1),eta,pi,cs);assert kind=='finite'and v!=0;row['repeat']=dict(eta=code(eta),pi=code(pi),cs=code(cs),unit=code(v));row['simple'].sort(key=lambda d:(len(d['taupoly']),d['taupoly']));ans.append(row)
  print('complete boundary base degree',p,f.degree(),'simple tau degrees',sorted(d.degree()for d,n in facts if n==1),'plus one quadruple; left kernel rank two, common E, whole-line finite Gram unit',flush=True)
 assert count==168;ans.sort(key=lambda r:(len(r['f']),r['f']));s=json.dumps(ans,sort_keys=True,separators=(',',':')).encode();fn=here/('boundary-'+str(p)+'.json.gz')
 if emit:fn.write_bytes(gzip.compress(s,mtime=0))
 else:assert s==gzip.decompress(fn.read_bytes())
if __name__=='__main__':
 for r,(A,Q)in zip(PL,dataset(False)):run(*r,A,Q,'--emit'in sys.argv)
