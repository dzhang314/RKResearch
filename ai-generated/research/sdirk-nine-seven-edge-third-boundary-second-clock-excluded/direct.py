"""Reconstruct raw tensors at each cubic root exclusively from actual strict prefix probes; independent rank and square."""
from carrier import here,simple,PL,PC,FC,QC,P,det5
from geometry import Pair
from itertools import combinations
from math import prod
import gzip,json,importlib.util
def mod(f,n):
 s=importlib.util.spec_from_file_location(n,f);a=importlib.util.module_from_spec(s);s.loader.exec_module(a);return a
prior=mod(simple.parent/'sdirk-nine-seven-edge-third-free-second-clock-finite/direct.py','prior_literal');ind=mod(simple/'direct.py','simple_literal');old,L=prior.old,prior.L
def true(m,z,r,s,t):
 hd=old.prefix(m,z,r,s);hs,w,F,cols,_,D,Y=hd;S=[t,-Y,D];W,_=old.reads(m,hd,t);r4=m.card(4,hs[:5])+[m.zero]*2;U=prod(hs[4]-v for v in hs[:4]);sc=m.mu(4,L.fac(hs[:4]))/m.mm[7][0];out=[];agg=[m.zero]*7
 for i,h in enumerate(hs):
  sw=L.ev(S,h);ell=m.I-h;ll=L.ev(m.L[2],ell);T0=4*ell*W[i];T1=(ell-4)*W[i]-3*sw*w[i];v=(2*ell-(ell-4)*ll)*W[i]+3*ll*sw*w[i];r0=2*ell*sw*r4[i];l4=L.ev(m.L[4],ell);ff=cols[-1][i]-L.ev(m.L[4],h);b=[v,ell*v,ell**2*v,2*ll*r0-l4*T0,r0-l4*T1,ff*T0,ff*T1];agg=[a+d for a,d in zip(agg,b)]
  if i<5:
   go=U if i==4 else U*prod(h-hs[j]for j in range(4)if j!=i);d=z-hs[4]if i<3 else sc if i==4 else m.one;out.append([a*go*(h-r)*(h-s)/d for a in b])
 return prior.sample(m,hd,r,s,t)+out+[agg]
def tensor(m,z):
 dat=[];es=[]
 for a,b in combinations(range(2,25),2):
  r,s=m.F(a),m.F(b)
  if r in m.old(z)or s in m.old(z):continue
  e=[m.one,r*s,-r-s]
  if len(es)<3 and L.elim(es+[e])!=len(es)+1:continue
  try:v=[true(m,z,r,s,t)for t in(m.zero,m.one)];w=true(m,z,r,s,m.F(3))
  except (ValueError,ZeroDivisionError,AssertionError):continue
  assert w==[[3*xx-2*yy for xx,yy in zip(row1,row0)]for row1,row0 in zip(v[1],v[0])];es.append(e);dat.append(v)
  if len(es)==5:break
 assert len(es)==5
 ar=[[[L.elim(es[:3],[dat[i][t][j][k]for i in range(3)])for k in range(len(dat[0][t][j]))]for j in range(12)]for t in range(2)]
 for i in(3,4):
  for t in(0,1):assert [[L.dot(es[i],x)for x in row]for row in ar[t]]==dat[i][t]
 return [[[[x,y-x]for x,y in zip(lo,hi)]for lo,hi in zip(v,w)]for v,w in zip(*ar)]
def coeffmat(rows,K):
 lo=sorted(set(tuple(v.count(i)for i in range(3))for v in __import__('itertools').combinations_with_replacement(range(3),3)));hi=sorted(set(tuple(v.count(i)for i in range(3))for v in __import__('itertools').combinations_with_replacement(range(3),4)));mat=[]
 for j in range(4):
  for m in hi:
   a=[]
   for row in rows:
    for n in lo:
     dl=[x-y for x,y in zip(m,n)];a.append(row[j][dl.index(1)]if sorted(dl)==[0,0,1]else K(0))
   mat.append(a)
 return mat
def det(a,K):
 z=K(1);a=[r[:]for r in a]
 for i in range(len(a)):
  j=next((j for j in range(i,len(a))if a[j][i]!=0),None)
  if j is None:return K(0)
  if j!=i:a[j],a[i]=a[i],a[j];z=-z
  x=a[i][i];z*=x
  for r in a[i+1:]:
   y=r[i]/x
   if y!=0:
    for k in range(i+1,len(a)):r[k]-=y*a[i][k]
 return z
def go(p,q,u):
 src=json.loads(gzip.decompress((here/('boundary-'+str(p)+'.json.gz')).read_bytes()));sum0=0
 for entry in src:
  f=P(entry['f'],p);K=FC(modulus=PC(p)(entry['f']),fq_type='FQ_NMOD');z=K(list(map(int,P([0,1],p)%f)));m=L.Model(K,p,q);T=tensor(m,z);C=QC(K);D=C([K(k)for k in entry['D']]);assert D.degree()==60;dn=D.leading_coefficient();D=D/dn;ts=lambda h:[[[h*a+b for a,b in c]for c in r]for r in T[:6]]
  lead=coeffmat([[[b for a,b in c]for c in rr]for rr in T[:6]],K);dl=det(lead,K);assert dl!=0
  for x in (0,1,9):
   rows=[[[a+K(x)*b for a,b in c]for c in r]for r in T[:6]];assert det(coeffmat(rows,K),K)==dl*D(K(x))
  dd=C([K(1)])
  for el in entry['simple']:
   d=C([K(k)for k in el['taupoly']]);assert d.factor()[1]==[(d,1)];dd*=d;S=FC(modulus=PC(p)(el['absolute']),fq_type='FQ_NMOD');zz=S(el['z']);tt=S(el['tau']);evp=lambda f,x:sum((S(int(a))*x**i for i,a in enumerate(f)),S(0));arm=lambda a:evp(a.polynomial(),zz);assert evp(f,zz)==0 and sum(arm(a)*tt**i for i,a in enumerate(d))==0;ee=[S(1),S(el['pi']),S(el['cs'])];la=[S(k)for k in el['lam']];vals=[[sum((v*(arm(a)+tt*arm(b))for v,(a,b)in zip(ee,col)),S(0))for col in r]for r in T];assert all(L.dot(la,r)==0 for r in vals[:6]);ar=[r[:3]+[la[2]*r[3]+la[3]*r[4],la[2]*r[5]+la[3]*r[6]]for r in vals[6:]];assert det5([ar[i]for i in(0,1,2,4,5)],S)==S(el['unit'])!=0;sum0+=f.degree()*d.degree()
  rr=entry['repeat'];t=K(rr['eta']);pi,cs=K(rr['pi']),K(rr['cs']);assert dd*(C.gen()-t)**4==D;raw=[[[a+t*b for a,b in c]for c in r]for r in T[:6]];assert L.elim(coeffmat(raw,K))==58
  for la in([1,0,0,0],[0,1,0,0]):assert all(sum((lv*L.dot([K(1),pi,cs],rj)for lv,rj in zip(la,row)),K(0))==0 for row in raw)
  Pair.F=K;Pair.s=-cs;Pair.v=pi;a=Pair(0,1);b=Pair(-cs)-a;model=L.Model(Pair,p,q)
  for r,s in((a,b),(b,a)):
   hd=old.prefix(model,Pair(z),r,s);v=ind.gram_values(model,hd,Pair(1),Pair(t));assert v==Pair(K(rr['unit'])) and v!=0
 assert sum0==168;print('literal entrywise cubic/quartic tensor probes, tau-leading and three affine pencil determinants, all 168 simple quartic degrees and rank-58 repeated pencil with literal two-fifth square in both orientations',p)
if __name__=='__main__':
 for r in PL:go(*r)
