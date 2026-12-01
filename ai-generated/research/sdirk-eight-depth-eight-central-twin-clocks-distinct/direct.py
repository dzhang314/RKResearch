"""Literal rooted words; both complete reduced projections and all four original cubic fields.
No projected polynomial or head-profile coefficients are used as inputs.
"""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as P,fmpz_mpoly_ctx as Z,fmpz_mod_mpoly_ctx as F,nmod_poly as U
from math import factorial
from itertools import product,combinations
from functools import reduce
import json,hashlib
D=Path(__file__).resolve().parent;lit=SourceFileLoader('twinDistinctRootWords',str(D.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/direct.py')).load_module()
table=lambda q:hashlib.sha256(repr(sorted((ij,int(a))for ij,a in q.to_dict().items())).encode()).hexdigest()
def poly(xx):
 a=P([]);b=P([1]);i=0
 while xx:
  c,r=divmod(xx[0],factorial(i));assert not r;a+=c*b;xx=[y-x for x,y in zip(xx,xx[1:])];b*=P([-i,1]);i+=1
 return a
def source():
 T=Z.get(('g','u','v'));g,u,v=T.gens();words={}
 for t in product('NCI',repeat=3):
  word=''.join(t);grid=[[poly([lit.hist(i,j,k,word)for k in range(4)])for j in range(4)]for i in range(8)]
  p=[ [poly([p[k]for p in row])for k in range(4)] for row in grid]
  a={}
  for j,k in product(range(4),repeat=2):
   for i,z in enumerate(poly([r[k][j]for r in p])):
    if z:a[i,j,k]=z
  words[word]=T.from_dict(a)
 M=words['NNN'];D=words['NIN'];assert D==words['NNI']==words['INN']
 def damp(mask):
  kw=[]
  for i in range(3):
   if i not in mask:kw.append([('N',1)])
   else:
    w='N'*i+'C'+'N'*(2-i);kw.append([('C',2*D),('I',-2*words[w])])
  return sum((a*b*c*words[x+y+z] for (x,a),(y,b),(z,c)in product(*kw)),T.constant(0))
 H=[M,damp((0,1)),damp((1,2)),damp((0,2)),damp(range(3))]
 # Recover the symmetric monomial expansion by subtracting the leading (u+v)^(j-k)(u v)^k.
 h=[H[0],H[1]+H[2],(H[1]-H[2])//(u-v),H[3],H[4]//(u-v)]
 TT=Z.get(('g','S','P'));R=[]
 for y in h:
  acc={};axes={}
  for(i,j,k),a in y.to_dict().items():axes.setdefault((i,j+k),{})[j]=a
  for(i,tot),row in axes.items():
   from math import comb
   for j in range(tot, (tot-1)//2,-1):
    k=tot-j;a=row.get(j,0)
    if not a:continue
    acc[i,j-k,k]=a
    for l in range(j-k+1):row[k+l]=row.get(k+l,0)-comb(j-k,l)*a
   assert not any(row.values())
  z=TT.from_dict(acc);R.append(z//z.content())
 return H,R
def un(p,q):
 if q.is_zero():return U([],p)
 y=q.to_dict();assert all(all(k==0 for k in keys[1:])for keys in y)
 ar=[0]*(q.degrees()[0]+1)
 for keys,c in y.items():ar[keys[0]]=int(c)
 return U(ar,p)
def bivar(p,q,C):
 d=q.to_dict();assert all(k==0 for i,j,k in d)
 return C.from_dict({(i,j):int(x)for(i,j,k),x in d.items()})
def testproj(p,H):
 R=F.get(('g','S','P'),p);Y=F.get(('g','s'),p);g,s,Pv=R.gens();G,S=Y.gens();F0=[R.from_dict({k:int(a)%p for k,a in z.to_dict().items()})for z in H]
 def proj(H):
  return [bivar(p,H[0].resultant(y,2),Y)for y in H[1:]]
 Z0=proj(F0);Z0=[z//G**m for z,m in zip(Z0,[18,18,18,22])];non=[];x=U([0,1],p)
 for c,ord0,ms in [(0,38,[0,1,2,1]),(1,40,[0,2,3,0]),(2,32,[0,1,0,0])]:
  base=[sum(int(a)*G**i*S**j*(c*(S-c))**k for(i,j,k),a in z.to_dict().items())for z in F0];fac=[f for f,e in base[0].gcd(base[3]).factor()[1]if f.degrees()==(5,3)];assert len(fac)==1;C=fac[0];non.append(C)
  DD=[]
  for z,z0 in zip(F0,base):
   if (z0%C).is_zero():
    r0=R.from_dict({(i,j,0):int(a)for(i,j),a in z0.to_dict().items()});y,rem=divmod(z-r0,Pv-c*(s-c));assert rem.is_zero();DD.append(y)
   else:DD.append(z)
  rr=proj(DD);gg=reduce(lambda a,b:a.gcd(b),[un(p,C.resultant(z,1))for z in rr]);f=[U(t,p)for t in fields];expected=x**ord0
  for j,m in zip(f,ms):expected*=j**m
  assert gg*expected.leading_coefficient()==expected
 m=Z0[2]//(non[0]**3*non[1]**2*non[2]);assert m.degrees()==(42,9)and(Z0[2]%(non[0]**3*non[1]**2*non[2])).is_zero()
 wr=[un(p,m.resultant(Z0[i],1))for i in [0,1,3]];assert [q.degree()for q in wr]==[1718,1529,2134]and reduce(lambda a,b:a.gcd(b),wr)==x**14
 print('literal component, three original divided sections and complete main residual verified at',p)
fields=[[-1,12,-36,24],[-1,18,-90,120],[-1,21,-126,210],[-1,24,-168,336]]
places=[[(1009,1006),(1061,782)],[(1009,974),(1019,487)],[(1009,855),(1013,982)],[(1019,992),(1021,765)]]
def testfield(raw,p,r,mask):
 Y=F.get(('u','v'),p);S=[]
 for f in raw:
  d={}
  for(i,j,k),t in f.to_dict().items():d[j,k]=(d.get((j,k),0)+int(t)*pow(r,i,p))%p
  S.append(Y.from_dict(d))
 x=U([0,1],p);out=[]
 for s,orders in zip(S[1:],mask):
  a=un(p,S[0].resultant(s,1));b=x**orders[0]*(x-1)**orders[1]*(x-2)**orders[2];z,rem=divmod(a,b);assert rem.is_zero();out.append(z)
 assert out[0].degree()==36 and reduce(lambda a,b:a.gcd(b),out).is_one()
def run():
 a=json.loads((D/'cover.json').read_text());b=json.loads((D/'fibres.json').read_text());raw,F0=source();assert [table(q)for q in raw]==a['raw']and[table(q)for q in F0]==a['sym']
 print('entire original five-polynomial tensor recovered independently from 3456 rooted-word coordinates and triangular symmetric expansion')
 for p in [1009,1013]:testproj(p,F0)
 for f,ps,mask in zip(fields,places,b['masks']):
  for p,r in ps:
   assert int(U(f,p)(r))==0;testfield(raw,p,r,mask)
  print('original ordered ratios, both complete strict-place controls at cubic leading coefficient',f[-1])
if __name__=='__main__':run()
