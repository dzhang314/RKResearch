"""All finite ratio factors of the original generic pair and both literal vertical ratios, at one good parameter place."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import product
from functools import lru_cache
from math import factorial
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as Fq,fq_default_poly_ctx as FP,nmod_poly as NP
import json,os
R=Path(__file__).resolve().parent;sy=SourceFileLoader('sy',str(R/'symbolic.py')).load_module();op=sy.q
old=SourceFileLoader('tw',str(R.parent/'sdirk-eight-depth-eight-double-four-finite-diagonals/certify.py')).load_module()
def cuts(g,inp,n,pts):
 @lru_cache(None)
 def w(s):return sum(a*(40320//factorial(i+1)) for i,a in enumerate(op.spin(inp,s,g)))
 def at(marks):
  ans=0
  for bits in product((0,1),repeat=len(marks)):
   y=['N']*n;a=1
   for (j,k),b in zip(marks,bits):assert y[j]=='N';y[j]='I' if b else 'C';x,z=pts[k];a*=(-x if b else z)
   ans+=a*w(''.join(y))
  return ans
 def cut(l,r):
  l=[(i,i) for i in l];r=[(i-1,i) for i in r];return at(())*at(l+r)-at(l)*at(r)
 return cut
def mix(a,word,b,g):return sum(x*y*(40320//factorial(i+j+1)) for i,x in enumerate(op.spin(a,word,g)) for j,y in enumerate(b))
def setup(f,v,kind):
 P=FP(f);g=P([3]);v=P([v]);x=P.gen();one=P.one();zero=P.zero();H=op.head(g,v);C=[(zero,one),(zero,one),(1-g*(1+3*x/2),one),(1-g*(1+x),one)];long=cuts(g,H,5,C)
 for i,j in ((0,2),(1,3)):
  C[i]=(zero,one);a=long([i],[j]);C[i]=(one,zero);b=long([i],[j]);C[i]=(-a,b)
 E=[long([0],[2,3]),long([0,1],[3])];jj=op.spin([one],'NN',g);Q=[a-g*(1+x)*b for a,b in zip(op.spin(jj,'C',g),jj+[zero])];T=op.spin(jj,'N',g);L=mix(T,'NN',H,g);S=mix(Q,'NN',H,g);assert L.degree()==0;W=[L*a-S*b for a,b in zip(Q,T)];D=[(C[j][1]-C[j][0],C[j][1]) for j in [1,0]]+[(1-g*(1+2*v),one),(1-g*(1+v),one)]
 F=cuts(g,W,4,D)([0],[2,3]);G=E[0].gcd(E[1]).gcd(F);
 if kind in ('v1','v2'):assert E[0].is_zero() and E[1].is_zero() and F.degree()==G.degree()==3
 else:assert [y.degree() for y in E]==[3,3] and G.degree()==1
 return P,C,W,G

def check(f,v,P,C,W,r,vert,certificate=False):
 F,inv,solve=old.tower(P,r);g=F(3);v=F(v);x=F(P.gen());O=F(1);Z=F(0);W=[F(y) for y in W]
 assert all(not F(z).is_zero() for a,z in C[:2]);ab=[F(a*inv(z)) for a,z in C[:2]];cl=[g,F(g*(1+v)),F(g*(1+2*v)),*ab]
 def wh(k,j):return F(mix([Z]*k+[F(factorial(k))],'N'*j,W,g))
 if vert:
  assert (vert=='v1' and cl[3]==cl[1]) or (vert=='v2' and cl[3]==cl[0]);ass=[cl[0],cl[1],cl[2],cl[4]];y=[O]
  for h in ass:y=[F(a-h*b) for a,b in zip([Z]+y,y+[Z])]
  delta=F(sum((w*wh(d,0) for d,w in enumerate(y)),Z));assert not delta.is_zero();return (y,[wh(i,0) for i in range(5)],delta) if certificate else [delta]
 assert all(not F(j-i).is_zero() for a,j in enumerate(cl) for i in cl[:a]);rows=[]
 for j in range(5):
  p=solve([[F(z**k) for z in cl[:j+1]] for k in range(j+1)],[wh(k,4-j) for k in range(j+1)]);assert not p[j].is_zero();rows.append(p)
 N=[[]]
 for j in range(1,5):
  p=rows[j];q=rows[j-1];rr=[]
  for k in range(j):rr.append(F((q[k]-sum((p[i]*N[i][k] for i in range(k+1,j)),Z))*inv(p[j])))
  assert F(sum(rr,Z)+g-cl[j]).is_zero();N.append(rr)
 d=[F(g*c+sum((a*cl[i] for i,a in enumerate(rr)),Z)-c*c*inv(2)) for c,rr in zip(cl,N)];assert F(sum((a*b for a,b in zip(rows[-1],d)),Z)).is_zero();delta=F(sum((a*b*b for a,b in zip(rows[-1],d)),Z));assert not delta.is_zero();return (rows[-1],d,delta) if certificate else [delta]+[row[j] for j,row in enumerate(rows)]
def enc(p):return [[int(z) for z in c.to_list()] for c in p]
def run(fs):
 out={};p=1009
 for key in ('v1','v2','D42','D48'):
  raw=sy.num(fs[key]);assert raw.degree()==fs[key].degrees()[1];res=[]
  for d,m in sorted(raw.factor()[1],key=lambda a:(a[0].degree(),tuple(map(int,a[0])))):
   assert m==1
   if d.degree()==1:f=Fq(p,1);v=f(-int(d[0])*pow(int(d[1]),-1,p)%p)
   else:f=Fq(modulus=PC(p)(list(map(int,d))),var='v');v=f.gen()
   P,C,W,G=setup(f,v,key);ys=[]
   for r,ee in G.factor()[1]:
    assert ee==1 and r.degree()==(3 if key in ('v1','v2') else 1);rr=check(f,v,P,C,W,r,key if key in ('v1','v2') else False);ys.append({'xFactor':enc(r),'residualAndPivots':[enc(t) for t in rr]})
   res.append({'vFactor':list(map(int,d)),'xFibres':ys})
  print(key,'all D(v) place degrees',[len(it['vFactor'])-1 for it in res],'; full-degree x gate, every projected x covered, nonzero original-scalar reduction');out[key]=res
 assert [len(out[k]) for k in ('v1','v2','D42','D48')]==[1,1,6,4];return out
if __name__=='__main__':
 fs,_=sy.factors();j=json.dumps(run(fs),sort_keys=True,separators=(',',':'))+'\n';p=R/'place.json'
 if os.environ.get('RK8_EMIT')=='1':p.write_text(j)
 else:assert p.read_text()==j
