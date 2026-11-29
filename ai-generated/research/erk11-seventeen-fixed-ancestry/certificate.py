"""Construct and re-evaluate the short physical-prefix-zero rooted combination."""
from exact import *
import json
def certificate():
 j=12;q=6;bb={};comb=None
 for i,(row,n) in enumerate(zip(Fh,ns)):
  if n>q:break
  m=[Z]*37;m[i]=O
  v=row[:j]+[rat(int(n==z))for z in range(1,q+1)]+m
  for h,p in sorted(bb.items()):
   if v[h]!=Z:
    c=neg(v[h]);v=[add(x,mul(c,y))for x,y in zip(v,p)]
  h=next((h for h,x in enumerate(v[:j+q])if x!=Z),None)
  if h is not None:
   if h>=j and comb is None:
    ec=inv(v[j+q-1]);comb=[mul(ec,x)for x in v[j+q:]]
   ec=inv(v[h]);bb[h]=[mul(ec,x)for x in v]
 assert comb is not None
 inds=[i for i,x in enumerate(comb)if x!=Z]
 assert all(dot(comb,[Fh[i][k]for i in range(len(comb))])==Z for k in range(14))
 poly=[dot(comb,[rat(int(n==d))for n in ns[:37]])for d in range(1,7)];assert poly==[rat(),rat(1,42),rat(-1,3),rat(4,3),rat(-2),rat(1)]
 return inds,comb,poly
def store():
 inds,comb,poly=certificate();J={'basis':'1,r,s,rs,t,rt,st,rst; r²=3, s²=7, t²=147+42s','grading':'gamma-normalized derivative; nominal X^(n-1)','terms':[]}
 par=lambda i:'('+''.join(par(k)for k in T[i])+')'
 for i in inds:
  v,d=comb[i];J['terms'].append({'id':i,'parenthesis':par(i),'n':ns[i],'numerators':list(v),'denominator':d})
 J['targetP']=['0','1/42','-1/3','4/3','-2','1']
 return json.dumps(J,indent=2)+'\n'
if __name__=='__main__':
 if '--emit' in sys.argv:Path(__file__).with_name('alias.json').write_text(store())
 else:assert Path(__file__).with_name('alias.json').read_text()==store()
 print('Explicit alias verified coördinate-by-coordinate from the actual first fourteen rows and nominal polynomial:',[(i,ns[i])for i in certificate()[0]])
