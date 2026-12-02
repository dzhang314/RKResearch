"""Literal rooted-tree recursion in the split pair algebra, with no simplifying order hypotheses."""
from base import flat,zero
def check(blocks,N,b,g,top=9,log=True):
 F=blocks[0].F;o,e=F(0),F(1);n=len(N);bd=flat([c.dual(w)for c,w in zip(blocks,b)]);d=[v.dim for v in blocks];ones=flat([c.scalar(e)for c in blocks])
 def ax(v):return [g*(w+sum((a*b for a,b in zip(row,v)if not zero(a)and not zero(b)),o))for w,row in zip(v,N)]
 def prod(v,w):
  r=[];i=0
  for c in blocks:nc=c.dim;r+=c.mul(v[i:i+nc],w[i:i+nc]);i+=nc
  return r
 ts=[1];ds=[1];av=[ax(ones)];assert sum(a*z for a,z in zip(bd,ones))==e;cs=[1]
 for total in range(2,top+1):
  def forest(rem,j):
   if not rem:yield ();return
   for i in range(j,len(ts)):
    if ts[i]>rem:break
    for tail in forest(rem-ts[i],i):yield (i,)+tail
  bank=list(forest(total-1,0));kbad=0
  for ch in bank:
   den=total;v=ones
   for i in ch:v=prod(v,av[i]);den*=ds[i]
   tree=den*sum((a*w for a,w in zip(bd,v)),o)-e
   if total<=9:assert zero(tree),(total,ch)
   kbad+=not zero(tree);ts.append(total);ds.append(den);av.append(ax(v)if total<top else [])
  cs.append(len(bank))
  if log:print('order',total,'trees',len(bank),'nonzero residuals',kbad,flush=True)
 assert cs[:9]==[1,1,2,4,9,20,48,115,286];return cs
