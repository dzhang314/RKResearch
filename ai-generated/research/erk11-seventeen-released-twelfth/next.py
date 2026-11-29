from replant import *
def next13():
 j=11;v=[col[:j]for col in Fh];p5=decoder(v,5);bb,_=echelon(rows(v,5));free=[i for i in range(j) if i not in bb];assert len(free)==2
 null=[]
 for i in free:
  y=[Z]*j;y[i]=O
  for h,p in sorted(bb.items(),reverse=True):y[h]=neg(dot(p[h+1:],y[h+1:]))
  null.append(y)
 M=[]
 for i,(n,t,r)in enumerate(zip(ns,T,v)):
  if n>7:break
  nc=[Z]*7;tc=[Z]*6;hh=[Z]*2
  if n==7 and len(t)==1:
   s=t[0];vec=v[s];assert ns[s]==6
   hh=[mul(rat(6),dot(h,vec))for h in null]
   for d,p in enumerate(p5):
    z=dot(p,vec);nc[d+1]=mul(rat(6,d+1),z);tc[d]=mul(rat(-6),z)
   tc[5]=rat(6)
  else:nc[n-1]=O
  M.append(r+hh+nc+tc+[rat(factorial(n-1),factorial(n+4))])
 bb,ids=echelon(M)
 rem=[r[13:]for h,r in sorted(bb.items())if h>=13];print('old + 2 nuisance ranks',sum(h<13 for h in bb),'quotient basis rank',len(rem),'pivots',sorted(bb),flush=True)
 return rem,p5,null,M
if __name__=='__main__':
 rem,*_=next13()
 import mpmath as mp
 mp.mp.dps=90;x=mp.sqrt(3);y=mp.sqrt(7);z=mp.sqrt(147+42*y);h=[1,x,y,x*y,z,z*x,z*y,z*x*y];nv=lambda t:sum(u*v for u,v in zip(h,t[0]))/t[1]
 for r in rem:print([float(nv(t))for t in r],flush=True)
