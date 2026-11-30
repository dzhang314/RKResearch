from compact import *
from directclock import build
from compact_receipts import finish
from math import comb
def test():
 AA,BB=build(p,v,u);_,_,H,rest,_=support_from_reconstructed(AA,BB)
 # Independently reconstruct both leading tangent forms at each split fourth in characteristic 953.
 T=build(953,707,85);P0=953;X=NP([0,1],P0);ds=fv(sources()[5],P0,707,85,888);ss=sorted(int(k) for k,e in ds.roots())
 for j,s in enumerate(ss):
  A=[]
  for F,q,dg in zip(T,(4,2),(140,176)):
   a=[]
   for i in range(q+1):
    k=q-i;a.append(sum(int(c)*comb(dg-u,k)*comb(t,i)*pow(888,dg-u-k,P0)*pow(s,t-i,P0) for (u,t),c in F.to_dict().items() if dg-u>=k and t>=i)%P0)
   A.append(NP(a,P0))
  aa,b=A;assert (aa.degree(),b.degree())==(4,2) and (aa%b).is_zero();keep('simpleTangent'+str(j),P0,b,b.derivative())
 finish();print('all seven compactness receipts reproduced at both full literal clock-plane grids, including degree-16669 leading unit and complete diagonal supports',flush=True)
if __name__=='__main__':test()
