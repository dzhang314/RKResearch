from finish import *
from certify import run,Q,U,dot as Dot
from trees import catalog
from math import prod
def maglow(x):return min(abs(x.lo),abs(x.hi)) if x.nonzero() else 0
def rank(rows,n,ids):
 B=[r[:n] for r in rows];ix=list(ids);pv=[]
 for j in range(n):
  k=max(range(j,len(B)),key=lambda i:maglow(B[i][j]));p=B[k][j]
  assert p.nonzero(),('pivot',j)
  B[j],B[k]=B[k],B[j];ix[j],ix[k]=ix[k],ix[j];pv.append(ix[j])
  for i in range(j+1,len(B)):
   a=B[i][j]/B[j][j]
   for h in range(j+1,n):B[i][h]=B[i][h]-a*B[j][h]
 return pv
def bounds(x):return (float(x.lo/U),float(x.hi/U))
def check():
 xs=run();A,b,pre,aux=build(xs,Q);S,G,gm,gap,actL,cs,sg=aux;Z=Q(0);O=Q(1)
 c=[sum(row,Z) for row in A];u=S[7];r,a,b0,u0,w=xs[:5];z=S[1];m=-(w*w-Q(6)*w+Q(4))/(w*(w-Q(2)))
 assert (O+m).nonzero() and all((x-y).nonzero()for i,x in enumerate(S+[O])for y in (S+[O])[:i])
 assert gap.nonzero() and all(g.nonzero()for g in gm[1:])
 A14,B14,t14=pre[0];A15,B15,t15=pre[1];A16,B16,t16=pre[2]
 assert A14[13][12].nonzero() and A15[14][13].nonzero() and A16[15][14].nonzero()
 for aa,qq,th in pre:
  ids=[0,6]+list(range(7,len(aa)))
  assert all(q[j].nonzero()for q in qq[:min(len(qq),17-len(aa))]for j in ids)
 ids=[0,6]+list(range(7,17));assert all(b[i].nonzero()for i in ids)
 T,sz=catalog(5);R=[];J=[]
 for t,k in zip(T,sz):
  v=[prod((J[h][i]for h in t),start=O)for i in range(8)];R.append(v);J.append([Q(k)*Dot(v,row)for row in A14[:8]])
 print('first eight actual rank through five: nonzero minor rows',rank(R,8,range(len(T))))
 s0=Q(3)*ev(G,Q(2)*z/w)-O
 assert s0.nonzero() and t14[11].nonzero() and (S[6]-u).nonzero()
 for rr in range(2):
  assert pre[rr+1][1][0][-1].nonzero()
 defect=Q(12)*Dot(b,[x**11 for x in c])-O
 assert defect.lo>Q(-521,10**8).hi and defect.hi<Q(-520,10**8).lo
 print('ordinary size-twelve bush 12*b*c^11-1 strictly in (-0.00000521,-0.00000520).')
 print('all eleven scalar sites distinct, all retained physical b masses nonzero, both clone taps and u-to-u edge nonzero, all direct donor pivots and physical denominators nonzero.')
 print('ordinary active masses',[round(v.lo/U,10)for i,v in enumerate(b)if i in ids])
 print('max |A| or |b| bound',max(v.mag()for row in A+[b]for v in row)/U)
if __name__=='__main__':check()
