from ninetableau import *
c,ww,f,g,h,aa,B7,report,L,F=tableau();yy=[(1-t)/scale for t in c];R=[ [z*t**6 for z,t in zip(ww,yy)], [b*r*t**3 for b,r,t in zip(ww,g,yy)], [b*r/nz(qb(t))for b,r,t in zip(ww,g,yy)]]
tar=[[scale*b*t**7/7 for b,t in zip(ww,yy)]]+[[Z]*20 for _ in range(2)]
res=[[d-v for d,v in zip(u,lt(r,aa))]for u,r in zip(tar,R)]
for row in res:zero([dot(row,v)for v in F])
def dual(k):
 co=sole(M([z[11:]for z in L]),[-z[k]for z in L]);return [O if i==k else Z for i in range(11)]+co
def null(j):return sole(M([z[:9]for z in F]),[-z[j]for z in F])+[O if i==j else Z for i in range(9,20)]
UL=[dual(k) for k in (9,10)];RR=[null(k)for k in (9,10)]
pool=[]
for j in range(11):
 for k in range(j+1,12):
  for m0 in range(k+1,12):
   ids=[j,k,m0];det=M([v[:12]for v in F+[B7[i]for i in ids]]).det()
   if 0 not in det:pool.append((float(abs(det)),ids))
_,ids=max(pool);W=[B7[i]for i in ids]
T=M([[dot(r,v)for v in W]for r in res]);U=M([[dot(rr,u)for u in UL]for rr in R]);J=M([[dot(r,w)for w in W]for r in RR]);print('basis',ids,'T det',T.det().str(12),'U,J ranks',M([z for z in U.tolist()[:2]]).det().str(10),M([r[:2]for r in J.tolist()]).det().str(10));print('high polynomial residues normalized at actual pole',*[der[i](-qb[0]/nz(qb[1])).str(9)for i in (7,8)]);print('unrepaired restricted errors',[[v.str(5)for v in r]for r in T.tolist()])
