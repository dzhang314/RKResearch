from intertab import *
from itertools import combinations
def highs(frac,ids=None):
 c,w,f,g,h,aa,B7,rep,L,F=tableau(frac);yy=[(1-z)/scale for z in c];ell=[b*z for b,z in zip(w,g)];pole=-qb[0]/nz(qb[1]);k1=nz(der[7](pole));k2=nz(der[8](pole));zero([df*k2-dl*k1]);tau=frac*omega(Z)*df/k1;
 R=[[b*t**6 for b,t in zip(w,yy)],[z*t**3 for z,t in zip(ell,yy)],[z/nz(qb(t))+(tau if i==14 else -tau if i==0 else Z)for i,(z,t)in enumerate(zip(ell,yy))]]
 tar=[[scale*b*t**7/7 for b,t in zip(w,yy)]]+[[Z]*20 for _ in range(2)]
 if ids is None:
  pool=[(float(abs(M([v[:12]for v in F+[B7[i]for i in ids]]).det())),ids)for ids in combinations(range(12),3)];_,ids=max(pool)
 W=[B7[i]for i in ids];R0=[[v-u for v,u in zip(t,lt(r,aa))]for t,r in zip(tar,R)]
 for row in R0:zero([dot(row,v)for v in F])
 def dual(k):return [O if i==k else Z for i in range(11)]+sole(M([z[11:]for z in L]),[-z[k]for z in L])
 def null(j):return sole(M([z[:9]for z in F]),[-z[j]for z in F])+[O if i==j else Z for i in range(9,20)]
 UL=[dual(k)for k in (9,10)];RR=[null(j)for j in (9,10)];T=M([[dot(r,v)for v in W]for r in R0]);U=M([[dot(r,uu)for uu in UL]for r in R]);J=M([[dot(r,v)for v in W]for r in RR]);U2=M(U.tolist()[:2]);J2=M([row[:2]for row in J.tolist()]);SU=M([row[:2]for row in T.tolist()[:2]]);corr=U2.inv()*SU*J2.inv() if 0 not in U2.det()and 0 not in J2.det()else M(2,2)
 return ids,T,U,J,corr,T-U*corr*J
if __name__=='__main__':
 ids,T,U,J,co,D=highs(O/2,[6,8,11]);print('fixed-data rank-three determinant',nz(T.det()).str(10),'complement',ids)
