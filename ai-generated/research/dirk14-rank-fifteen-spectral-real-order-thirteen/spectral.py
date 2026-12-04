from pre import *
def spec(vs,jets=True):
 # Independent variables s,m,a,b,z,beta,lambda/10^7.
 ad.width=7;s,m,a,b,z,be,la=[D(n,[O if i==j else Z for i in range(7)]if jets else None)for j,n in enumerate(vs)]
 mm=ad.hull([v(0),s,m,v(1)]);nu=lambda k:sum((r/(i+k+1)for i,r in enumerate(mm)),v(0))
 PP=ad.lin([[nu(i+j)for j in range(5)]for i in range(5)],[-nu(i+5)for i in range(5)])+[v(1)]
 old=[s*(1-u),s*u];Q=ad.fit(old,[pp(PP,t)/(s**4*oldmark[i+2])for i,t in enumerate(old)])
 fseed=oldmark[4]*s**4*pp(Q,s)-pp(PP,s);xs=[*old,s,s*a,s*b,z];ws=[pp(Q,t)/pp(PP,t) for t in xs]
 ls=[w/pp(ad.hull(xs[:i]+xs[i+1:]),x)for i,(x,w)in enumerate(zip(xs,ws))]
 M6=lambda ns:sum((c*y for c,y in zip(ls,ns)),v(0));eq=[]
 for j in range(5):
  ip=lambda t:t**(j+3)/(j+3)-s*t**(j+2)/(j+2)
  eq.append(M6([ip(t)for t in xs])-la*10000000*ip(s)-be*M6([(t-z)*(t-s)*t**(j+1)for t in xs]))
 eq=[fseed,*eq]
 return [q.v for q in eq],M([q.d for q in eq])if jets else None
def joined(x,jets=True):
 # s,m,a,b,z,beta,lambda/10^7,k
 sp,j=spec(x[:7],jets);f,k=check([x[i]for i in (0,1,2,3,4,7)],jets)
 if not jets:return sp+f[2:4],None
 row=[w+[Z]for w in j.tolist()]
 for i in (2,3):row.append([k[i,c]for c in range(5)]+[Z,Z,k[i,5]])
 return sp+f[2:4],M(row)
def certall(seed):
 x=list(map(A,seed))
 for i in range(8):
  rr,j=joined(x);dn=sole(j,rr);x=[(v-d).mid()for v,d in zip(x,dn)]
 r,j=joined(x);cr=M([[z.mid()for z in row]for row in j.tolist()]).inv();box=[q+A(0,A('1e-150'))for q in x];res=cr*M([[z]for z in r]);_,jb=joined(box)
 op=M([[O if i==j else Z for j in range(8)]for i in range(8)])-cr*jb
 nm=max(sum(abs(t).upper()for t in row)for row in op.tolist());dp=max(abs(z).upper()for z in res);assert dp+nm*A('1e-150')<A('1e-150'),(dp,nm)
 return box,(dp,nm,j.det())
