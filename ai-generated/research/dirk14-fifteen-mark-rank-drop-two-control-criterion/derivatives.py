from source import *
import jets14 as ad
D=ad.D
def v(c):return c if isinstance(c,D)else D(O*c)
def ep(a,b):return a+b
def pp(p,t):return ad.pp(p,t)
def pm(*ls):
 p=[v(1)]
 for k in ls:p=ad.mul(p,k)
 return p
def sub(a,b):return ad.add(a,b,-1)
def rm(a,p):
 a=a.copy();n=len(p)-1
 while len(a)>n:
  fac=a[-1]/p[-1];j=len(a)-len(p)
  for i,t in enumerate(p):a[i+j]=a[i+j]-fac*t
  a.pop()
 return a+[v(0)]*(n-len(a))
def zlin(a,b,c):return [x-b*c for x in a]
def J(a):return ad.prim(a)
def check(vals,jets=True,details=False):
 ad.width=6
 s,m,a,b,z,k=[D(n,[O if i==j else Z for i in range(6)]if jets else None)for j,n in enumerate(vals)];Xj=[v(0),v(1)];one=v(1)
 # Use a monic quintic. Orthogonality is imposed by exact linear solve.
 anchors=[v(0),s,m,v(1)];M4=ad.hull(anchors)
 nu=lambda j:sum((w/(j+i+1)for i,w in enumerate(M4)),v(0))
 P=ad.lin([[nu(i+j)for j in range(5)]for i in range(5)],[-nu(i+5)for i in range(5)])+[one]
 T=pm(M4,P);H=[sum((T[j]/(j-i)for j in range(i+1,10)),v(0))for i in range(9)]
 x0=(1-u)*s;x1=u*s
 Q=ad.fit([x0,x1],[pp(P,x)/(oldmark[i]*s**4)for i,x in [(2,x0),(3,x1)]])
 f=lambda x:pp(P,x)/pp(Q,x);fseed=pp(Q,s)*oldmark[4]*s**4-pp(P,s)
 # Original physical stage-eight determinant in normalized coordinates.
 n=[v(0),v(-1)/5,v(6)/5,v(-2),one]
 p3=[v(0),-one/180,v(3)/180,-one/90]
 ps=[n,[v(0)]+n,p3];qs=[[v(0)],[v(0)],[-one,one]];bs=[[-v(18)/5,v(18)/5],[v(6)/5,-v(36)/5,v(6)],[-one/2,v(3)/2,-one]]
 jp=[J(p)for p in ps];k3=lambda x:(x-u)*(x-1+u)*(x-1)
 def early(x):
  fv=f(s*x)/s**4
  return [pp(p,x)+fv*pp(q,x)for p,q in zip(ps,qs)],[pp(p,x)+fv*pp(q,x)for p,q in zip(jp,bs)],fv
 ea,wa,fa=early(a);eb,wb,fb=early(b);al=wa[0]/ea[0]
 wb=[w+fb*k3(b)*(al*e-u0)/(fa*k3(a))for w,e,u0 in zip(wb,ea,wa)]
 d8=sum((wb[i]*(ea[(i+1)%3]*eb[(i+2)%3]-ea[(i+2)%3]*eb[(i+1)%3])for i in range(3)),v(0))
 # Old forward kernel p_j, q_j=(x-s)x^j.
 zr=[x0,x1,s*a,s*b,z];fr=[f(t)for t in zr];rr=zr+[s];b6=ad.hull(rr);fx=[*fr,oldmark[4]*s**4];hd=[ad.pp(ad.hull(rr[:i]+rr[i+1:]),t)for i,t in enumerate(rr)]
 polys=[pm(Xj,[-s,one],ad.fit(zr,[-y*(t**j)/t for t,y in zip(zr,fr)]))for j in range(3)]
 jps=[J(p)for p in polys];hs=pp(H,s)/s;js=[pp(vv,s)for vv in jps]
 mps=[sum((pp(p,t)/(y*d)for t,y,d in zip(rr,fx,hd)),v(0))for p in jps]
 # All three canonical rough primitive interpolants in the quotient by P, without solving for virtual nodes.
 mult=pm(b6,H);cols=[rm([v(0)]*i+mult,P)for i in range(5)];mmat=[list(r)for r in zip(*cols)]
 UU=[ad.lin(mmat,rm(pm(Q,Q,sub(pm(H,p),[v(0),hs*pp(p,s)])),P))for p in jps]
 W=[pp(p,k)for p in UU];E=[pp(p,k)+f(k)*(k-s)*k**j for j,p in enumerate(polys)]
 ten=[W[j]*E[0]-W[0]*E[j]for j in (1,2)]
 dms=[mps[j]*js[0]-mps[0]*js[j]for j in (1,2)]
 eq=[fseed,d8,*ten,*dms]
 if details:return eq,js,mps,E,W
 return [r.v for r in eq],M([r.d for r in eq])if jets else None
