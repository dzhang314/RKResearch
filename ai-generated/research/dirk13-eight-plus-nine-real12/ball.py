from flint import arb as R,arb_mat as Mat,ctx
from math import prod
from fractions import Fraction as Q
ctx.dps=110
rat=lambda n,d=1:R(n)/d
qsum=rat(6,7);qprod=rat(37,429);delta=(qsum*qsum-4*qprod).sqrt()
u=((qsum-delta)/2).sqrt();v=((qsum+delta)/2).sqrt()
x=[rat(1,4),(1-v)/2,(1-u)/2,rat(1,3),rat(2,3),(1+u)/2,(1+v)/2,rat(3,4),R(1)]
y=[1-t for t in x];tt=[rat(1),rat(1,4),rat(1,9),u*u,v*v]
wc=Mat([[t**k for t in tt]for k in range(5)]).solve(Mat([[rat(1,2*k+1)]for k in range(5)]))
w=[wc[i,0]/2 for i in (1,4,3,2,2,3,4,1,0)]
wp=[[b*t**j for b,t in zip(w,y)]for j in range(6)]
der=[prod(t-e for j,e in enumerate(x[:8])if i!=j)for i,t in enumerate(x[:8])]
ps=[(j,[j,j+1,j+2,l])for j in range(1,6)for l in range(j+3,9)]
dg=[(j,k,[1/prod(y[i]-y[h]for h in k if h!=i)for i in k])for j,k in ps]
ri=[8,3,11,0,10,13,4,2,6,7,9,1,12]
cj=[12,10,14,0,11,5,9,4,13,3,8,2,7]
def diag(M,q):return [sum(a*b for a,b in zip(col,q))for col in zip(*M)]
def times(M,q):return [sum(a*b for a,b in zip(row,q))for row in M]
def setup(s):
 a=s;b=3*s/2;B=[t*(t-a)*(t-b)for t in x];S=[2*e*(3*t*t-2*(a+b)*t+a*b)for t,e in zip(x,B)];F=[e**2 for e in B]
 assert all(0 not in e for e in B[:8]+[S[0],s])
 G=[w[7]*y[7]**3/6*der[7]*B[7]/(h*e)for h,e in zip(der,B[:8])]+[R(0)];g=[a/b for a,b in zip(G,w)]
 U=[[e*t**d for e,t in zip(B,x)]for d in (0,1,3,4)]
 N=[[R(0)for _ in range(9)]for _ in range(9)];h=y[7]
 for j in range(7):
  v=y[j];t=(g[j]-v**3/6)/(h*(h-v));d=v/2-h*t/v
  N[j][j]=d;N[7][j]=w[j]*t/w[7];N[8][j]=w[j]*(v-t-d)/w[8]
 N[7][7]=h/2;N[8][7]=w[7]/w[8]*h/2
 for i,row in enumerate(N):row[0]+=(F[i]-sum(t*z for t,z in zip(row,S)))/S[0]
 a=[u-v/4 for u,v in zip(diag(N,wp[3]),wp[4])];b=diag(N,G);c=[u-v/5 for u,v in zip(diag(N,wp[4]),wp[5])];yg=[u*v for u,v in zip(y,G)];d=diag(N,yg)
 res=times(U,a)+times(U,b)+times(U[:3],c)+times(U[:3],d)
 C=[];V=[]
 for j,k,cc in dg:
  val=[q[j]-S[j]/S[0]*q[0]for q in U]
  h=sum(ci*g[i]for i,ci in zip(k,cc));d=sum(y[i]for i in k);a=sum(ci*y[i]*g[i]for i,ci in zip(k,cc))
  C.append([*val,*[h*v for v in val],*[d*v for v in val[:3]],*[a*v for v in val[:3]]])
  dN=[[R(0)]*9 for _ in range(9)]
  for i,ci in zip(k,cc):dN[i][j]=ci/w[i];dN[i][0]=-ci/w[i]*S[j]/S[0]
  V.append(dN)
 return [list(row)for row in zip(*C)],res,N,V,U,G,S,F
def dets(s,typ):
 M,b,*_=setup(s)
 if typ=='D':return Mat([[M[i][j]for j in cj]+[b[i]]for i in range(14)]).det()
 if typ=='m':return Mat([[M[i][j]for j in cj]for i in ri]).det()
def acomp(q):return R(str(q))
def bracket(l,r,steps=80):
 l,r=Q(l),Q(r);dl=dets(acomp(l),'D');dr=dets(acomp(r),'D')
 assert dl*dr<0,(l,r,dl,dr)
 for i in range(steps):
  t=(l+r)/2;d=dets(acomp(t),'D')
  assert d>0 or d<0
  if dl*d<0:r=t;dr=d
  else:l=t;dl=d
 u=acomp((l+r)/2)+R(0,acomp((r-l)/2).upper());m=dets(u,'m')
 print('scale',float(l),'bracket',l,r,'det signs',int(dl>0),int(dr>0),'nonzero 13 minor throughout',m.str(8),flush=True)
 assert m>0 or m<0
 return u
if __name__=='__main__':
 for l,r in [('0.05826','0.05828'),('0.28109','0.28112'),('0.61767','0.61769'),('1.22441','1.22444')]:bracket(l,r)
