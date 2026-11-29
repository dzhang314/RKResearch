"""Independent finite literal head reconstruction using zero/one trial amplitudes
and rectangular interpolation, followed by the alternate terminal fit."""
from flint import nmod_mpoly_ctx,nmod_poly
from itertools import product
from functools import lru_cache
from rear import fibers
def direct(front,idx,p=719,v=395,w=206):
 P=lambda z:nmod_poly(z,p);X=P([0,1]);iv=lambda n:pow(int(n)%p,-1,p)
 r=(iv(2) if not idx else (5+w)*iv(10))%p
 A=(2+v)%p;B=(2-v if front=='star' else 3+2*v)%p;m=(0 if front=='star' else (1+3*v)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p
 S3=X**3-3*iv(2)*X**2+3*iv(5)*X-iv(20);q,rr=divmod(S3,X-r);assert not rr
 L4=X**4-2*X**3+9*iv(7)*X**2-2*iv(7)*X+iv(70)
 H=(A*B-(A+B+A*B)*X+(1+(A+B)*iv(2))*X**2-iv(3)*X**3)*iv(-4*iv(3)+2*(A+B)-2*A*B)
 line=lambda x,y:((B-X)*x+(X-A)*y)*iv(B-A)
 LA=line(1,(hb+m*ha)*iv(hb));LT=line((A**3+A-1-A**4*iv(4))*iv(ha),(B**3+B-1-m+m*A**3-B**4*iv(4))*iv(hb))
 def ip(xs,vals,n):
  f=P([]);pad=P([1])
  for z,h in zip(xs[:n+1],vals):f+=pad*((int(h)-int(f(z)))*iv(pad(z)));pad*=X-z
  assert all(int(f(z))==int(h) for z,h in zip(xs,vals));return f
 def point(g,s):
  if s in (A,B):return
  hs=int(H(s));actual=(ha,hb,hs);nodes=(A,B,s)
  lr=line(int(q(g*A))*iv(ha),int(q(g*B))*iv(hb));le=line(int(L4(g*A))*iv(ha),int(L4(g*B))*iv(hb));e2=(s-A)*(s-B)
  j4=(int(lr(s))*hs-int(q(g*s)))*iv(e2)%p
  m0=s-1-2*hs;m1=s*s*iv(2)-s-2*hs;al=(B*m0-m1)*iv(B-A)%p;be=m0-al
  D=(int(L4(g*s))-int(le(s))*hs)*iv(e2)%p
  R1=(hs+al*ha+be*hb-int(LA(s))*hs)*iv(e2)%p
  R2=(s**3-s**4*iv(4)+2*hs+al*A**3+be*B**3-int(LT(s))*hs)*iv(e2)%p
  vals=[];ys=[]
  for y in range(20):
   if y in (A,B,s):continue
   def taps(hv):
    m0=y-1-2*hv;m1=y*y*iv(2)-y-2*hv;m2=y**3*iv(3)-y*y-4*iv(3)*hv
    co=[(m2-(b+c)*m1+b*c*m0)*iv((a-b)*(a-c)) for a,b,c in [(A,B,s),(B,s,A),(s,A,B)]]
    a=hv+sum(h*z for h,z in zip(actual,co))-int(LA(y))*hv
    t=y**3-y**4*iv(4)+2*hv+sum(h**3*z for h,z in zip(nodes,co))-int(LT(y))*hv
    lg=int(L4(g*y))-int(le(y))*hv;return (D*a-R1*lg)%p,(D*t-R2*lg)%p
   lo=taps(0);hi=taps(1);qy=int(q(g*y));ly=int(lr(y))
   row=[]
   for z0,z1 in zip(lo,hi):
    ee=z1-z0;raw=ly*z0+qy*ee
    vv=(raw*iv((y-A)*(y-B))+ee*j4)*iv(y-s)%p
    row.append(vv)
   vals.append(row);ys.append(y)
   if len(ys)==5:break
  fy=[ip(ys,[v[j] for v in vals],2) for j in (0,1)]
  return [j4,*[int(f[i]) for f in fy for i in range(3)]]
 ss=[i for i in range(12) if i not in (A,B)][:7];gs=list(range(2,11));pts=[]
 for sv in ss:
  vv=[point(g,sv) for g in gs];pts.append([ip(gs,[q[j] for q in vv],2 if j==0 else 6) for j in range(7)])
 U=nmod_mpoly_ctx.get(('g','s','y'),p);G,S,Y=U.gens();fs=[]
 for j in range(7):
  pol={}
  for k in range(3 if j==0 else 7):
   wv=ip(ss,[int(v[j][k]) for v in pts],2 if j==0 else 4)
   for l,z in enumerate(wv.coeffs()):
    if z:pol[k,l,0]=int(z)
  fs.append(U.from_dict(pol))
 f,b,c=fs[0],sum((fs[j+1]*Y**j for j in range(3)),U.constant(0)),sum((fs[j+4]*Y**j for j in range(3)),U.constant(0))
 n5=b.resultant(c,2);n=f.resultant(n5,1)
 def uni(vv):return P([int(vv.to_dict().get((i,0,0),0)) for i in range(vv.degrees()[0]+1)])
 n=uni(n);x=1-X;Q=lambda z:q(z)
 la,lb=q(X*A)*iv(ha),q(X*B)*iv(hb);slope=(lb-la)*iv(B-A);b0=la-A*slope
 # Res_Y(slope*Y+b0,Q(gY)), no division by the slope.
 second= X**2*b0*b0-int(q[1])*X*b0*slope+int(q[0])*slope*slope
 for guard in (X,X*A-r,X*B-r,q(X*A),q(X*B),slope,x-r,q(x),x-X*A,x-X*B,second):
  while (h:=n.gcd(guard)).degree()>0:n=n//h
 n=n//n.gcd(n.derivative());n=n*iv(n.leading_coefficient())
 raw=lambda v:{(j,i,k):int(w) for (k,i,j),w in v.to_dict().items()}
 data=[*map(raw,(f,b,c,n5)),{(0,0,i):int(z) for i,z in enumerate(n.coeffs())}]
 assert (f.degrees(),b.degrees(),c.degrees(),n.degree())==((2,2,0),(6,4,2),(6,4,2),31 if front=='star' else 36)
 print('independent raw trial-amplitude full regular input',front,idx,p,'diagonal degree',n.degree(),flush=True)
 fibers(front,idx,p,v,w,data,n.degree(),True)
if __name__=='__main__':
 for front,idx in product(('star','arithmetic'),range(2)):direct(front,idx)
