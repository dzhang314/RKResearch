"""All finite characteristic-zero transfer targets at the two completely specified coefficient places."""
from origin import *
sys.path.insert(0,str(here.parent/'sdirk-eight-mixed-quintic-arithmetic-entire-weight-independent-eighth'))
from field import Field
from affine_receipts import keep
places=((1031,752,316),(114689,55626,13970));sgrade=(3,5,4,6);cutgrade=(11,13,12,14,14,14,18,18,22,18)
def inter(R,xs,ys):
 X=R.gen();q=R([]);t=R([1])
 for x,y in zip(xs,ys):q+=t*((y-q(x))/t(x));t*=X-x
 return q
def sy(F,a,b,n,m):
 da,db=a.degree(),b.degree();K=F.K
 if da<0 or db<0 or (da<n and db<m):return K(0)
 z=F.res(a,b)
 if da<n:z*=(-1)**((n-da)*m)*b.leading_coefficient()**(n-da)
 if db<m:z*=a.leading_coefficient()**(m-db)
 return z
def rsheights(F,rows,d):
 R,K=F.R,F.K;hh=[];ds=sgrade
 for i,j in combinations(range(4),2):
  n,m=ds[i],ds[j];N=(n+m)*d;xx=[K(x) for x in range(N+4)];ys=[]
  for x in xx:
   evalr=lambda row:sum((q*x**k for k,q in enumerate(row)),R([]));ys.append(sy(F,evalr(rows[i]),evalr(rows[j]),n,m))
  a=inter(R,xx[:N+1],ys[:N+1]);assert all(a(x)==z for x,z in zip(xx,ys));hh.append(a)
 return hh
def heightset(p,u,fs,labels,exact_quot=None):
 t19,a9,cross=labels;A9=units(spec(a9,p,u),p);x=NP([0,1],p);Q4=NP([1,-20,180,-840,1400],p);P=units(fs[0].resultant(fs[4],1),p);assert P.degree()==599
 prim=mon(P);D=x**50*mon(Q4)**8*mon(A9)**2;Pq,r=divmod(prim,D);assert r.is_zero() and Pq.degree()==499 and Pq.gcd(D)==1
 if exact_quot is not None:assert mon(units(spec(exact_quot,p,u),p))==Pq
 heights=[]
 for i,j in combinations(range(10),2):
  a=fs[i].resultant(fs[j],1)
  if not a.is_zero():heights.append(units(a,p))
 h=reduce(lambda a,b:a.gcd(b),heights);assert h==x**28*mon(Q4)**8*mon(A9)**2
 for i in range(1,30):
  c=sum((a*pow(i,k,p) for k,a in enumerate(heights)),NP([],p))
  if Pq.gcd(c)==1:keep('p'+str(p)+'global',p,Pq,c);break
 else:raise ArithmeticError('no unit height mixture')
 print('place',p,'original degree 599, complete quotient degree 499; whole gcd 78 = gamma^28 slope4^8 A9^2; divided gcd 1',flush=True)
def local(p,v,u,rows,cuts,labels,ex):
 ts=[units(spec(q,p,u),p) for q in labels[:2]];Q4=NP([1,-20,180,-840,1400],p);ts.append(Q4);count=0
 for label,fp in zip(('T19','A9','L4'),ts):
  assert fp.degree()=={'T19':19,'A9':9,'L4':4}[label] and fp.gcd(fp.derivative())==1;ff=sorted([a for a,e in fp.factor()[1] if e==1],key=lambda q:(q.degree(),tuple(map(int,q.coeffs()))));assert sum(q.degree() for q in ff)==fp.degree()
  for slot,h in enumerate(ff):
   F=Field(h,p);R,K,G=F.R,F.K,F.U;X=R.gen();fx=F.fourth;F.note(G);rs=[[fx(q) for q in row] for row in rows];d=4
   if label=='L4':
    A,B=K(2+2*v),K(2-2*v);L=lambda x: x**4-2*x**3+9*x**2/7-2*x/7+K(1)/70;l=2*L(G*A)/(A-1);assert (l-2*L(G*B)/(B-1)).is_zero()
    H=(6-18*X+9*X**2-X**3)/8;D,rm=divmod(L(G*X)-l*H,(X-A)*(X-B));assert rm.is_zero() and D.degree()==2 and D.leading_coefficient()==G**4;D=D.monic()**2;ps=[]
    for a in cuts:
     q,t=divmod(fx(a),D);assert t.is_zero();ps.append(q)
    ix=next(i for i,q in enumerate(ps) if q.degree()==cutgrade[i]-4);F.note(ps[ix].leading_coefficient());assert F.allgcd(ps).degree()==0
   else:
    head=ex[0] if label=='T19' else ex[5];a,b=[fx(spec(q,p,u))[0] for q in head];F.note(b);rho=-a/b
    if label=='T19':
     rr=[]
     for a,b,c in rs:assert (a+rho*b+rho**2*c).is_zero();rr.append([b+rho*c,c])
     ps=rsheights(F,rr,1);assert ps[0].degree()==8;F.note(ps[0].leading_coefficient());assert F.allgcd(ps).degree()==0
    else:
     ps=rsheights(F,rs,2);assert ps[0].degree()==16 and ps[1].degree()==14;F.note(ps[0].leading_coefficient());headR=[fx(spec(q,p,u))[0] for q in ex[3]];assert R(headR)(rho).is_zero();d=(X-rho)**3;assert reduce(lambda a,b:a.gcd(b),ps)==d
     q,t=divmod(ps[1],d);assert t.is_zero() and q.degree()==11;ps[1]=q;assert F.allgcd(ps).degree()==0
   keep('p'+str(p)+label+str(slot),p,h,F.lift(F.wit));count+=1
  print(p,label,'all complete diagonal field degrees',[h.degree() for h in ff],'original masked fibers excluded',flush=True)
 return count
