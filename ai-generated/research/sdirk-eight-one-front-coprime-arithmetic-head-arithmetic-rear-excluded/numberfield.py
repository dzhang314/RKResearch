from math import factorial,lcm,gcd
from flint import fmpz_mpoly_ctx,nmod_mpoly_ctx,fmpz_poly as ZP,fmpq_poly as QP
def deg(z):return max(f.degree() for f in z)
def base(z):
 ds=z.to_dict();den=lcm(*[int(w.q)*(2 if v else 1) for (j,i,k,v),w in ds.items()]);return den,{m:int(w.p)* (den//(int(w.q)*(2 if m[-1] else 1))) for m,w in ds.items()}
def proth():
 for k in range(2**17+1,2**21,2):
  p=(k<<40)+1
  for a in (3,5,7,11,13,17,19,23,29,31):
   if pow(a,(p-1)//2,p)==p-1:
    z=pow(a,(p-1)//8,p);dd=(z+pow(z,-1,p))%p;assert dd*dd%p==2;yield p,a,dd;break
def pair(z):
 den,ss=base(z);C=fmpz_mpoly_ctx.get(('g','s'));a,b=(C.from_dict({(i,k):w for (j,i,k,vv),w in ss.items() if vv==v}) for v in range(2));cd=gcd(int(a.content()),int(b.content()));return (a//cd,b//cd)
def unires(E,F,nm):
 m=max(t.degrees()[1] for t in E);n=max(t.degrees()[1] for t in F);dx=max(t.degrees()[0] for t in E)*n+max(t.degrees()[0] for t in F)*m;m,n,dx=map(int,(m,n,dx))
 L1=lambda Z:sum(abs(int(a)) for p in Z for a in p.to_dict().values());bnd=(1<<((m+n)//2))*factorial(m+n)*L1(E)**n*L1(F)**m;acc=[[0]*(dx+1) for i in range(2)];M=1;ps=[];storage=[{(int(j),int(i)):int(y) for (i,j),y in X.to_dict().items()} for P in (E,F) for X in P]
 for p,w,delta in proth():
  C=nmod_mpoly_ctx.get(('s','g'),p);out=[]
  for d in (delta,-delta):
   def group(j):
    aa,bb=storage[j:j+2];vv={k:a%p for k,a in aa.items()}
    for k,b in bb.items():vv[k]=(vv.get(k,0)+d*b)%p
    return C.from_dict(vv)
   e,f=group(0),group(2);assert e.degrees()[0]==m and f.degrees()[0]==n;r=e.resultant(f,0);rd=r.to_dict();assert r.degrees()[1]<=dx;out.append([int(rd.get((0,i),0)) for i in range(dx+1)])
  l,r=out;i2=pow(2,-1,p);i2d=pow(2*delta,-1,p);ivm=pow(M,-1,p)
  for j in range(dx+1):
   for ac,c in ((acc[0],(l[j]+r[j])*i2),(acc[1],(l[j]-r[j])*i2d)):ac[j]+=M*((c-ac[j])*ivm%p)
  M*=p;ps.append((p,w,delta))
  if M>2*bnd:break
 assert M>2*bnd;A,B=[ZP([v if 2*v<=M else v-M for v in ac]) for ac in acc];assert max(abs(int(z)) for f in (A,B) for z in f.coeffs())<=bnd;co=gcd(int(A.content()),int(B.content()));A,B=A//co,B//co;print('original lifted outer univariate',nm,dx,A.degree(),B.degree(),len(ps),(2*bnd).bit_length(),M.bit_length(),flush=True);return A,B,((2*bnd).bit_length(),ps)
