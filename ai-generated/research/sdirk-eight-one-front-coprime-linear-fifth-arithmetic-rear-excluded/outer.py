from inner import *
from flint import fmpz_poly as ZP,fmpq_poly as QP
from hashlib import sha256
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
def cong(A,B):return A[0]*B[0]+2*A[1]*B[1],A[0]*B[1]+A[1]*B[0]
def pdiv(A,B):
 v=cong(A,(B[0],-B[1]));w=B[0]**2-2*B[1]**2
 qq=tuple(z//w for z in v);u=cong(qq,B);rr=(A[0]-u[0],A[1]-u[1]);return qq,rr
def prz(A):
 den=lcm(*(int(z.denom()) for z in A));cs=[(q*den).numer() for q in A];d=gcd(*(int(z.content()) for z in cs));return tuple(QP(q)/d for q in cs) if d else tuple(QP([]) for _ in cs)
def kgcd(A,B):
 a,b=prz(A),prz(B)
 while max(z.degree() for z in b)>=0:
  q,r=pdiv(a,b);a,b=b,prz(r)
 return a
def powu(x,n):
 q=(QP([1]),QP([]))
 for i in range(n):q=cong(q,x)
 return q
def deg(x):return max(z.degree() for z in x)
def outer():
 E,r,guards,innerheight=saturated();ae=pair(E);pr={'inner':innerheight}
 def pol(nm,X):
  a,b,rows=unires(ae,X,nm);pr[nm]=rows;return QP(a),QP(b)
 P=pol('eliminate',r);J=pol('qAtFifth',pair(guards['qy']));L=pol('legendreAtFifth',pair(guards['yG']));m=kgcd(J,L);assert deg(m)==20;c=kgcd(P,m);print('actual intersecting excluded fifth',deg(c),flush=True);assert deg(c)==20
 d=powu(c,5);res,rem=pdiv(P,d);assert rem==(QP([]),QP([])) and deg(res)==1003;print('original 1003 root residual, exact fifth-contact valuation >=5',flush=True)
 def hash_(t):return sha256(str([str(z) for z in t[0].coeffs()]+[':']+[str(z) for z in t[1].coeffs()]).encode()).hexdigest()
 print('exact projection digests',*[hash_(z) for z in (P,J,L,c,res)],flush=True);return r,P,c,res,J,pr
