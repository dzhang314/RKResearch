"""Paid true fifth Legendre-pivot cut, original H54 arithmetic and all its physical clock fibers."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
prev=here.parent/'sdirk-eight-mixed-quintic-arithmetic-three-head-isomorphism-weight-independent-eighth'
sys.path.insert(0,str(prev))
from iso import f,fv,root,det,ratioforms,zrows,NP,QP,Q,lru_cache,reduce,combinations,sha256,physical,spec,uni,originals,combine
from parents import ley,invc
from flint import fmpq_poly as P,nmod_mat as Mat
from pivot_receipts import keep,matkeep
LPL=((631,584,345,629),(953,707,85,888))
GPL=((1783,79,191),(1129,203,238))
@lru_cache(None)
def sources():
 (ea,et,pa,pt,q,J,rs),(A,B,m,ha,hb,H,D,RA,RT,l,*_)=f.geometry('arithmetic')
 c=1-(1+f.uu)*f.gg;t=1-f.gg;g,s,y=f.gg,f.ss,f.yy;rd=f.rd;k=rd(1+2*f.uu-f.uu**2)
 def gl(y0):return rd((g*B-y0)*ley(f.L4,rd(g*A))*invc(ha)*invc(rd(B-A))+(y0-g*A)*ley(f.L4,rd(g*B))*invc(hb)*invc(rd(B-A)))
 p9=f.shrink(rd(k*gl(c)*ley(f.L4,t)-2*gl(t)*ley(f.L4,c)))
 mat=[[f.coeff(f.red(p9*f.u**i),1,j) for j in range(3)] for i in range(3)];r27=f.red(det(*mat))
 z=f.red(r27*f.sign_t(r27));co=z.to_dict();assert all(i==j==a==b==0 for i,j,g,a,b in co)
 a=QP([co.get((0,0,j,0,0),0) for j in range(z.degrees()[2]+1)]);content,rs0=a.factor();assert len(rs0)==1 and rs0[0][1]==1 and a==content*rs0[0][0] and (p9.degrees()[2],r27.degrees()[2],rs0[0][0].degree())==(9,27,54)
 h=rs0[0][0];seq=[h.numer(),h.numer().derivative()]
 while True:
  rem=-(QP(seq[-2])%QP(seq[-1]))
  if rem.is_zero():break
  w=rem.numer();seq.append(w//w.content())
 var=lambda a:sum(l!=r for l,r in zip(a,a[1:]));sg=lambda x:1 if x>0 else -1
 counts=[var([sg(e.leading_coefficient())*((-1)**e.degree() if b<0 else 1) if b else sg(e[0]) for e in seq if b or e[0]]) for b in (-1,0,1)]
 assert len(seq)==55 and counts==[46,46,8] and h[0]!=0
 dy=rd(J*f.Az(D,4,y)+(y-s)*l*rs);C=originals()[2];raw=rd(q.resultant(dy,5));lr=f.div6(f.div6(raw,rd(D*D)),C);assert rd(lr*D*D*C)==raw and dy.degrees()[2:]==(4,0,3,3) and lr.degrees()[2:]==(12,0,3,0)
 print('original terminal degrees 9,27, rational irreducible 54; Sturm',counts,'38 positive, no negative; paid fourth cubic (gamma,s) grades 12,3',flush=True)
 return p9,h,r27,lr,dy,D,q,J
class Number:
 def __init__(self):
  p9,h,r27,*_=sources();self.H=P(h);self.g=P([0,1]);mul=self.mul
  dd=r27.to_dict()
  ef=lambda j:P([dd.get((j,0,i,0,0),0) for i in range(r27.degrees()[2]+1)])
  a,b=ef(0),ef(1);self.V=mul(-a,self.inv(b));assert mul(self.V,self.V)*2==1;dd=p9.to_dict();su=[]
  for j in range(3):
   q=[P([dd.get((i,j,k,0,0),0) for k in range(10)]) for i in range(2)];su.append((q[0]+mul(q[1],self.V))%self.H)
  c,b,a=su;X=mul(b,b)-mul(a,c)+4*mul(a,b)-mul(a,a);Y=mul(b,c)+4*mul(a,c)+2*mul(a,a);self.U=mul(-Y,self.inv(X));assert mul(mul(self.U,self.U),self.U)-4*mul(self.U,self.U)-self.U+2==0 and mul(a,mul(self.U,self.U))+mul(b,self.U)+c==0
  uu=mul(self.U,self.U);self.bs={(i,j):mul(x,y) for i,x in enumerate((P([1]),self.V)) for j,y in enumerate((P([1]),self.U,uu))};print('original full residue field degree',self.H.degree(),'unique orientation and suffix in Q(gamma)',[z.degree() for z in (self.V,self.U)],flush=True)
 def inv(self,z):
  g,a,b=z.xgcd(self.H);assert g==1;return a%self.H
 def mul(self,a,b):return (a*b)%self.H
 def map(self,F):
  n=F.degrees()[4];m=F.degrees()[2];D={}
  for ex,a in F.to_dict().items():
   i,j,k,z,s=ex[:5];assert not z and (len(ex)==5 or ex[5]==0);D.setdefault((i,j,s),{})[k]=a
  b=[P([]) for _ in range(n+1)]
  for (i,j,s),p in D.items():b[s]+=self.mul(self.bs[i,j],P([p.get(k,0) for k in range(1+max(p))])%self.H)
  return b
 def pmul(self,a,b):
  r=[P([]) for _ in range(len(a)+len(b)-1)]
  for i,u in enumerate(a):
   for j,v in enumerate(b):r[i+j]+=self.mul(u,v)
  return r
 def div(self,A,B):
  # Normalize divisor once. Keep actual quotient and ensure original multiplyback separately.
  inv=self.inv(B[-1]);M=[self.mul(b,inv) for b in B];W=A[:];n=len(W)-len(B)+1;Q=[P([]) for _ in range(n)]
  for i in range(n-1,-1,-1):
   q=W[i+len(M)-1];Q[i]=self.mul(q,inv)
   if not q.is_zero():
    for j,b in enumerate(M):W[i+j]-=self.mul(q,b)
  return Q,W[:len(M)-1]
def divtrace(N,PP):
 _,_,_,L,_,D,_,_=sources();ds=N.map(D);le=N.map(L);assert len(ds)==3 and len(le)==4 and not ds[-1].is_zero() and not le[-1].is_zero()
 for i,F in enumerate(PP):
  a=N.map(F);b=N.pmul(ds,ds);q,re=N.div(a,b);assert all(z.is_zero() for z in re) and N.pmul(b,q)==a
  qq,r=N.div(q,le);assert all(z.is_zero() for z in r) and N.pmul(le,qq)==q and not qq[-1].is_zero()
  print('original clock in degree-54 field',i,'degrees',len(a)-1,len(q)-1,len(qq)-1,'two exact nonconstant divisions multiplied back; cofactor SHA256',sha256(str(qq).encode()).hexdigest(),flush=True)

def gtest(p,v,u,planes,cut,p9,edges):
 R=[uni(cut.resultant(a,1),p) for a in planes];G=R[0].gcd(R[1]);h=p9**3;assert p9.degree()==9 and G==h*pow(int(h.leading_coefficient()),-1,p) and [w.degree() for w in R]==[912,1344];v=[divmod(w,G) for w in R];assert all(a.is_zero() for q,a in v);keep('p'+str(p)+'heights',p,v[0][0],v[1][0]);print('full fixed heights',p,912,1344,'joint degree 27 = 3 x 9; leading residues',*[int(z.leading_coefficient()) for z in R],flush=True)

 for j,edge in enumerate(edges):
  assert edge.degrees()==(4,2)
  a,b=[uni(edge.resultant(w,1),p) for w in planes];assert (a.degree(),b.degree())==(444,624) and a.gcd(b)==1
  keep('p'+str(p)+'edge'+str(j),p,a,b)
 print('three true fifth-vs-head collisions excluded at full primary grade 444 and companion grade 624',p,flush=True)

def interp(xs,ys,p):
 Z=NP([0,1],p);a=NP([],p);b=NP([1],p)
 for i,q in zip(xs,ys):a+=b*((q-int(a(i)))*pow(int(b(i)),-1,p)%p);b*=Z-i
 return a
def cardinal(p,nodes,amps,co,T,direct=False):
 Z=NP([0,1],p);o=NP([1],p);iv=lambda a:pow(int(a)%p,-1,p);N=reduce(lambda a,b:a*b,[Z-e for e in nodes],o);ans=[]
 def W(D):return sum((int(w)*iv(j-i)*Z**i for j,w in enumerate(D.coeffs()) for i in range(j)),NP([],p))
 for e,h in zip(nodes[:4],amps):
  rs=[]
  for i in range(3):
   F=N*Z**i
   if not direct:mass=int(W(F)(e))
   else:
    q,re=divmod(F,Z-e);assert re.is_zero();mass=sum(int(a)*iv(i+1) for i,a in enumerate(q.coeffs()))%p
   rs.append(h*mass%p)
  rs.append(-int(T(e))%p);ans.append(rs)
 return ans

def cells(planes,vec,trials,direct=False):
 p9,h,_,L,dy,D,q,J=sources()
 for p,v,u,g in LPL:
  X=NP([0,1],p);H=NP([int(a)%p for a in h.numer().coeffs()],p);assert H.degree()==54 and H.gcd(H.derivative())==1 and int(H(g))==0
  vs=sorted(int(a) for a,e in (2*X**2-1).roots());us=sorted(int(a) for a,e in (X**3-4*X**2-X+2).roots());assert len(vs)==2 and len(us)==3;got=0;fn=lambda F,s=None:fv(F,p,v,u,g,s);C=fn(L);d=fn(D);assert d.degree()==2 and C.degree()==3 and d.gcd(C)==1
  for i,v1 in enumerate(vs):
   for j,u1 in enumerate(us):
    a,b=planes(p,v1,u1,g);assert (a.degree(),b.degree())==(41,68);matched=(v,u)==(v1,u1);gamma_test=int(fv(p9,p,v1,u1,g)[0]);assert (gamma_test==0)==matched;got+=int(matched)
    if matched:
     for div in (d*d,C):
      a,ar=divmod(a,div);b,br=divmod(b,div);assert ar.is_zero() and br.is_zero()
    keep('p'+str(p)+'clock'+str(i)+str(j),p,a,b)
  assert got==1;sx=sorted(int(k) for k,e in C.roots() if e==1);assert len(sx)==3
  print('H54 original degree-preserving place',p,'v,u,gamma',v,u,g,'all six components fourth degrees 41,68; matched cubic fourths',sx,flush=True)
  iv=lambda a:pow(int(a)%p,-1,p);A,B=(2+2*v)%p,(3+4*v)%p;ha=(A-1)*iv(2)%p;m=(1+6*v)*iv(2)%p;hb=(B-1-m)*iv(2)%p
  for jj,s in enumerate(sx):
   Qy=fn(q,s);DY=fn(dy,s);jy=fn(J,s);assert Qy.degree()==2 and Qy.gcd(jy)==1 and Qy.gcd(DY).degree()==1;ym=root(Qy.gcd(DY),p);ys=sorted(int(k) for k,e in Qy.roots() if e==1);assert len(ys)==2
   for ll,y in enumerate(ys):
    W=vec(p,v,u,g,s,y);fs=[det(*rows) for rows in combinations(W,3)];gg=reduce(lambda a,b:a.gcd(b),fs);matched=y==ym
    assert fs[0].degree()==3 and gg.degree()==int(matched)
    if matched:
     z=root(gg,p);M=[[int(a(z)) for a in row] for row in W];V,dim=Mat(M,p).nullspace();assert dim==1;co=[int(V[i,0]) for i in range(3)];assert co[1]==1;W0=W
     more=[divmod(f,gg) for f in fs];assert all(r.is_zero() for _,r in more);fs=[q0 for q0,_ in more];H5,jc,d0,hs=trials(p,v,u,g,s,y);amps=(ha,hb,hs,H5*iv(jc)%p);nodes=tuple(g*e%p for e in (A,B,s,y))+((1-(1+u)*g)%p,(1-g)%p);assert len(set(nodes))==6 and all(amps) and d0!=0;sig=NP([iv(70),-2*iv(7),9*iv(7),-2,1],p);chi=NP([-iv(20),3*iv(5),-3*iv(2),1],p);S=(co[0]*X-co[1])*sig+co[2]*chi;T=interp(nodes[:3],[int(S(e))*iv(h)%p for e,h in zip(nodes,amps)],p);assert all((int(S(e))-int(T(e))*h)%p==0 for e,h in zip(nodes,amps));R=cardinal(p,nodes,amps,co,T,direct);matkeep('p'+str(p)+'matrix'+str(jj),p,M,co,R)
     print('actual fourth and matched fifth',p,s,y,'unique reduced ratio',z,'shape direction',co,'rank-four cardinal determinant',int(Mat(R,p).det()),flush=True)
    a,b,mm=combine(fs,p);keep('p'+str(p)+'fifth'+str(jj)+str(ll),p,a,b)
def canonical():
 p9,h,r27,L,dy,D,q,J=sources();N=Number();cs=physical();divtrace(N,cs)
 ed=[f.shrink(f.Az(q,5,z)) for z in (*f.geometry('arithmetic')[1][:2],f.ss)];assert all(z.degrees()[2:]==(4,0,2) for z in ed)
 for p,v,u in GPL:
  gtest(p,v,u,[spec(z,p,v,u,True) for z in cs],spec(f.shrink(L),p,v,u,True),uni(spec(p9,p,v,u,True),p),[spec(z,p,v,u,True) for z in ed])
 def trials(p,v,u,g,s,y):
  _,(_,_,H,D,J,h)=ratioforms();return tuple(int(fv(z,p,v,u,g,s,y)[0]) for z in (h,J,D,H))
 cells(lambda p,v,u,g:[fv(z,p,v,u,g) for z in cs],zrows,trials)
