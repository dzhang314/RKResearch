from pathlib import Path
from math import factorial
import flint,importlib.util
SIB=Path(__file__).resolve().parent.parent
path=SIB/'erk12-late-surplus-two-three-z3-row-rank'/'check.py'
spec=importlib.util.spec_from_file_location('original_erk12_pole_inlet',path);source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)
D5=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1

def last(p,C,R,X,t,z,r,x,xi0):
 one=C.one();zero=C.zero()
 if t*r*(r-1)*(r-2)*(r-z)*x*(x-1)*(x-2)*(x-z)*(x-r)==0:return 'B.collision'
 Pz=3*z*z-15*z+20;l0=D5(2*t);lm=(8*D5(z*t)/(z*z*Pz)-l0)/(z-2)
 if lm==0:return 'B.lam'
 xi=t*(2-l0/lm);F=X*D5(X);Fxi=F(xi)
 if Fxi==0:return 'B.pole'
 if xi!=xi0:return 'no xi'
 wd=3*(l0+(X-2)*lm);wn=-2*X*D5(t*X)
 if wd(r)*wd(x)==0:return 'B.wd'
 Kr=X*(X-2)*(X-z);Er=(X-1)*Kr;E=(X-r)*Er;J=lambda q:R([zero]+[v*pow(i+1,-1,p) for i,v in enumerate(q.coeffs())])
 Br=J(Er);S5=-(X*(z-2)**2+z*z-7*z+12)*Pz.inverse();D=S5+(3+z+r)*C(5).inverse();Bs=J(X*Er)+(5*S5+3+z)*Br
 M=wn-5*Br*wd;mr,mx=M(r)/wd(r),M(x)/wd(x)
 if mr*E(x)*D(r)*D(x)==0:return 'B.fit'
 cs=Kr(r)**2/(2*mr);v=r+r*(r-1)*(2*z+1-3*r-5*cs);tau=v*(r-2)*(r-z)/mr
 ps=-Kr*Kr.derivative()-5*cs*Er;de=(ps(x)-tau*(mx-5*E(x)))/E(x);phi=cs-(X-r)*tau-de*D
 u,rem=divmod(phi*M-(Kr*Kr*C(2).inverse()+de*Bs)*wd,Kr*(X-r)*(X-x))
 if rem:return 'A0' # known distinct old normalized clocks; exact homogeneous charge must divide
 if u.degree()!=2:return 'B.ylead'
 G=X*(X-2*t)*(X-z*t)*(X-r*t)*(X-x*t)
 P0a,ra=divmod(F*(xi*G(xi))-Fxi*X*G,X-xi)
 P1a,rb=divmod(-t*F*G(xi)+Fxi*t*G,X-xi);assert not ra and not rb
 m0=lambda P,j:sum((a*(factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,p)%p) for i,a in enumerate(P.coeffs())),zero)
 aa=[R([m0(P0a,j),m0(P1a,j)])*C(sc).inverse() for j,sc in zip(range(2,6),[1,3,8,20])]
 bb=[R([m0(X*G,j),-t*m0(G,j)])*C(sc).inverse() for j,sc in zip(range(2,6),[1,3,8,20])]
 W=lambda i,j:aa[i]*bb[j]-aa[j]*bb[i]
 A,B,H=W(2,3),-W(1,3),W(1,2);D,E,Ff=W(1,2)+W(0,3),-W(0,2),W(0,1)
 dd=A*(D*Ff-E*E)-B*(B*Ff-E*H)+H*(B*E-D*H)
 gy=u.gcd(dd)
 if gy.degree()==0:return 'Y0'
 return 'B.ygcd'+str(gy.degree())

def fibre(p,h,Sn,N,data,sa=5,sb=6):
 irr=flint.fmpz_mod_poly_ctx(p)([int(v) for v in h.coeffs()]);assert irr.is_irreducible()
 C=flint.fq_default_ctx(modulus=irr,fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(C);X=R.gen();t=C.gen();zero=C.zero();one=C.one();xi=C(sa)/C(sb)
 assert C.degree()==h.degree() and R([C(int(v)) for v in h.coeffs()])(t)==0
 def spec(A,i,vs):
  if i==0 and set(vs)=={2} and vs[2]==t:
   nz=max(k[0] for k in A);nt=max(k[2] for k in A);rows=[[0]*(nt+1) for j in range(nz+1)]
   for k,v in A.items():
    assert k[1]==0 and k[3]==0
    rows[k[0]][k[2]]=int(v)%p
   return R([C(row) for row in rows])
  ma=[max(k[j] for k in A) for j in range(4)];dv={j:[one] for j in vs}
  for j in vs:
   for l in range(ma[j]):dv[j].append(dv[j][-1]*vs[j])
  dd=[zero]*(ma[i]+1)
  for k,v in A.items():
   s=C(int(v)%p)
   for j in vs:
    if k[j]:s*=dv[j][k[j]]
   dd[k[i]]+=s
  return R(dd)
 s=spec(Sn,0,{2:t});n=spec(N,0,{2:t})
 if s.degree()!=4:return 'B.zlead'
 g=s.gcd(n)
 if g.degree()==0:return 'no z'
 if g.degree()!=1:return 'B.zgcd'+str(g.degree())
 z=-g[0]/g[1];Pz=3*z*z-15*z+20
 if t*z*(z-1)*(z-2)*Pz==0:return 'B.collision'
 fr=spec(data['fr'],1,{0:z,2:t});rr=spec(data['R3'],1,{0:z,2:t});g=fr.gcd(rr)
 if fr.degree()<4 and rr.degree()<18 or g.degree()!=1:
  mm=spec(data['M'],1,{0:z});g=g.gcd(mm)
  if fr.degree()<4 and rr.degree()<18 and mm.degree()<85:return 'B.rlead'
 if g.degree()==0:return 'no r'
 if g.degree()!=1:return 'B.rgcd'+str(g.degree())
 r=-g[0]/g[1];a=spec(data['A'],3,{0:z,1:r,2:t});b=spec(data['Zq'],3,{0:z,1:r,2:t})
 if a.degree()<2 and b.degree()<3:return 'B.xlead'
 g=a.gcd(b)
 if g.degree()==0:return 'no x'
 if g.degree()!=1:return 'B.xgcd'+str(g.degree())
 x=-g[0]/g[1]
 ans=last(p,C,R,X,t,z,r,x,xi)
 if ans.startswith('B.') and spec(data['M'],1,{0:z})(r)!=0:return 'no M'
 return ans

def ctx(p):return flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex')
def classify(p,xi,inp,M_0,verbose=False):
 C=ctx(p);z,_,t,_=C.gens();S=(z*z*(3*z*z-15*z+20)*(z*t-xi)*D5(2*t)-8*(2*t-xi)*D5(z*t))//(z-2);Sn=S.to_dict();out=[]
 if S.degrees()[0]!=4:return False,'Sleader'
 for nz,q in inp:
  qd=q.to_dict();qq=C.from_dict({k:int(v)%p for k,v in qd.items()})
  if qq.degrees()[0]!=nz:return False,'nleader'
  G=S.resultant(qq,'z'); res=G.to_dict();low,high={3:(3,28),26:(2,178),81:(25,643)}[nz]
  if not res or max(k[2] for k in res)!=high or min(k[2] for k in res)!=low:return False,'t endpoints '+str(nz)
  assert all(k[0]==k[1]==k[3]==0 for k in res)
  U=flint.nmod_poly([res.get((0,0,j,0),0) for j in range(low,high+1)],p)
  lead,fs=U.factor(); prod=flint.nmod_poly([lead],p)
  for h,k in fs:prod*=h**k
  assert prod==U and sum(h.degree()*m for h,m in fs)==high-low
  ext=[]
  for h,m in sorted(fs,key=lambda v:v[0].degree()):
   a=fibre(p,h,Sn,qd,M_0,xi,1)
   ext.append((h.degree(),int(m),a))
   if a.startswith('B.'):return False,(nz,ext)
  out.append((nz,ext))
 return True,out

def exact_projection():
 dat=source.original_polynomials()
 C=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,E,t,_=C.gens()
 raw=C.from_dict(dat['fr']).resultant(C.from_dict(dat['R3']),'r');raw=raw//raw.content()
 N=raw//(z**29*(z-2)**17);assert N*z**29*(z-2)**17==raw
 cf,fs=N.factor();prod=C.constant(int(cf))
 for g,k in fs:prod*=g**k
 assert prod==N
 pure=[g for g,k in fs if g.degrees()[2]==0];assert len(pure)==3 and all(g in pure for g in [z-3,3*z-5,9*z*z-46*z+60])
 qs=sorted([(g.degrees()[0],g) for g,k in fs if g.degrees()[2]],key=lambda a:a[0])
 assert [(n,q.degrees()[2]) for n,q in qs]==[(3,5),(26,10),(81,85)]
 ss=z*z*(3*z*z-15*z+20)*(z*t-E)*D5(2*t)-8*(2*t-E)*D5(z*t)
 S=ss//(z-2);assert (z-2)*S==ss and S.degrees()==(4,1,6,0)
 for nz,q in qs:
  low,high={3:(3,28),26:(2,178),81:(25,643)}[nz];mn=10**6;mx=-1
  for j in range(nz+1):
   sj=S.subs({'r':j});assert sj.degrees()[0]==4
   dd=sj.resultant(q,'z').to_dict()
   assert all(k[0]==k[1]==k[3]==0 for k in dd)
   if dd:
    ks=[k[2] for k in dd];mn=min(mn,min(ks));mx=max(mx,max(ks))
  assert (mn,mx)==(low,high)
  print('component '+str(nz)+': '+str(nz+1)+' exact polynomial specializations prove uniform t exponents '+str(low)+'..'+str(high),flush=True)
 return dat,qs
def main():
 dat,qs=exact_projection()
 for p in [101,103,107]:
  accepted=[];factors=0
  for xi in range(p):
   ok,out=classify(p,xi,qs,dat)
   if not ok:continue
   accepted.append(xi)
   assert all(sum(j*m for j,m,reason in ls)=={3:25,26:176,81:618}[n] for n,ls in out)
   factors+=sum(len(ls) for n,ls in out)
   if p==101 and xi==85:
    assert [[j for j,m,v in ls] for n,ls in out]==[[1,3,3,3,15],[1,4,6,10,18,24,31,82],[1,2,2,20,82,82,429]]
  if p==101:assert 85 in accepted
  if p==103:assert 1 in accepted
  print('prime '+str(p)+': '+str(len(accepted))+' complete pole classes, '+str(factors)+' irreducible scale fibres; excluded '+','.join(map(str,accepted)),flush=True)
 print('the terminal pole and the sole nonfixed pole of the d=1/4, eta=7/8 backward family are impossible for every real inlet')
if __name__=='__main__':main()
