from hashlib import sha256
from pathlib import Path
base=Path(__file__).resolve().parent.parent
folder=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'
source=folder/'replay.py'
assert sha256((folder/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'

from contextlib import redirect_stdout
from io import StringIO
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

fname=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-same-specials-exit'/'replay.py'
assert sha256(fname.read_bytes()).hexdigest()=='ffed87b4da536072cbc6eb654c0bdca9e7b7ffb997b7e10d3383acc75419f88d'
assert sha256((fname.parent/'SHA256SUMS').read_bytes()).hexdigest()=='77422564ef069f18b6d7b98a1703ac66cb19c727d02c3694b61a5997b0532a53'
data={}
block='from itertools import permutations\nfrom functools import reduce\n'+fname.read_text().split('def f(x):',1)[1].split('def main(',1)[0]
block=block.replace('return x*x*(2-x)','def f(x):return x*x*(2-x)',1)
exec(compile(block,str(fname),'exec'),data)
fit,inv,solve,det,W,f,wh=[data[n]for n in ('old','inverse','solveMat','det','W','f','wh')]
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
H0=lambda X,t:2+(3-40*t)*X-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*X**2-528*t**5*X**3

def run(p,ts,rs,extdegree=24):
 F=fq_default_ctx(p,extdegree,var='u');Z=fq_default_poly_ctx(F);X=Z.gen()
 data.update(F=F,Z=Z,X=X,zero=Z(0))
 t,r=F(ts),F(rs);A,B=D5(2*t),D5(t)
 assert A!=0 and B!=0 and A!=2*B and t!=0 and r!=0 and r!=2
 kap=H0(r,t)/(3*A*f(r));H=H0(X,t)-3*A*kap*f(X)
 Q,rem=divmod(H,X-r);assert rem==0 and Q.degree()==2
 a=4*Q[2]/A;Q=Q.monic()
 j,e=Q[0],-Q[1];gamma=20-8*e+3*j;xi=(e-2)/j
 d=-3+12*kap
 D=-3*X+(16*B-5*A)/A+12*kap*(X-1)
 assert a!=0 and Q(2)!=0 and Q(1)!=0 and j!=0
 zz=-(D(F(2))+a*gamma*(xi*r-1)/4)/(a*r*(1-2*xi))
 l=d-a*zz
 assert l!=0
 pi=a*r*(gamma/4-2*zz)/l
 T=X*X-(2+xi*pi)*X+pi
 assert T.gcd(X*(X-1)*(X-2)*Q*D).degree()==0
 P=-4*D5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 N,re=divmod(12*P+X**3*(3*X*X-15*X+20),X-2)
 assert re==0 and N-f(X)*D==(X-1)*Q*a*(X-r)
 Hroots=Q.roots();Tr=T.roots()
 assert len(Hroots)==len(Tr)==2 and all(n==1 for x,n in Hroots+Tr)
 nodes0=[x for x,_ in Hroots]
 y,z=[x for x,_ in Tr]
 vy,vz=N(y)/D(y),N(z)/D(z)
 wy,wz=P(y)-m(y)*vy,P(z)-m(z)*vz
 assert vy-f(y)!=0 and vz-f(z)!=0 and wy==W(y,vy) and wz==W(z,vz)
 assert ((X-1)*X*Q)(y)==(vy-f(y))*(zz*(y-2)+gamma/4)
 assert ((X-1)*X*Q)(z)==(vz-f(z))*(zz*(z-2)+gamma/4)
 outs=[]
 def interp(xs,ys):
  o=Z(0)
  for a,b in zip(xs,ys):
   q=Z(b)
   for c in xs:
    if a!=c:q=q*(X-c)/(a-c)
   o+=q
  return o
 for S,L in (nodes0,nodes0[::-1]):
  R0=interp([F(1),F(2),S,L],[F(1),F(-4),f(S),f(L)])
  R1=interp([F(1),F(2),S,L],[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])
  R2=interp([F(1),F(2),S,L],[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])
  def qr(x,h,w):return [h*R1(x)-3*x*w/2,h*R2(x)+(x-2)*w]
  pars=solve([qr(y,vy,wy),qr(z,vz,wz)],[vy*vy-vy*R0(y),vz*vz-vz*R0(z)])
  assert pars is not None
  k,u=pars;assert k!=-4
  Rr=R0+k*R1+u*R2;qq=-3*k*X/2+u*(X-2)
  v10=4*B*qq(F(1))/(3*A);w10=P(F(1))-m(F(1))*v10;x10=F(1)
  assert v10!=1
  K0,K1,AA,BB,EE,FF=fit(S,L)
  ell=[(AA[i](z)+BB[i](z)*vz)/(K0(z)+K1(z)*vz)for i in range(3)]
  assert ell[0]+ell[1]==A/(8*B)
  assert all(AA[i](y)+BB[i](y)*vy==ell[i]*(K0(y)+K1(y)*vy)for i in range(3))
  def db(x,h):return 5*(x-2)*(h-f(x))/4
  def ext(Don):
   rows=[]
   for i in range(3):
    E=lambda x,h,w:EE[i](x)+FF[i](x)*h+(w-W(x,h)if i==2 else F(0))
    rows.append([BB[i]-ell[i]*K1+ell[i]*(X-2)**2*D/12,*[Z(E(*a))for a in Don],
                 AA[i]-ell[i]*K0-ell[i]*(X-2)**2*N/12])
   rows.append([(X-2)*D,*[Z(12*db(x,h))for x,h,w in Don],-(X-2)*N])
   return rows
  orig=[(y,vy,wy),(z,vz,wz)]
  for order in (False,True):
   ds=orig[::-1]if order else orig
   mat=ext(ds)
   vchosen=[row[-1](x10)+row[0](x10)*v10 for row in mat]
   for ii in range(3):
    MM=[[a(x10)for a in mat[row][1:-1]]for row in (ii,3)]
    if inv(MM)is not None:break
   else:raise AssertionError('old moment rank')
   t10=solve(MM,[-vchosen[row]for row in (ii,3)])
   assert t10 is not None and all(sum(a(x10)*b for a,b in zip(row[1:-1],t10))+v==0 for row,v in zip(mat,vchosen))
   assert v10*v10-v10*Rr(x10)-qq(x10)*w10==0
   assert not (w10==0 and v10==1)
   if True:
    Don=ds+[(x10,v10,w10)]
    mat11=ext(Don);norm=[]
    for row in mat11:
     h,er0=divmod(row[0],X-2);c,er1=divmod(row[-1],X-2);assert er0==er1==0
     norm.append([h,*row[1:-1],c])
    In=det([r[:-1]for r in norm]);Vn=det([[-r[-1],*r[1:-1]]for r in norm])
    assert In.degree()==2 and Vn.degree()==5
    I,er0=divmod(In,X-1);Vn,er1=divmod(Vn,X-1);assert er0==er1==0
    assert I.degree()==1 and Vn.degree()==4 and I.gcd(Vn).degree()==0
    oldf=Q*T
    q11,re=divmod(Vn*Vn-I*Vn*Rr-qq*I*(P*I-m*Vn),oldf)
    assert re==0 and q11.degree()==4 and all(I(x)!=0 for x in (S,L,y,z))
    rr=q11.roots()
    assert len(rr)==4 and all(n==1 and x not in (F(1),F(2),S,L,y,z)for x,n in rr) and q11.gcd(I).degree()==0
    basev=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f(S),wh(S)),(L,f(L),wh(L))]
    bb,gg=data['bb'],data['gg']
    MI=inv(list(map(list,zip(*[bb(x,h)for x,h,w in basev]))));assert MI is not None
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    phi=lambda x:132*(t*x)**7/7-330*(t*x)**6/6+300*(t*x)**5/5-120*(t*x)**4/4+20*(t*x)**3/3-(t*x)**2/2
    for x11,e11 in rr:
     v11t=solve([[a(x11)for a in r[:-1]]for r in norm],[-r[-1](x11)for r in norm])
     assert v11t is not None and v11t[0]==Vn(x11)/I(x11)
     v11=v11t[0];t11=[(x11-2)*a for a in v11t[1:]];w11=P(x11)-m(x11)*v11
     assert w11==W(x11,v11)+sum(c*db(x,h)for c,(x,h,w) in zip(t11,Don))
     assert v11*v11-v11*Rr(x11)-qq(x11)*w11==0
     Ds=Don+[(x11,v11,w11)]
     Nods=basev+Ds;taus=[[],[],[],[],[],[],[],t10,t11]
     mat12=ext(Ds)
     gv=inv([[h*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)]for x,h,w in Nods])
     assert gv is not None
     for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
      fit0=[sum(Tk(*a)*MI[j][h]for j,a in enumerate(basev))for h in range(5)]
      ig=lambda x,h:dot(fit0,gg(x,h))
      st=lambda x:x**7/7 if i==0 else x*0
      Dt=[Tk(*a)-dot(fit0,bb(*a[:2]))for a in Ds]
      vals=[ig(x,h)+dot(Dt,ts)-st(x)for (x,h,w),ts in zip(Nods,taus)]
      cf=[dot(z0,vals)for z0 in gv]
      pp,qq0,kk=Z(cf[:5]),Z(cf[5:8]),cf[8]
      mat12.append([ig(X,F(1))-ig(X,F(0))-pp+m*qq0,*[Z(d0)for d0 in Dt],ig(X,F(0))-st(X)-P*qq0-kk*phi(X)])
     cut=(X-1)**2*(X-2)**2*oldf*(X-x11)
     b12,e0=divmod(det([a for i,a in enumerate(mat12)if i!=4]),cut)
     assert e0==0 and b12.degree()==2
     os=(S,L,y,z,x11)
     assert all(inv([[a(x)for a in r[:-1]]for r in mat12[:5]]) is not None for x in os)
     gm=b12
     for extra in mat12[4:]:
      sr=mat12[:4]+[extra]
      ii=det([v[:-1]for v in sr]);hh=det([[-v[-1],*v[1:-1]]for v in sr])
      fs,err=divmod(hh*hh-hh*ii*Rr-qq*ii*(P*ii-m*hh),cut)
      assert err==0
      gm=gm.gcd(fs)
     assert gm.degree()==0,(str(x10),str(x11),str(gm))
     outs.append((str(x10),str(x11),str(b12.monic())))
 return outs



from sympy import CRootOf,symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring
from flint import fmpz_poly

assert sha256(source.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
src=source.read_text().split('guard.update(D_at_late=',1)[0]
g={'__file__':str(source)}
with redirect_stdout(StringIO()):
 exec(compile(src,str(source),'exec'),g)

one=g['RF'](1);A,B=g['A'],g['B']
l=g['d']-g['a']*g['zeta']
Dg1,Cp1=g['Dg'](one),g['Cp'](one)
res=Dg1.n.resultant(Cp1.n,'r')
fd=res.to_dict()
assert all(j==0 for i,j in fd)
fv=fmpz_poly([fd.get((i,0),0)for i in range(res.degrees()[0]+1)])
assert fv.degree()==129
Q4=fmpz_poly([1,-24,180,-528,528])
Zt=fmpz_poly([0,1])
Aone=fmpz_poly([-1,4])
Arest=fmpz_poly([1,-36,336,-1056,1056])
clrest=fmpz_poly([1,-36,360,-1320,1584])
R2bad=fmpz_poly([13,-200,480,2400,-10560,10560])
Adiff=fmpz_poly([1,0,-240,1800,-4620,3960])
ss=symbols('t')
ledger={}
for h,mult in fv.factor()[1]:
 if h==Zt:
  assert mult==2
  continue
 if h==Q4:
  assert mult==12
  continue
 if h.degree()==1:
  K=QQ;at=QQ(-int(h[0]),int(h[1]))
 else:
  aa=CRootOf(sum(int(a)*ss**i for i,a in enumerate(h.coeffs())),0)
  K=QQ.algebraic_field(aa);at=K.from_sympy(aa)
 V,rr=ring('r',K)
 def read(z):
  return sum((int(c)*at**int(i)*rr**int(j)for (i,j),c in z.to_dict().items()),V.zero)
 G=read(Dg1.n).gcd(read(Cp1.n)).monic()
 if h==R2bad:
  assert mult==1 and G==rr-2
  ledger['r=2']=1
 elif h==Aone or h==Arest:
  assert mult==2 and read(A.n)==0 and G.degree()==2
  ledger['A=0']=ledger.get('A=0',0)+1
 elif h==Adiff:
  T1=g['T'](one)
  assert mult==2 and G.degree()==2 and read(T1.n)%G==0 and G.gcd(read(T1.d)).degree()==0
  ledger['old late at 1']=1
 elif h==clrest:
  Q2=g['Q'](g['RF'](2))
  assert mult==4 and G.degree()==2 and read(Q2.n)%G==0 and G.gcd(read(Q2.d)).degree()==0
  ledger['Q(2)=0']=1
 elif h.degree()==13:
  assert mult==1 and G.degree()==1 and read(l.n)%G==0 and G.gcd(read(l.d)).degree()==0
  ledger['l=0']=1
 else:
  assert h.degree()==25 and mult==1 and G.degree()==1
  root=-G.get((0,),K.zero)
  H25=h
  ledger['regular']=1
assert ledger=={'r=2':1,'A=0':2,'old late at 1':1,'Q(2)=0':1,'l=0':1,'regular':1}
print('actual tenth at normalized 1: all exceptional factor roots fail true guards; one degree-25 field and unique leftover root')

p,t,r=31,12,5
C=fmpz_mod_poly_ctx(p);H25p=C(H25.coeffs())
assert H25p.degree()==25 and H25p(t)==0 and H25p.derivative()(t)!=0
v=0
for a in root.to_list():
 v=(v*t+int(a.numerator)*pow(int(a.denominator)%p,-1,p))%p
assert v==r
ans=run(p,t,r)
assert len(ans)==16
print('simple place (31,12,5): original tenth clock-1 head and taps are units where needed; all 16 actual twelfth common gcds constant')
print('tenth at normalized 1 excluded in the silent distinct/distinct r not 2 chart only')
