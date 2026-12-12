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
 assert A==2*B and A!=0 and t!=0 and r!=0 and r!=2
 kap=H0(r,t)/(3*A*f(r));H=H0(X,t)-3*A*kap*f(X)
 Q,rem=divmod(H,X-r);assert rem==0 and Q.degree()==2;Q=Q.monic()
 j,e=Q[0],-Q[1];gamma=20-8*e+3*j;xi=(e-2)/j
 d=-3+12*kap
 assert d!=0 and gamma!=0 and xi!=1 and Q(2)!=0 and Q(1)!=0
 y,z=F(1),1/(1-xi)
 assert z not in (F(0),F(1),F(2)) and Q(z)!=0
 P=-4*D5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 D=d*(X-1)
 N,re=divmod(12*P+X**3*(3*X*X-15*X+20),X-2)
 assert re==0 and N(y)==D(y)==0 and D(z)!=0
 vz=N(z)/D(z);wz=P(z)-m(z)*vz
 assert vz-f(z)==4*z*Q(z)/gamma and (vz-f(z))!=0 and wz==W(z,vz)
 vvirt=F(2);wvirt=F(2)/3
 assert W(y,vvirt)==wvirt and P(y)-m(y)*vvirt==wvirt
 Hroots=Q.roots();assert len(Hroots)==2 and all(n==1 for _,n in Hroots)
 nodes0=[x for x,_ in Hroots]
 outs=[]
 def interp(xs,ys):
  o=Z(0)
  for a,b in zip(xs,ys):
   q=Z(b)
   for c in xs:
    if a!=c:q=q*(X-c)/(a-c)
   o+=q
  return o
 qtail=X-z
 for S,L in (nodes0,nodes0[::-1]):
  R0=interp([y,F(2),S,L],[F(1),F(-4),f(S),f(L)])
  R1=interp([y,F(2),S,L],[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])
  R2=interp([y,F(2),S,L],[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])
  K0,K1,AA,BB,EE,FF=fit(S,L)
  ell=[(AA[i](z)+BB[i](z)*vz)/(K0(z)+K1(z)*vz)for i in range(3)]
  assert ell[0]+ell[1]==F(1)/4
  assert all(AA[i](y)+BB[i](y)*vvirt==ell[i]*(K0(y)+K1(y)*vvirt)for i in range(3))
  def db(x,h):return 5*(x-2)*(h-f(x))/4
  def ext(Don):
   rows=[]
   for i in range(3):
    E=lambda x,h,w:EE[i](x)+FF[i](x)*h+(w-W(x,h)if i==2 else F(0))
    rows.append([BB[i]-ell[i]*K1+ell[i]*(X-2)**2*D/12,*[Z(E(*a))for a in Don],
                 AA[i]-ell[i]*K0-ell[i]*(X-2)**2*N/12])
   rows.append([(X-2)*D,*[Z(12*db(x,h))for x,h,w in Don],-(X-2)*N])
   return rows
  orig=[(y,vvirt,wvirt),(z,vz,wz)]
  for order in (False,True):
   ds0=orig[::-1]if order else orig
   mat=ext(ds0)
   cut=(X-1)**2*(X-2)**2*Q*qtail
   q10,rr=divmod(det(mat),cut);assert rr==0 and q10.degree()==2
   assert all(inv([[a(earlier)for a in row[:-1]]for row in mat[:3]]) is not None for earlier in (S,L,z))
   roots10=q10.roots();assert len(roots10)==2 and all(i==1 for _,i in roots10)
   assert all(x not in (y,F(2),S,L,z)for x,_ in roots10)
   for x10,_ in roots10:
    vv=solve([[a(x10)for a in row[:-1]]for row in mat[:3]],[-row[-1](x10)for row in mat[:3]])
    assert vv is not None and all(sum(a(x10)*b for a,b in zip(row[:-1],vv))+row[-1](x10)==0 for row in mat)
    v10=vv[0];w10=P(x10)-m(x10)*v10
    def qr(x,h,w):return [h*R1(x)-3*x*w/2,h*R2(x)+(x-2)*w]
    pars=solve([qr(z,vz,wz),qr(x10,v10,w10)],[vz*vz-vz*R0(z),v10*v10-v10*R0(x10)])
    assert pars is not None
    k,u=pars;assert k!=-4
    Rr=R0+k*R1+u*R2;qq=-3*k*X/2+u*(X-2)
    vy=2*qq(y)/3;wy=P(y)-m(y)*vy
    assert vy!=1 and wy==W(y,vy)
    ds=[(y,vy,wy),(z,vz,wz)]
    if order:ds=ds[::-1]
    t10=[tap/(vy-1)if row[0]==y else tap for tap,row in zip(vv[1:],ds)]
    assert all(sum(a(x10)*b for a,b in zip(row[:-1],[v10]+t10))+row[-1](x10)==0 for row in ext(ds))
    Don=ds+[(x10,v10,w10)]
    mat11=ext(Don);norm=[]
    for row in mat11:
     h,er0=divmod(row[0],X-2);c,er1=divmod(row[-1],X-2);assert er0==er1==0
     norm.append([h,*row[1:-1],c])
    In=det([r[:-1]for r in norm]);Vn=det([[-r[-1],*r[1:-1]]for r in norm])
    assert In.degree()==2 and Vn.degree()==5
    I,er0=divmod(In,X-1);Vn,er1=divmod(Vn,X-1);assert er0==er1==0
    assert I.degree()==1 and Vn.degree()==4 and I.gcd(Vn).degree()==0
    oldf=Q*qtail*(X-x10)
    q11,re=divmod(Vn*Vn-I*Vn*Rr-qq*I*(P*I-m*Vn),oldf)
    assert re==0 and q11.degree()==4 and all(I(x)!=0 for x in (S,L,z,x10))
    rr=q11.roots()
    assert len(rr)==4 and all(n==1 and x not in (y,F(2),S,L,z,x10)for x,n in rr) and q11.gcd(I).degree()==0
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
     os=(S,L,z,x10,x11)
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
F5=[1,0,-240,1800,-4620,3960]
A,B=g['A'],g['B'];rho=(A-2*B).n
dd=rho.to_dict()
assert all(j==0 for i,j in dd) and [dd.get((i,0),0)for i in range(6)]==F5
ss=symbols('t');theta=CRootOf(sum(int(c)*ss**i for i,c in enumerate(F5)),0)
K=QQ.algebraic_field(theta);tt=K.from_sympy(theta);assert K.mod.degree()==5
R,r=ring('r',K)
def read(v):
 return sum((int(c)*tt**int(a)*r**int(b) for (a,b),c in v.to_dict().items()),R.zero)

T1=g['T'](g['RF'](1))
P=read(T1.n).monic()
R2,rem=divmod(P,r-1)
assert rem==0 and R2.degree()==2 and R2.factor_list()[1]==[(R2,1)]
assert P.gcd(read(T1.d)).degree()==0
gap=read((g['zeta']-g['gamma']/4).n)
assert gap.evaluate(r,K(1))!=0 and gap%R2==0
print('normalized late clock 1: exact degree-five scale and quadratic leftover field; r=1 excluded by the true secant')

p,t0,r0=37,36,20
C=fmpz_mod_poly_ctx(p)
J=C(F5)
assert J.degree()==5 and J(t0)==0 and J.derivative()(t0)!=0
def at(a):
 out=0
 for c in a.to_list():
  out=(out*t0+int(c.numerator)*pow(int(c.denominator)%p,-1,p))%p
 return out
R20=C([at(R2.get((i,),K.zero))for i in range(3)])
assert R20.degree()==2 and R20(r0)==0 and R20.derivative()(r0)!=0
outputs=run(p,t0,r0)
assert len(outputs)==32
print('simple place (37,36,20), two genuine clock-1 heads and four chronological orders: all 32 true twelfth gcds constant')
print('old late label 1 excluded in this silent distinct/distinct r not 2 chart only')
