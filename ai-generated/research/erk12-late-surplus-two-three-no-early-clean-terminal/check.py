from pathlib import Path
from math import factorial
import flint,sys,json,io,contextlib
import sympy as sy
from fractions import Fraction
from math import lcm
HERE=Path(__file__).resolve().parent
D5=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1

def last(p,C,R,X,t,z,r,x,xi0):
 one=C.one();zero=C.zero()
 if t*r*(r-1)*(r-2)*(r-z)*x*(x-1)*(x-2)*(x-z)*(x-r)==0:return 'B.collision'
 Pz=3*z*z-15*z+20;l0=D5(2*t);lm=(8*D5(z*t)/(z*z*Pz)-l0)/(z-2)
 if lm==0:return 'B.lam'
 xi=t*(2-l0/lm);F=X*D5(X);Fxi=F(xi)
 if Fxi==0:return 'B.pole'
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
 if gy.degree()==0:
  if p==101 and C.degree()==1 and t==56 and t*x==1:
   assert [int(v.polynomial()[0]) for v in (t,z,r,x,xi)]==[56,33,50,92,63]
   assert [int(v.polynomial()[0]) for v in u.coeffs()]==[1,52,37]
   assert [int(v.polynomial()[0]) for v in dd.coeffs()]==[11,40,59,38,16,69,17]
  return 'Y0'
 return 'B.ygcd'+str(gy.degree())


def chk(mode,nz,p,h,q,dat,aux):
 irr=flint.fmpz_mod_poly_ctx(p)([int(v) for v in h.coeffs()])
 assert irr.is_irreducible()
 C=flint.fq_default_ctx(modulus=irr,fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(C);X=R.gen();zero=C.zero();one=C.one();gen=C.gen()
 assert C.degree()==h.degree() and R([C(int(v)) for v in h.coeffs()])(gen)==0
 if mode=='half':t=C(2).inverse()
 else:t=gen
 if t==0:return 'B.t'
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

 def with_z(z):
  if (z-2)*z*(z-1)*(3*z*z-15*z+20)==0:return 'B.zcoll'
  fr,rr,mm=(spec(dat[k],1,{0:z,2:t}) for k in ['fr','R3','M'])
  def with_r(r):
   if fr(r)!=0 or rr(r)!=0 or mm(r)!=0:return 'r mismatch'
   a,b=(spec(dat[k],3,{0:z,1:r,2:t}) for k in ['A','Zq'])
   if mode=='xrecip':
    x=t.inverse()
    if a(x)!=0 or b(x)!=0:return 'x mismatch'
   else:
    if a.degree()<2 and b.degree()<3:return 'B.xlead'
    gx=a.gcd(b)
    if gx.degree()==0:return 'no x'
    if gx.degree()!=1:return 'B.xgcd'+str(gx.degree())
    x=-gx[0]/gx[1]
   return last(p,C,R,X,t,z,r,x,None)
  if mode=='rrecip':return with_r(t.inverse())
  if fr.degree()<4 and rr.degree()<18 and mm.degree()<85:return 'B.rlead'
  gr=fr.gcd(rr).gcd(mm)
  if mode=='xrecip':
   a,b=(spec(dat[k],1,{0:z,2:t,3:t.inverse()}) for k in ['A','Zq'])
   gr=gr.gcd(a).gcd(b)
  if gr.degree()==0:return 'no r'
  if gr.degree()==1:return with_r(-gr[0]/gr[1])
  return 'B.rgcd'+str(gr.degree())
 if mode=='half':return with_z(gen)
 if mode=='zrecip':return with_z(t.inverse())
 if mode=='rrecip':
  polys=[(spec(dat[k],0,{1:t.inverse(),2:t}),deg) for k,deg in [('fr',4),('R3',34),('M',135)]]
 else:
  polys=[(spec(v,0,{2:t}),max(k[0] for k in v)) for v in aux]
 if not any(v.degree()==deg for v,deg in polys):return 'B.zlead'
 g=polys[0][0]
 for v,deg in polys[1:]:g=g.gcd(v)
 if g.degree()==0:return 'no z'
 if g.degree()==1:return with_z(-g[0]/g[1])
 roots=g.factor()[1]
 if all(v.degree()==1 for v,m in roots):
  ans=[with_z(-v[0]/v[1]) for v,m in roots]
  if all(not a.startswith('B.') for a in ans):return 'all z '+','.join(ans)
 return 'B.zgcd'+str(g.degree())

ctx=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');Z,R,T,X=ctx.gens()
def original(need_M=True):
 path=HERE.parent/'erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant'/'replay.py'
 raw=path.read_text()
 # Omit the old exploratory x=1 elimination: it does not define any of these four polynomials.
 part=raw.split('fr,fx=')[0]+raw[raw.index('fr=next('):raw.index('\nRa=pri(')]
 ns={}
 with contextlib.redirect_stdout(io.StringIO()):exec(compile(part,str(path),'exec'),ns)
 fp=ns['fp'];dat={k:v.to_dict() for k,v in [('fr',fp(ns['fr'])),('R3',ns['R3']),('A',fp(ns['a2'])),('Zq',fp(ns['Zq']))]}
 if need_M:
  z,r,Y=ns['z'],ns['r'],ns['Y'];P,Q=ns['P'],ns['Q'];u0=(P*(3+z+r)-5*(z*z-7*z+12))/(5*(z-2)**2)
  q0=fp(sy.Poly(sy.fraction(sy.cancel(Q.subs(Y,u0)))[0],z,r).primitive()[1].as_expr())
  raw=ctx.from_dict(dat['fr']).resultant(ctx.from_dict(dat['R3']),'t');small=Z**25*(Z-2)**10*R**5*q0**5
  mm,rem=divmod(raw,small);assert not rem and raw==small*mm
  # The raw polynomial's remaining primitive factor is exactly the previously proved M135, up to sign.
  mm=mm//mm.content();assert mm.degrees()==(135,85,0,0) and q0.degrees()==(8,2,0,0)
  dat['M']=mm.to_dict()
 return dat

def subst_recip(d,i):
 n=max(k[i] for k in d);out={}
 for key,v in d.items():
  k=list(key);k[2]+=n-k[i];k[i]=0;k=tuple(k);out[k]=out.get(k,0)+int(v)
 return ctx.from_dict(out)

def mix_polys(dat):
 f=ctx.from_dict(dat['fr']);a,b=[subst_recip(dat[k],3) for k in ['A','Zq']]
 mixed=[]
 for key,q in [('fA',f.resultant(a,'r')),('fB',f.resultant(b,'r')),('AB',a.resultant(b,'r'))]:
  cf,fs=q.factor();rr=ctx.constant(int(cf))
  for g,m in fs:rr*=g**m
  assert rr==q
  pure=[g for g,m in fs if not g.degrees()[2]]
  assert all(g in [Z,Z-2,Z-3,3*Z-5,9*Z**2-46*Z+60] for g in pure)
  mixed.append([g for g,m in fs if g.degrees()[2]])
 a0=mixed[0][0];b0=sorted(mixed[1],key=lambda q:q.degrees()[0]);d0=mixed[2][0]
 assert a0.degrees()==(30,0,26,0) and [b.degrees() for b in b0]==[(3,0,5,0),(16,0,28,0)] and d0.degrees()==(38,0,37,0)
 return a0,b0,d0

def uni(f,i):
 d=f.to_dict();assert all(all(j==i or k[j]==0 for j in range(4)) for k in d)
 return flint.fmpz_poly([d.get(tuple(l if j==i else 0 for j in range(4)),0) for l in range(f.degrees()[i]+1)])

def case_factors(f):
 unit=f.content();p=f//unit
 if p.leading_coefficient()<0:unit=-unit;p=-p
 cf,fs=p.factor();assert cf==1
 b=flint.fmpz_poly([unit])
 for h,m in fs:b*=h**m
 assert b==f
 return fs

def eval_z_at(d,t,r=None):
 deg=max(k[0] for k in d);cs=[Fraction(0)]*(int(deg)+1)
 for (i,j,k,h),v in d.items():
  assert h==0 and (r is not None or j==0)
  cs[int(i)]+=int(v)*t**int(k)*(r**int(j) if r is not None else 1)
 den=lcm(*[v.denominator for v in cs]);return flint.fmpz_poly([int(den*v) for v in cs])

def rational_and_sturm(dat,aux16,cert):
 for t,expected in [(Fraction(1,4),[-3,1]),(Fraction(2,5),[0,1])]:
  f,r=[eval_z_at(dat[k],t,1/t) for k in ['fr','R3']];g=f.gcd(r);assert g//g.content()==flint.fmpz_poly(expected)
 t=Fraction(2,5);p=[eval_z_at(q,t) for q in aux16];g=p[0].gcd(p[1]).gcd(p[2]);assert g//g.content()==flint.fmpz_poly([0,1])
 T=sy.symbols('T');g=sy.Poly(sum(v*T**j for j,v in enumerate(cert['10'])),T);seq=g.sturm()
 signs=[[int(sy.sign(p.LC()))*w**p.degree() for p in seq] for w in (-1,1)]
 assert signs==[[1,-1,1,-1,-1,-1,1,-1,-1,-1,-1],[1,1,1,1,-1,1,1,1,-1,1,-1]]
 assert g.count_roots(-sy.oo,sy.oo)==0
 print('rational specializations force z=3 or z=0; degree-10 Sturm variations at -infinity,+infinity: 5,5',flush=True)

def special_208(dat,aux,cert):
 h=flint.fmpz_poly(cert['208']);assert h.degree()==208 and h.factor()[1]==[(h,1)]
 p=101;g=flint.nmod_poly([int(v)%p for v in h],p);assert g.degree()==208 and g(56)==0 and g.derivative()(56)!=0
 def red(d,i,vs):
  bb=[0]*(1+int(max(k[i] for k in d)))
  for k,v in d.items():
   n=int(v)%p
   for j,z in vs.items():n=n*pow(z,int(k[j]),p)%p
   bb[int(k[i])]=(bb[int(k[i])]+n)%p
  return flint.nmod_poly(bb,p)
 sz=[red(v,0,{2:56}) for v in aux];assert [v.degree() for v in sz]==[30,16,38] and sz[0].gcd(sz[1]).gcd(sz[2])==flint.nmod_poly([68,1],p)
 sr=[red(dat[k],1,{0:33,2:56,3:92}) for k in ['fr','R3','A','Zq']];assert [v.degree() for v in sr]==[4,18,4,3]
 assert sr[0].gcd(sr[1]).gcd(sr[2]).gcd(sr[3])==flint.nmod_poly([51,1],p)
 C=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)([45,1]),fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(C)
 assert last(p,C,R,R.gen(),C(56),C(33),C(50),C(92),None)=='Y0'
 print('degree-208 simple place 101: (t,z,r,x,xi)=(56,33,50,92,63); gcd([1,52,37],[11,40,59,38,16,69,17])=1',flush=True)

CASES={
 ('half',3):{3:'no r'},('half',26):{26:'no r'},('half',81):{81:'Y0'},
 ('zrecip',3):{6:'no r'},('zrecip',26):{30:'no r'},('zrecip',81):{120:'Y0'},
 ('rrecip',0):{7:'no z',52:'no z',162:'Y0'},
 ('xrecip',3):{24:'no r',150:'no z'},('xrecip',16):{20:'no z',35:'no r',208:'Y0',708:'no z'}}
def audit(mode,n,fs,dat,aux,cert):
 wanted=CASES[mode,n];seen=set()
 for h,m in sorted(fs,key=lambda q:q[0].degree()):
  v=[int(q) for q in h];deg=h.degree()
  if v==[0,1]:assert mode!='half';continue
  if mode in ['rrecip','xrecip'] and v==[-1,2]:continue
  if mode in ['rrecip','xrecip'] and v==[-2,5]:continue
  if mode=='rrecip' and v==[-1,4]:continue
  if mode=='rrecip' and deg==2:assert v==[3,-14,20] and v[1]**2<4*v[0]*v[2];continue
  if mode=='xrecip' and deg==10:assert v==cert['10'];continue
  if mode=='xrecip' and deg==208:assert v==cert['208']
  assert deg in wanted and deg not in seen;seen.add(deg)
  p=101;red=flint.nmod_poly([w%p for w in v],p);assert red.degree()==deg
  ok=False
  for g,k in sorted(red.factor()[1],key=lambda val:(val[0].degree(),tuple(map(int,val[0].coeffs())))):
   if k!=1 or g.degree()>32 or g.gcd(red.derivative()).degree()!=0:continue
   ans=chk(mode,n,p,g,None,dat,aux)
   if ans==wanted[deg]:
    print(mode,n,'field degree',deg,'simple residue degree',g.degree(),ans,flush=True);ok=True;break
  assert ok
 assert seen==set(wanted)
def main():
 fast=sys.argv[1:]==['--special'];assert fast or len(sys.argv)==1
 dat=original(not fast);a,bs,d=mix_polys(dat);aux16=[a.to_dict(),bs[1].to_dict(),d.to_dict()]
 cert=json.loads((HERE/'special-fields.json').read_text())
 rational_and_sturm(dat,aux16,cert);special_208(dat,aux16,cert)
 if fast:return
 f=ctx.from_dict(dat['fr']);u=f.resultant(ctx.from_dict(dat['R3']),'r');u=u//u.content()
 n=u//(Z**29*(Z-2)**17);assert n*Z**29*(Z-2)**17==u
 pure=[];qs=[];cf,fs=n.factor();back=ctx.constant(int(cf))
 for q,m in fs:
  back*=q**m
  if q.degrees()[2]:qs.append((q.degrees()[0],q))
  else:pure.append(q)
 assert n==back and len(pure)==3 and all(w in pure for w in [Z-3,3*Z-5,9*Z**2-46*Z+60])
 for nz,q in sorted(qs,key=lambda c:c[0]):
  dd=q.to_dict();nt=q.degrees()[2]
  poly=flint.fmpz_poly([sum(int(v)*2**(nt-k[2]) for k,v in dd.items() if k[0]==i) for i in range(nz+1)])
  fs=case_factors(poly);assert [(g.degree(),m) for g,m in fs]==[(nz,1)];audit('half',nz,fs,dat,[],cert)
  cs=[0]*(nt+nz+1)
  for k,v in dd.items():cs[k[2]+nz-k[0]]+=v
  fs=case_factors(flint.fmpz_poly(cs));assert sorted((g.degree(),int(m)) for g,m in fs)=={3:[(6,1)],26:[(1,2),(30,1)],81:[(1,7),(120,1)]}[nz]
  audit('zrecip',nz,fs,dat,[],cert)
 f0,b0=[subst_recip(dat[k],1) for k in ['fr','R3']]
 fs=case_factors(uni(f0.resultant(b0,'z'),2));assert sorted((g.degree(),int(m)) for g,m in fs)==[(1,3),(1,6),(1,10),(1,40),(2,6),(7,2),(52,1),(162,1)]
 audit('rrecip',0,fs,dat,[],cert)
 for b in bs:
  nz=b.degrees()[0];v=uni(a.resultant(b,'z'),2);fs=case_factors(v)
  assert sorted((g.degree(),int(m)) for g,m in fs)=={3:[(10,1),(24,1),(150,1)],16:[(1,3),(1,11),(1,13),(20,3),(35,1),(208,1),(708,1)]}[nz]
  audit('xrecip',nz,fs,dat,[a.to_dict(),b.to_dict(),d.to_dict()],cert)
 print('no nonterminal clean endpoint at physical 5, 7, 9 or 10 on the stated aligned (2,3) ERK12 chart',flush=True)
if __name__=='__main__':main()
