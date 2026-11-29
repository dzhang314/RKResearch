"""Independent terminal-grid reconstruction from actual fifth precursor weights h=0,1 and four original ordinary pegs."""
from fiber import *
from flint import nmod_mpoly_ctx
import importlib.util
pold=Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-pure-cubic-arithmetic-six-seven-exceptional-fourth/direct.py'
sp=importlib.util.spec_from_file_location('physical_fifth_zero_one',pold);physical=importlib.util.module_from_spec(sp);sp.loader.exec_module(physical)
def newton(C,zs,hs):
 X=C.gen();f=C.zero();pad=C.one()
 for z,h in zip(zs,hs):f+=pad*((h-f(z))/pad(z));pad*=X-z
 return f
def direct(p,v):
 K=fq_default_ctx(p,1,'z');C=fq_default_poly_ctx(K);X=C.gen();zero=K.zero();one=K.one()
 a,b,ha,hb,line,stage=physical.front(K,C,v)
 def make_j3():
  ss=[];vv=[]
  for i in range(10):
   s=K(i)
   if s in (a,b):continue
   hs,e2,ra,rt,tap=stage(s);z=6+2*K(v)-s;a0,t0=tap(z,zero);a1,t1=tap(z,one);ss.append(s);vv.append(rt*(a1-a0)-ra*(t1-t0))
  h=newton(C,ss[:4],vv[:4]);assert h.degree()==3 and all(h(s)==z for s,z in zip(ss,vv));return h/h[3]
 C3=make_j3();frontheads=[]
 for j in range(60):
  s=K(j)
  if s in (a,b) or C3(s)==zero:continue
  hs,e2,ra,rt,tap=stage(s)
  if hs==zero:continue
  a0,b0=tap(X,zero);a1,b1=tap(X,one);frontheads.append((s,hs,e2,ra,rt,a0,b0,a1-a0,b1-b0))
 ds=(11,16,33);dt=(18,42,51);ts=[];rows=[]
 for j in range(160):
  t=K(j)
  S=X**3-3*(t+1)*X*X/2+3*(t+1)**2*X/5-(t+1)**3/20;L=X**4-2*(t+1)*X**3+9*(t+1)**2*X*X/7-2*(t+1)**3*X/7+(t+1)**4/70
  if t in (a,b,-one) or any(S(z)==zero for z in (a,b,t)):continue
  ell=line(L(a)/ha,L(b)/hb);ss=[];vv=[]
  for s,hs,e2,ra,rt,zA,zT,oA,oT in frontheads:
   if s==t or S(s)==zero:continue
   e3=(X-a)*(X-b)*(X-s);delta=(b-a)*e2*hs;d=(L(s)-ell(s)*hs)/e2
   if d==zero:continue
   def ex(h,g):
    q,r=divmod(h,g);assert not r;return q
   TT=newton(C,[a,b,s],[S(a)/ha,S(b)/hb,S(s)/hs]);R3=newton(C,[a,b,s,t],[-TT(z)**2*L(z)/S(z) for z in (a,b,s,t)])
   U=ex(delta**2*S(t)*(TT*TT*L+S*R3),e3*(X-t))
   A0=d*zA-ra*L;T0=d*zT-rt*L;A1=d*oA+ra*ell;T1=d*oT+rt*ell
   Q=ex(A0*T1-T0*A1,e3*d)
   B=ex(delta*(rt*(TT*zA+S*oA)-ra*(TT*zT+S*oT)),e3)
   r1=physical.res(K,Q,B,2,3)/(C3(s)*e2**2);r2=physical.res(K,Q,U,2,4)/e2**4;r3=physical.res(K,B,U,3,4)/e2**10
   ss.append(s);vv.append((r1,r2,r3))
   if len(ss)==36:break
  if len(ss)!=36:continue
  row=[]
  for k,n in enumerate(ds):
   f=newton(C,ss[:n+1],[z[k] for z in vv[:n+1]]);assert all(f(g)==z[k] for g,z in zip(ss,vv));row.append(f)
  ts.append(t);rows.append(row)
  if len(ts)==54:break
 assert len(ts)==54
 ctx=nmod_mpoly_ctx.get(('s','t'),p);pol=[]
 for j,(sg,tg) in enumerate(zip(ds,dt)):
  zz={}
  for k in range(sg+1):
   f=newton(C,ts[:tg+1],[r[j][k] for r in rows[:tg+1]]);assert all(f(t)==r[j][k] for t,r in zip(ts,rows))
   for l,h in enumerate(f.coeffs()):
    if h!=zero:zz[k,l]=int(h)
  pol.append(ctx.from_dict(zz))
 dig=lambda x:x*pow(int(x.leading_coefficient()),-1,p)
 (a0,a1,b0,b1),_=study()
 for (g,h),w,degree in [( (a0,a1),pol[1],734),((b0,b1),pol[2],1115)]:
  rr=pol[0].resultant(w,0);z=nmod_poly([int(rr.to_dict().get((0,j),0)) for j in range(rr.degrees()[1]+1)],p);n=nmod_poly([int(q)%p for q in (g+v*h).coeffs()],p)
  assert z.degree()==degree and dig(z)==dig(n)
  print('independent raw physical three-plane grid',p,v,'full projected degree',degree,'matches original CRT',flush=True)
if __name__=='__main__':
 for v in (952,3001-952):direct(3001,v)
 run(3001,952,True)
