"""Reconstruct all four proper fourth/terminal projectors from independent literal stages."""
from projection import *
from flint import nmod
spec=importlib.util.spec_from_file_location('literal_fourth_and_fifth',sibling/'sdirk-eight-quadratic-pure-cubic-arithmetic-six-seven-exceptional-fourth/direct.py');physical=importlib.util.module_from_spec(spec);spec.loader.exec_module(physical)
def direct(p,vt):
 D=lambda z:nmod_poly(z,p);N=lambda z:nmod(z,p);X=D([0,1])
 class F:
  def __call__(self,x):return N(x)
  def zero(self):return N(0)
  def one(self):return N(1)
 class PC:
  def gen(self):return X
 K=F();PC=PC();o=N(1);zero=N(0);a,b,ha,hb,line,step=physical.front(K,PC,vt)
 def newton(xs,vs):
  f=D([]);pad=D([1])
  for z,r in zip(xs,vs):f+=pad*((r-f(z))/pad(z));pad*=X-z
  return f
 def ex(f,h):
  q,r=divmod(f,h);assert not r;return q
 def odd(f):return D([f[1],f[3]])
 def even(f):return D([f[0],f[2],f[4]])
 def uncenter(f):
  assert not any(f[i] for i in range(1,f.degree()+1,2));return D([f[i] for i in range(0,f.degree()+1,2)])
 sdata=[]
 for j in range(110):
  s=N(j)
  if s in (a,b):continue
  hs,e2,ra,rt,tr=step(s)
  if not hs:continue
  a0,t0=tr(X,zero);a1,t1=tr(X,o);sdata.append((s,hs,e2,ra,rt,a0,t0,a1-a0,t1-t0))
 ds=(15,10,17,34,48);dt=(26,20,34,72,93);ts=[];rows=[]
 for ti in range(260):
  t=N(ti)
  S=X**3-3*(t+1)*X**2/2+3*(t+1)**2*X/5-(t+1)**3/20;L=X**4-2*(t+1)*X**3+9*(t+1)**2*X*X/7-2*(t+1)**3*X/7+(t+1)**4/70
  if t in (a,b,-o) or not all(S(z) for z in (a,b,t)):continue
  ell=line(L(a)/ha,L(b)/hb);st=S(t);ss=[];vals=[]
  for s,hs,e2,ra,rt,zA,zT,oA,oT in sdata:
   if t==s or not S(s):continue
   d=(L(s)-ell(s)*hs)/e2
   if not d:continue
   e3=(X-a)*(X-b)*(X-s);delta=(b-a)*e2*hs
   T=newton([a,b,s],[S(a)/ha,S(b)/hb,S(s)/hs])
   A0=d*zA-ra*L;B0=d*zT-rt*L;A1=d*oA+ra*ell;B1=d*oT+rt*ell
   Q=ex(A0*B1-B0*A1,e3*d);M=ex(delta*(T*A0+S*A1),e3)
   if Q.degree()!=2 or M.degree()!=3:continue
   h=Q.resultant(M)/e2**2
   peg=[a,b,t];R2=newton(peg,[-T(z)**2*L(z)/S(z) for z in peg]);W=ex(delta**2*st*(T*T*L+S*R2),(X-a)*(X-b)*(X-t))
   c=t-1+X;d=t-1-X;G=ex(delta*((t-s)*S(c)*T(t)-(2-X*X)*(c-s)*st*T(c)),X-1)/e2
   po=odd(G);pe=even(G);be=uncenter(ex(S(d)*W(c)-S(c)*W(d),X))/e2**2
   c=t-X;d=t-2*X;P=ex(delta*((t-s)*S(c)*T(t)-(1+2*X-X*X)*(c-s)*st*T(c)),X)/e2
   tr=(-2+X+4*X*X-X**3)*ex(P(2*X)-P,X)-2*(3*X-2)*(d-s)*st*delta*T(d)/e2
   br=ex(S(d)*W(c)-S(c)*W(d),X)/e2**2
   if [z.degree() for z in (po,pe,be,P,tr,br)]!=[1,2,3,4,6,7]:continue
   ss.append(s);vals.append((h,po.resultant(pe)/((t-s)*st),po.resultant(be)/st,P.resultant(tr)/((t-s)**2*st**2),P.resultant(br)/((t-b)*st**4)))
   if len(ss)>=max(ds)+3:break
  if len(ss)<max(ds)+3:continue
  row=[]
  for j,k in enumerate(ds):
   f=newton(ss[:k+1],[r[j] for r in vals[:k+1]]);assert all(f(z)==r[j] for z,r in zip(ss,vals)),('s',j,t);row.append(f)
  ts.append(t);rows.append(row)
  if len(ts)>=max(dt)+3:break
 assert len(ts)>=max(dt)+3
 C=nmod_mpoly_ctx.get(('s','t'),p);pols=[]
 for j,(ds0,dt0) in enumerate(zip(ds,dt)):
  dm={}
  for k in range(ds0+1):
   f=newton(ts[:dt0+1],[z[j][k] for z in rows[:dt0+1]]);assert all(f(t)==z[j][k] for t,z in zip(ts,rows)),('t',j,k)
   for l,u in enumerate(f.coeffs()):
    if u:dm[k,l]=int(u)
  pols.append(C.from_dict(dm))
 for rear,idx in (('star',1),('arithmetic',3)):
  coord,fac=study(rear); aa,bb,cc,dd=map(lambda zz:D([int(z) for z in zz.coeffs()]),coord);mon=lambda z:z*pow(int(z.leading_coefficient()),-1,p)
  for j,h in enumerate((aa+vt*bb,cc+vt*dd)):
   rr=pols[0].resultant(pols[idx+j],0);z=D([rr.to_dict().get((0,k),0) for k in range(rr.degrees()[1]+1)])
   assert z.degree()==h.degree() and mon(z)==mon(h);print('direct physical three-ordinary-node cofactor, two fifth rows and rear ratios',rear,p,vt,'entire terminal projector',h.degree(),flush=True)
if __name__=='__main__':
 for vt in (952,3001-952):direct(3001,vt)
