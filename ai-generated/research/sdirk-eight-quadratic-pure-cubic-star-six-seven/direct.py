"""Second-place tensor reconstruction from literally solved predecessor taps and four ordinary weights."""
from gate import *
from flint import nmod_mpoly_ctx
def direct(mode,p=3001,V=952):
 K=fq_default_ctx(p,1,'z');C=fq_default_poly_ctx(K);X=C.gen();one=K.one();zero=K.zero()
 A=K(2+V);B=K(2-V);ha=(A-1)/2;hb=(B-1)/2
 H=(A*B-(A+B+A*B)*X+(1+(A+B)/2)*X*X-X**3/3)/(-4*one/3+2*(A+B)-2*A*B)
 line=lambda va,vb:((B-X)*va+(X-A)*vb)/(B-A)
 def prep(t):
  S=X**3-3*(t+1)*X*X/2+3*(t+1)**2*X/5-(t+1)**3/20;L=X**4-2*(t+1)*X**3+9*(t+1)**2*X*X/7-2*(t+1)**3*X/7+(t+1)**4/70
  ell=line(L(A)/ha,L(B)/hb)
  d,r=divmod(L-ell*H,(X-A)*(X-B));assert not r and d.degree()<=2
  if mode=='contact' and d[2]==zero:return
  def cell(s):
   dt=-(d[2])/4 if mode=='contact' else one*2;nt=(d[1]+d[2]*s)/4 if mode=='contact' else 3*s-1;y=nt/dt
   vs=[A,B,s,t,y];hs=H(s);e2=(s-A)*(s-B);dd=(B-A)*e2*hs;e3=(y-A)*(y-B)*(y-s)
   if any(vs[j]==vs[k] for j in range(5) for k in range(j)) or hs==zero or not all(S(z)!=zero for z in vs):return
   TT=interp(C,vs[:3],[S(A)/ha,S(B)/hb,S(s)/hs],True);T0=TT(y)
   if mode=='gap':
    def direct_A(h):
     m0=y-1-2*h;m1=y*y/2-y-2*h;m2=y**3/3-y*y-4*h/3
     b0=[(m2-(b+c)*m1+b*c*m0)/((a-b)*(a-c)) for a,b,c in ((A,B,s),(B,s,A),(s,A,B))]
     a4=sum((z*w for z,w in zip(b0,(ha,hb,hs))),zero)
     m0=s-1-2*hs;m1=s*s/2-s-2*hs;al=(B*m0-m1)/(B-A);ra=(al*ha+(m0-al)*hb)/e2
     return d(s)*a4-ra*(L(y)-ell(y)*h)
    r0,r1=direct_A(zero),direct_A(one)
    fd=dd*(r0*T0+(r1-r0)*S(y))*dt**3/(e3*e2)
   else:fd=dd*(S(y)-T0*H(y))*dt**2/(e3*e2)
   rv=interp(C,vs[:4],[-TT(z)**2*L(z)/S(z) for z in vs[:4]],True)
   ud=dd**2*S(t)*(TT(y)**2*L(y)+S(y)*rv(y))*dt**4/(e3*(y-t)*e2**2)
   return fd,ud,nt,dt
  return cell
 dg=(7,13) if mode=='gap' else (11,29);ds=(7,8) if mode=='gap' else (4,8)
 # The rational coefficient degree bounds are established by the original source construction.
 # Use extra rows/columns off the grids of reconstruction as checks.
 gs=[];rows=[]
 for i in range(1,150):
  t=K(i);cc=prep(t)
  if cc is None:continue
  ss=[];vals=[]
  for j in range(1,100):
   v=cc(K(j))
   if v is None:continue
   ss.append(K(j));vals.append(v)
   if len(ss)==max(ds)+3:break
  if len(ss)<max(ds)+3:continue
  row=[]
  for k,n in enumerate((*ds,1,0)):
   q=interp(C,ss[:n+1],[v[k] for v in vals[:n+1]],True)
   assert all(q(s)==v[k] for s,v in zip(ss,vals));row.append(q)
  gs.append(t);rows.append(row)
  if len(rows)==max(dg)+3:break
 assert len(rows)==max(dg)+3
 D=nmod_mpoly_ctx.get(('y','s','t'),p);xx=[]
 for j,(sg,tg) in enumerate(zip((*ds,1,0),(*dg,4 if mode=='contact' else 0,4 if mode=='contact' else 0))):
  co={}
  for k in range(sg+1):
   z=interp(C,gs[:tg+1],[v[j][k] for v in rows[:tg+1]],True)
   assert all(z(t)==row[j][k] for t,row in zip(gs,rows))
   for e,h in enumerate(z.coeffs()):
    if h!=zero:co[0,k,e]=int(h)
  xx.append(D.from_dict(co))
 rf=xx[0].resultant(xx[1],1);rp=nmod_poly([int(rf.to_dict().get((0,0,j),0)) for j in range(rf.degrees()[2]+1)],p);rp=rp*pow(int(rp.leading_coefficient()),-1,p)
 f,u,_,_=branches(mode);orig=tu(ress(strip(f),strip(u),1));raw=orig/orig.leading_coefficient()
 np=nmod_poly([int(h.p)*pow(int(h.q),-1,p) for h in raw.coeffs()],p)
 assert rp==np and rp.degree()==(143 if mode=='gap' else 200)
 n=reduceN(cuts(mode),p);assert not rp%n
 print('physical raw zero/one and four genuine weights: independently rebuilt full',mode,'diagonal',rp.degree(),flush=True)
 fibers(mode,p,V,*[{k:int(h) for k,h in z.to_dict().items()} for z in xx],n,True)
if __name__=='__main__':
 for m in ('gap','contact'):direct(m)
