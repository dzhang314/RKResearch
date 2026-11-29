from projection import *
from orientation22 import degree22
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from time import perf_counter as now
def unit(K,f,z,p):
 C=f.context();X=C.gen();n=f.degree();cols=[(X**j*z)%f for j in range(n)]
 M=[[cols[j][i] for j in range(n)] for i in range(n)];out=K.one()
 for j in range(n):
  i=next((k for k in range(j,n) if M[k][j]!=K.zero()),None);assert i is not None
  if i!=j:M[i],M[j]=M[j],M[i];out=-out
  cc=M[j][j];out*=cc
  for k in range(j+1,n):
   u=M[k][j]/cc
   for l in range(j+1,n):M[k][l]-=u*M[j][l]
 return int(out.norm())%p
def run(p=1129,v0=406,alt=False):
 s=ctx.gens()[1]
 (a,b,c,d),fields=study();f,w1,_=planes();A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=buildall('arithmetic');B0=red(J*P2+RR*F);ea,et,pa,pt=map(src,geometry('arithmetic')[0][:4])
 homog=lambda h:red(sum((op(h,2,k)*(g+1)**(4-k) for k in range(5)),O))
 ea,et,pa,pt=map(homog,(ea,et,pa,pt))
 j3=ev(J,0,red(6+2*v-s))
 dd0=[z for z in (f,w1,Q,B0,U,M,MT,H,St,D,j3,ea,et,pa,pt,J,RR)]

 Npol=lambda z:nmod_poly([int(h)%p for h in z.coeffs()],p)
 az,bz,cz,dz=map(Npol,(a,b,c,d))
 def ip(C,vs,h):
  X=C.gen();q=C.zero();pad=C.one()
  if alt:
   for j,z in enumerate(vs):
    cc=h[j];pp=C.one()
    for k,t in enumerate(vs):
     if k!=j:cc/=z-t;pp*=X-t
    q+=cc*pp
   return q
  for z,e0 in zip(vs,h):q+=pad*((e0-q(z))/pad(z));pad*=X-z
  return q
 for n,mul in fields:
  dn=n.degree();np=Npol(n);assert np.degree()==dn and np.gcd(np.derivative())==1
  np*=pow(int(np.leading_coefficient()),-1,p);crt=nmod_poly([],p);weight=stagechecks=0
  facs=sorted(np.factor()[1],key=lambda kv:kv[0].degree());good=0
  for fac,e in facs:
   deg=fac.degree();

   sub=(az%fac,bz%fac) if bz%fac else (cz%fac,dz%fac)
   assert sub[1],('unoriented',p,dn,deg)
   tV=next((int(vv)%p for vv in (v0,-v0) if not ((sub[0]+vv*sub[1])%fac)),None)
   assert tV is not None and not (az+tV*bz)%fac and not (cz+tV*dz)%fac
   zz=[{k:int(h) for k,h in mod(w,p,tV).to_dict().items()} for w in dd0]
   mult=4 if dn in (6,12) else 1
   K=(fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(q) for q in fac.coeffs()])) if mult==1 else fq_default_ctx(p,deg*mult,'o'));C=fq_default_poly_ctx(K);X=C.gen();one=K.one();zero=K.zero()
   if mult==1:t=K.gen();assert C([K(int(h)) for h in fac.coeffs()])(t)==zero
   else:
    ts=C([K(int(h)) for h in fac.coeffs()]).roots();assert len(ts)==deg;t=ts[0][0]
   powers=[one]
   for j in range(60):powers.append(powers[-1]*t)
   def form(tab):
    r={}
    for (i,j,k),val in tab.items():r[i,j]=r.get((i,j),zero)+powers[k]*val
    return r
   redp=[form(ff) for ff in zz]
   def ee(i,s=zero,y=zero):
    state=redp[i];mx=max(x[0] for x in state);my=max(x[1] for x in state);arr=[]
    for j in range(mx+1):
     h=zero
     for l in range(my,-1,-1):h=h*s+state.get((j,l),zero)
     arr.append(h)
    q=zero
    for h in reversed(arr):q=q*y+h
    return q
   sf,sw=ee(0,X),ee(1,X);assert sf.degree()==11 or sw.degree()==16,(dn,'s lead')
   gg=sf.gcd(sw);sr=gg.roots();assert sum(k for _,k in sr)==gg.degree()
   ans=[];sel=1
   if dn==22:
    assert gg.degree()==1 and sf.degree()==11 and sw.degree()==16
    z1=sf//gg;z2=sw//gg;assert z1.gcd(z2).degree()==0
    if not alt:sel=unit(K,z1,z2,p)
    sr=[];ans.append(('fourth-cap',))
   for s,_ in sr:
    pp=[ee(j,s,X) for j in (2,3,4,5,6)]
    assert any(f.degree()==h for f,h in zip(pp,(2,3,4,3,3))),('y lead',dn)
    gcdY=pp[0]
    for h in pp[1:]:gcdY=gcdY.gcd(h)
    yr=gcdY.roots();assert sum(k for _,k in yr)==gcdY.degree()
    for y,_ in yr:
     stagechecks+=1
     a0=K(2+tV);b0=K(3+2*tV);m=(1+3*K(tV))/2;ha=(a0-1)/2;hb=(b0-1-m)/2
     S3=lambda z:z**3-3*(t+1)*z*z/2+3*(t+1)**2*z/5-(t+1)**3/20
     L4=lambda z:z**4-2*(t+1)*z**3+9*(t+1)**2*z*z/7-2*(t+1)**3*z/7+(t+1)**4/70
     assert e==1 and t!=-one
     hs=ee(7,s);hy=None;ey=(y-a0)*(y-b0)*(y-s);EA,ET,PA,PT=(ee(j,s,y) for j in (11,12,13,14))
     if EA!=zero:hy=ee(7,y)-ey*PA/EA
     elif ET!=zero:hy=ee(7,y)-ey*PT/ET
     elif ee(15,s,y)!=zero:hy=ee(7,y)-ey*ee(16,s,y)/ee(15,s,y)
     if not (hs!=zero and S3(s)!=zero):
      assert hy is not None and hy!=zero and S3(y)!=zero and (EA!=zero or ET!=zero or ee(15,s,y)!=zero)
      assert EA*(hy-ee(7,y))+ey*PA==ET*(hy-ee(7,y))+ey*PT==zero
      epeg,he,rpeg=y,hy,s
     else:epeg,he,rpeg=s,hs,y
     pegs=[a0,b0,epeg,t];assert all(pegs[j]!=pegs[k] for j in range(4) for k in range(j)) and all(S3(z)!=zero for z in pegs)
     T0=ip(C,pegs[:3],[S3(z)/h for z,h in zip(pegs[:3],(ha,hb,he))])
     assert T0.degree()==2
     H0=T0*T0*L4(X);R=ip(C,pegs,[-H0(z)/S3(z) for z in pegs]);D8=H0+S3(X)*R
     if D8(rpeg)!=zero:
      assert dn in (6,12) and epeg==y
      ans.append(('fourth-weight',));sel=sel*int(D8(rpeg).norm())%p;continue
     W=D8
     for z in pegs+[rpeg]:W,rem=divmod(W,X-z);assert not rem
     u=t-X;k=1+2*u-u*u
     def test(d,mt):
      F=((2-u)*S3(X)*T0(d)*T0(t)-u*S3(d)*T0(X)*T0(t)+(2*u-2)*k*S3(t)*T0(X)*T0(d) if mt=='s' else (-2+u+4*u*u-u**3)*S3(d)*T0(X)*T0(t)+(2+3*u-12*u*u+4*u**3)*(2*S3(X)*T0(d)*T0(t)-k*S3(t)*T0(X)*T0(d)))
      if alt:return W.gcd(W(d)).gcd(F).degree()
      nonlocal sel
      for j in range(4):
       z=W(d)+j*F
       if z.gcd(W).degree()==0:
        sel=sel*unit(K,W,z,p)%p;return 0
      raise ArithmeticError('no cubic unit combination')
     ans.append(('rear',epeg==s,test(t-(2-u),'s'),test(t-2*u,'a')))
   assert ans and all(z[0] in ('fourth-weight','fourth-cap') or (z[0]=='rear' and z[2:]==(0,0)) for z in ans),(p,dn,deg,ans)
   assert sel;good+=1;weight+=deg
   block=np//fac;vv,ib,_=(block%fac).xgcd(fac);assert vv==1
   crt=(crt+sel*block*ib)%np
  assert good==len(facs) and weight==dn
  print('all ordinary arithmetic embeddings',p,dn,'factor count',good,'degree-weight',weight,'geometric candidate representatives',stagechecks,flush=True)
  if not alt:
   h,uf,vf=np.xgcd(crt);assert h==1 and uf*np+vf*crt==1
   seq=[[int(a) for a in z.coeffs()] for z in (np,crt,uf,vf)]
   from hashlib import sha256
   print('complete norm CRT',p,dn,[(len(v)-1,v[-1] if v else 0) for v in seq],sha256((';'.join(','.join(map(str,v)) for v in seq)).encode()).hexdigest(),flush=True)
   if p==1129:
    import ast
    raw=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicArithmeticSixSeven.lean').read_text()
    yy=next(z.split(' := ')[1] for z in raw.splitlines() if z.startswith('private def component'+str(dn)+' : List (List Nat) := '))
    assert ast.literal_eval(yy)[:4]==seq
if __name__=='__main__':
 degree22()
 for p,v0 in ((1129,406),(3001,952)):run(p,v0)
