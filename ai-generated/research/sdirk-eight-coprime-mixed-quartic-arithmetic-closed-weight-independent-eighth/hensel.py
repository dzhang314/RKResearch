"""Certified transverse lifts of the original three early equations, not lifts of W or the desired tableau equations."""
from jets import *
def sources(p,v):
 Q,S,T,W,D,c,g,fl,fc,hn,hs,jg,A,B=actual();R=nmod_mpoly_ctx.get(('Y','s','t'),p);Y,s,t=R.gens()
 def to(z):
  d={}
  for (x,y,ss,tt,k),a in z.to_dict().items():
   assert not x;j=(y,ss,tt);d[j]=(d.get(j,0)+int(a.p)*pow(int(a.q),-1,p)*pow(v,k,p))%p
  return R.from_dict(d)
 q,fl,fc,c,g,hs,hn=map(to,(Q,fl,fc,c,g,hs,hn));r1=q.resultant(fc,0);r2=q.resultant(fl,0);h=r1.gcd(r2);a,rr=divmod(r1,h);b,rr0=divmod(r2,h);assert rr.is_zero() and rr0.is_zero()
 def to1(z):
  ds=z.to_dict();assert all(not(y or t) for y,s,t in ds);return M([int(ds.get((0,i,0),0)) for i in range(z.degrees()[1]+1)],p)
 rg=to1(a.resultant(b,2));gg=to1(g.resultant(r1,2));print('rank and graph residual candidate factors, before any local lift or charge', [[(q.degree(),m) for q,m in z.factor()[1]] for z in (rg,gg)],flush=True)
 return (q,fl,fc,c,g,hs,hn),(a,b,rg),(g,r1,gg)
def check(p,v):
 weights=[];gs,rr,gg=sources(p,v);q,fl,fc,c,g,h4,hn=gs;fp=fmpz_mod_poly_ctx(p);res=[]
 for tag,(a,b,proj),target,expect in [('rank',rr,(1,3,38),42),('graph',gg,(1,19,21,31),72)]:
  if p!=998244353:target=tuple(range(1,81))
  found=[];used=[]
  for ff,m in proj.factor()[1]:
   if ff.degree() not in target or m!=1:continue
   K=fq_default_ctx(modulus=fp(list(map(int,ff.coeffs()))));Z=fq_default_poly_ctx(K);s=K.gen() if ff.degree()>1 else K(-int(ff[0]));z=K.zero()
   def val(poly,t=None,y=None):
    ds=poly.to_dict();idx=0 if t is not None else 2;v0=[z]*(poly.degrees()[idx]+1)
    for (i,j,k),w in ds.items():
     if t is None:assert not i
     v0[(i,j,k)[idx]]+=int(w)*s**j*(t**k if t is not None else 1)
    row=Z(v0);return row if y is None else row(y)
   tg=val(a).gcd(val(b));assert not tg.is_zero()
   zf=[]
   for tt,mult in tg.factor()[1]:
    if tt.degree()!=1:continue
    t=-tt[0]/tt[1];q0=val(q,t);yc=val(fc,t)
    if q0.degree()!=2:continue
    yg=q0.gcd(yc)
    if tag=='rank':yg=yg.gcd(val(fl,t))
    if yg.is_zero():continue
    for yy,im in yg.factor()[1]:
     if yy.degree()!=1:continue
     y=-yy[0]/yy[1];redq=lambda f:val(f,t,y);norm0=lambda f:int(f.norm())%p
     if any(redq(f).is_zero() for f in (c,h4)) or redq(q.derivative(0)).is_zero():continue
     if (tag=='rank')==redq(g).is_zero():continue
     eq=[q,fc,fl if tag=='rank' else g];assert all(redq(f).is_zero() for f in eq);J=[[redq(f.derivative(i)) for i in range(3)] for f in eq];det=J[0][0]*(J[1][1]*J[2][2]-J[1][2]*J[2][1])-J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])+J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0]);assert not det.is_zero();assert redq(fl).is_zero()
     zf.append((norm0(det),ff.degree()))
   if zf:
    assert len(zf)==1;found+=zf;used.append(ff);weights.append((ff,zf[0][0]))
  assert sum(d for h,d in found)==expect,(tag,found)
  poly=M([1],p)
  for f in used:poly*=f
  assert poly.degree()==expect and poly.gcd(poly.derivative())==1
  print('original Q,Fc and Fl or graph; transverse Hensel orbits by distinct projected fourth',p,v,tag,found,flush=True);res.append(poly)
 assert res[0].gcd(res[1])==1
 Q,S,T,W,D,c,g0,L,C,hn,hs,J,A,B=actual();fixed=[]
 for w in [coef(g0,3,4),scontent(coef(L,1,3)),hs]:
  oo={}
  for (x,y,i,t,k),j in w.to_dict().items():
   assert not (x or y or t);oo[i]=(oo.get(i,0)+int(j.p)*pow(int(j.q),-1,p)*pow(v,k,p))%p
  fixed.append(M([oo.get(i,0) for i in range(max(oo)+1)],p))
 assert [w.degree() for w in fixed]==[2,2,3]
 for i,f in enumerate(fixed+res):
  assert f.gcd(f.derivative())==1 and all(f.gcd(w)==1 for w in (fixed+res)[:i])
 print('every original fixed, rank and graph fourth projection, certified pairwise disjoint and squarefree',p,[f.degree() for f in fixed+res],flush=True)
 return res,fixed,weights
def normalized():
 Q,S,T,W,D,c,g,fl,fc,hn,hs,jg,A,B=actual();q,q1,q0=[coef(Q,1,i) for i in [2,1,0]];q00=red(q*q0);out=[]
 def rem(z,N):
  a=coef(z,1,N);b=zz;powq=cc.constant(1)
  for i in range(N-1,-1,-1):powq=red(powq*q);a,b=red(powq*coef(z,1,i)-q00*b),red(a-q1*b)
  return [a,red(q*b)]
 for w,N in [(W,9),(fl,3)]:
  a,b=rem(w,N);out.append([ex0(z,g) for z in (a,b)])
 print('both original monic-fifth remainders of q^9 W and q^3 fL divide by the genuine graph, coefficients multiplied back', [[z.degrees()[:4] for z in row] for row in out],flush=True)
 return out
if __name__=='__main__':normalized();check(998244353,116195171)
