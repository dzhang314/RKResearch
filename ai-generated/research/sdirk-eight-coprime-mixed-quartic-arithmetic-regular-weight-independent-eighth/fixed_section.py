from actual import *
@lru_cache(None)
def exceptional():
 Q,S,T,W,D,c,g,fl,fc,hn,hs,Jg,A,B=actual();ss=Qq([0,1]);out=[]
 for ff,k in norm(c).factor()[1]:
  n=qnum(ff).numer();E=NF(n);vr=2-ss if n.degree()==2 else Qq([-25847,-680,5321,-578])/11522;assert E.mul(vr,vr)==2;back=lambda z:cc.from_dict({(0,0,i,0,0):w for i,w in enumerate(z.coeffs()) if w});mod=back(Qq(n))
  for sign in (1,-1):
   r=lambda z:sub(z,4,back(sign*vr))%mod
   if r(c):continue
   aa,bb=map(r,(A,B));jj=r(Jg);j0,j1=[coef(jj,1,i) for i in (0,1)];assert j1;yj=back(-E.mul(qnum(j0),E.iv(qnum(j1))));source=[]
   for q,ct in ((Q,1),(D,3)):
    w=r(q)
    for _ in range(ct):
     u=zz;t=zz
     for ii0 in range(w.degrees()[1],0,-1):u=r(u*yj+coef(w,1,ii0));t+=u*Y**(ii0-1)
     assert not r(w-t*(Y-yj));w=r(t)
    source.append(w)
   q,d=source;q0,q1=[coef(q,1,k) for k in (0,1)];assert q.degrees()[1]==1;nf=n.degree()
   def ar(z):
    dd=z.to_dict();return [Qq([dd.get((0,0,i,j,0),0) for i in range(nf)]) for j in range(z.degrees()[3]+1)]
   def cn(vals):return cc.from_dict({(0,0,i,j,0):a for j,v in enumerate(vals) for i,a in enumerate(v.coeffs()) if a})
   def mon(z):return cn(E.mon(ar(z)))
   def eqdiv(y,g):
    a=E.tr(ar(y));h=E.mon(ar(g));w=[Qq([])]*(len(a)-len(h)+1)
    for j in range(len(a)-len(h),-1,-1):
     z=a.pop();w[j]=z
     for k,x in enumerate(h[:-1]):a[j+k]-=E.mul(z,x)
    assert not any(a);out=cn(w);assert not r(out*cn(h)-y);return out
   gp=cn(E.gcd(ar(q0),ar(q1)));print('original simultaneous all-fifth Q root gcd at fixed fourth',nf,sign,gp.degrees()[3],str(gp)[:160],flush=True)
   assert gp.degrees()[3]==0
   def yy(z):
    z=r(z);n=z.degrees()[1];return sum((r(coef(z,1,k)*r((-q0)**k)*r(q1**(n-k))) for k in range(n+1)),zz)%mod
   a0=mon(yy(d));print('true fixed fourth/ordinary W(t) raw terminal degree',nf,sign,a0.degrees()[3],flush=True)
   guards=[("fL",yy(fl))]
   paid=[]
   for key,g in guards:
    if not g:raise ArithmeticError(key)
    while True:
     h=cn(E.gcd(ar(a0),ar(g)))
     if h.degrees()[3]==0:break
     paid.append((key,h.degrees()[3]));a0=eqdiv(a0,h)
   print('fixed fourth middle actual terminal residual',nf,sign,paid,a0.degrees()[3],flush=True);out.append((n,sign*vr,mod,q0,q1,a0,r(W),r(S),r(T)))
 assert len(out)==2 and all(v[5].degrees()[3]==36 for v in out);return out
