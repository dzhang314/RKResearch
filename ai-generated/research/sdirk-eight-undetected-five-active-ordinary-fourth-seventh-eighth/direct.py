"""Independent sixth and seventh literal strict tap solves, followed by uncalibrated six-by-six graded minors."""
from seventh import *
from uncal import direct,weights,head
def literal(E,Y,fr,p,v,g,nd,hs,z,alA,alT,P,q,f):
 o=E(0);one=E(1);a,b,s,y=nd;ha,hb,h4,h5=hs;x=Y.gen();m=o if fr=='star' else E(1+6*v)/2;L4,ell,la,lt=head(E,Y,fr,v,g,nd,hs,alA,alT)
 raws=[[],[m],weights(E,Y,nd[:2],L.ord3(s,o)[:2]),weights(E,Y,nd[:3],L.ord3(y,h5))];assert not L4(s).is_zero()
 def M(e,h):return L.ord3(e,h)+[e**4/4-e**3-2*h+lt(e)*h+alT*(L4(e)-ell(e)*h)]
 def flag(e,h):return la(e)*h+alA*(L4(e)-ell(e)*h)
 def row(e,h):return weights(E,Y,nd,M(e,h))
 def ip(w,d):return sum((a*b for a,b in zip(w,d)),o)
 def cov(e,h):return h+ip(row(e,h),hs)-flag(e,h)
 lam0=-cov(z,o);assert not lam0.is_zero()
 def val(e,h):return [e*h,L4(e),e**4]
 def rv(e,h,taps,ee,hh):
  d=val(e,h);d[2]-=e**5/5;don=[val(k,j) for k,j in zip(ee,hh)];return [e0+2*h*i1+ip(taps,[tr[j] for tr in don]) for j,(e0,i1) in enumerate(zip(d,val(one,o)))]
 actual=[rv(e,h,R,nd[:i],hs[:i]) for i,(e,h,R) in enumerate(zip(nd,hs,raws))];core=lambda e,h:[h,e*h,e*e*h,L4(e),e*L4(e)];Minor=L.det(E,[core(e,h)[:4] for e,h in zip(nd,hs)]);assert not Minor.is_zero();samples=[]
 E4=L.prod(Y.one(),[x-e for e in nd]);Mz=M(z,o)
 for i in range(48):
  X=E(i);N=E4(X)
  if N.is_zero():continue
  f0=cov(X,o);qs=cov(X,one)-f0;assert qs==q(X) and f0==f(X)
  if qs.is_zero():continue
  h=-f0/qs;w6=row(X,h);assert cov(X,h).is_zero();card=weights(E,Y,nd,[X**j for j in range(4)]);D=h-ip(card,hs)
  if D.is_zero():continue
  lam=lam0/D;w7=weights(E,Y,nd,[Mz[j]-lam*X**j for j in range(4)]);assert ip(w7,hs)+lam*h==flag(z,o)
  v6=rv(X,h,w6,nd,hs);v7=rv(z,o,w7+[lam],nd+[X],hs+[h]);read=actual+[v6,v7];nodes=nd+[X,z];hh=hs+[h,o];rec=[]
  for j in range(3):
   det6=L.det(E,[core(e,h0)+[v0[j]] for e,h0,v0 in zip(nodes,hh,read)]);rec.append(-qs**2*D*det6/(Minor*N**2))
  samples.append((X,rec))
  if len(samples)==6:break
 assert len(samples)==6
 for j in range(3):
  paid=L.ips(x,[X for X,V in samples[:4]],[V[j] for X,V in samples[:4]]);assert paid==P[j] and all(paid(X)==V[j] for X,V in samples[4:])
def check(*args):return seventh(*args,control=literal)
if __name__=='__main__':direct(check)
