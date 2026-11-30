"""Recover the true fourth from independent undivided six-sample fifth discrepancies, then literal sixth/seventh ranks."""
from cubic import *
from uncal import compare,physical,head
from uncal import weights
def literal(E,Y,fr,p,v,g,nd,hs,z,alA,alT,P,q,f):
 o=E(0);one=E(1);a,b,s,y=nd;ha,hb,h4,h5=hs;x=Y.gen();m=o if fr=='star' else E(1+6*v)/2;L4,ell,la,lt=head(E,Y,fr,v,g,nd,hs,alA,alT)
 raws=[[],[m],weights(E,Y,nd[:2],L.ord3(s,h4)[:2]),weights(E,Y,nd[:3],L.ord3(y,h5))];assert not L4(s).is_zero()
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

def recalc(E,Y,g,fr,v,y,ND,HS,tag):
 a,b,s,_=ND;ha,hb=HS[:2];o=E(0);one=E(1);x=Y.gen();L4,ell,la,lt=head(E,Y,fr,v,g,ND,HS,o,o)
 def err(x,h):
  p,q,r=L.ord3(x,h);return r-(a+b)*q+a*b*p
 def vals(X):
  h=-err(X,o)/(err(X,one)-err(X,o));F4,T4=L.literal(E,x,[a,b],[ha,hb],X,h);F5,T5=L.literal(E,x,[a,b,X],[ha,hb,h],y,o);G=(X-a)*(X-b);D=L4(X)-ell(X)*h
  return [(D*fw-L4(y)*(fw0-l(X)*h))/G for fw,fw0,l in ((F5,F4,la),(T5,T4,lt))]
 pts=[E(i) for i in range(12) if E(i)!=a and E(i)!=b][:8];raw=[vals(t) for t in pts]
 arr=[L.ips(x,pts[:6],[f[i] for f in raw[:6]]) for i in range(2)];assert all(w(t)==raw[j][i] for i,w in enumerate(arr) for j,t in enumerate(pts[6:],6));gcd=arr[0].gcd(arr[1])
 # Every physical candidate has s distinct from A,B,y on this particular cubic fifth chart.
 for e in (a,b,y):
  while gcd.degree() and gcd(e).is_zero():gcd=gcd//(x-e)
 assert gcd.degree()==(1 if fr=='star' else 0) and (fr!='star' or gcd(s).is_zero())
if __name__=='__main__':
 for p,vs in CONTROL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   roots=sorted((int(e),int(j)) for e,j in monic4fr(p,v,fr).roots());assert len(roots)==3 and all(j==1 for e,j in roots)
   for y,e in roots:
    run(fr,re,p,v,y,early=recalc,wts=physical,comparison=compare,independent=literal);print('independent full true fourth from raw fifths, ordinary moment pencil, literal sixth/seventh with fifth anchor',fr,re,p,v,y,flush=True)
