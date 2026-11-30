"""Two literal orderings of the fitted four-anchor signed mask, algebraic norms by evaluation, explicit masses."""
from late import *
from literal import L,early,integral
def actual(fr,target,p,v,u,F,W,t):
 U=1+t
 if U.is_zero():return None
 a=F(2+2*v);b=F(2-2*v if fr=='star' else 3+4*v);p4=[a,b,t-u,t,t-2*u]
 if any(x==z for x,z in itertools.combinations(p4,2)):return None
 def mask(x,j=None):return L.prod(F(1),[U*x-h for k,h in enumerate(p4) if k!=j])
 ha=(a-1)/2;hb=(b-1-(F(0) if fr=='star' else F(1+6*v)/2))/2
 mm=[integral(F,lambda x:x**k*mask(x)) for k in range(3)]
 def compare(x):
  if target=='tail':return mask(x,3)-(1+2*u-u*u)*mask(x,2)
  return ha*(b-p4[-1])*mask(x,0)-hb*(a-p4[-1])*mask(x,1)
 jj=[integral(F,lambda x:x**k*compare(x)) for k in range(3)];m0,m1,m2=mm;j0,j1,j2=jj;M=[[m1,m0],[j1,j0]];dd=L.det(F,M)
 if dd.is_zero():return None
 sg=L.det(F,[[-m2,m0],[-j2,j0]])/dd;pr=L.det(F,[[m1,-m2],[j1,-j2]])/dd;de=-dd/U
 X=W.gen();h=X**2+U*sg*X+U*U*pr
 if h.gcd(h.derivative()).degree():return None
 return U,p4,de,h
def trial(fr,target,p,v,u,F,W,t):
 v0=actual(fr,target,p,v,u,F,W,t)
 if v0 is None:return None
 U,p4,de,h=v0;sg=h[1];fs,ex=factors(h)[0];assert ex==1;S,Z,ip,s=extend(F,W,fs);y=-ip(sg)-s;g=1/ip(U);pp=list(map(ip,p4));out=ip(de)**4*ip(U)**8
 for left,right in ((s,y),(y,s)):
  q=early(S,Z,v,fr,g,*pp[:2],left,right)
  if q is None:return None
  out*=q[0]
 # These interpolation samples are rational prime-field values, so the full conjugate product is rational modulo p.
 return F(int(out))
def parent(fr,target,p,v,u):
 F=fq_default_ctx(p,1);W=fq_default_poly_ctx(F);X=W.gen();n=(48 if target=='head' else 44)+(0 if fr=='star' else 2);ds=[]
 for k in range(n+45):
  t=F(k);h=trial(fr,target,p,v,u,F,W,t)
  if h is not None:ds.append((t,h))
  if len(ds)==n+4:break
 assert len(ds)==n+4;H=L.ips(X,[r[0] for r in ds[:n+1]],[r[1] for r in ds[:n+1]]);assert H.degree()==n and all(H(x)==y for x,y in ds[n+1:]);return nmod_poly(list(map(int,H.coeffs())),p)
def all_orderings(fr,target,p,v,u,F,W,t):
 U,p4,de,h=actual(fr,target,p,v,u,F,W,t);sg=h[1];cnt=0
 for fs,ex in factors(h):
  assert ex==1;S,Z,ip,s=extend(F,W,fs);y=-ip(sg)-s;g=1/ip(U);pp=[s,y,*map(ip,p4)];A,B=pp[2:4];q,hs,h5=early(S,Z,v,fr,g,A,B,s,y)
  if not q.is_zero():continue
  assert h5 is not None;hh=hs+[h5];es=[g*z for z in [A,B,s,y,*pp[4:]]];ws=[]
  for i,e in enumerate(es):
   # Compute every original occupied clock's aggregate ordinary mass by quadrature on its normalized cardinal.
   d=L.prod(S(1),[e-w for j,w in enumerate(es) if j!=i]);b=integral(S,lambda x:L.prod(S(1),[x-w for j,w in enumerate(es) if j!=i])/d);ws.append((b,d))
  assert all(sum((bi*x**k for (bi,d),x in zip(ws,es)),S(0))==S(1)/(k+1) for k in range(8));ee=[h0*bi*d for h0,(bi,d) in zip(hh,ws)];vs=[e1/(x-es[-1]) for e1,x in zip(ee,es[:4])]
  if target=='head':assert vs[0]==vs[1] and any(a!=b for a,b in itertools.combinations(vs,2))
  else:
   assert ws[5][0]*ws[5][1]==(1+2*u-u*u)*ws[4][0]*ws[4][1]
   assert all(any(a!=b for a,b in itertools.combinations(row,2)) for row in itertools.combinations(vs,3))
  cnt+=fs.degree()
 return cnt
if __name__=='__main__':
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for fr in ('star','arithmetic'):
   for z in (v,p-v):
    for target in ('head','tail'):
     hh=parent(fr,target,p,z,u);run(fr,target,p,z,u,hh,all_orderings);print('actual two calibrations and complete ordered fifth norm from raw stages, seven separate signed cardinal masses',fr,target,p,z,u,flush=True)
